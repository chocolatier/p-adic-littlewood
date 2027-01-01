"""Incremental single-file Lean diagnostics for this local project. Python 3.10+."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
BUILD = ROOT / ".lake/build/lib/lean"
CONFIG = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")


def digest(path):
    return hashlib.sha256(path.read_bytes()).digest() if path.is_file() else None


def inputs():
    """Project-only snapshot. Package cache and installed toolchain are pinned."""
    state = {ROOT / c: digest(ROOT / c) for c in CONFIG}
    for file in [ROOT / "PadicLittlewood.lean", *(ROOT / "PadicLittlewood").rglob("*.lean")]:
        state[file] = digest(file)
    for folder in (BUILD, BUILD / "PadicLittlewood"):
        for f in folder.iterdir():
            if f.name.endswith((".trace", ".olean", ".olean.private", ".olean.server",
                                ".ir", ".ir.sig")):
                st = f.stat()
                state[f] = (st.st_size, st.st_mtime_ns)
    return state


def closure(imports):
    """Resolve transitive local imports using Lake's own successful traces."""
    expected = {ROOT / c for c in CONFIG}
    required = set(expected)
    pending = list(imports)
    seen = set()
    while pending:
        module = pending.pop()
        if module in seen or module.split(".")[0] != "PadicLittlewood":
            continue
        seen.add(module)
        stem = Path(*module.split("."))
        trace = BUILD / stem.with_suffix(".trace")
        if not trace.is_file():
            raise RuntimeError(f"Missing {trace}. Run a targeted Lake build.")
        data = json.loads(trace.read_text(encoding="utf-8"))
        if data.get("schemaVersion") != "2025-09-10" or not data.get("inputs"):
            raise RuntimeError(f"Unrecognized Lake trace: {trace}")
        required.update([trace, ROOT / stem.with_suffix(".lean"), BUILD / stem.with_suffix(".olean")])
        expected.update(BUILD / stem.with_suffix(ext) for ext in
                        (".ir", ".ir.sig", ".olean.private", ".olean.server"))
        pending.extend(re.findall(r'"(PadicLittlewood(?:\.\w+)*):importArts"',
                                  json.dumps(data["inputs"], ensure_ascii=False)))
    return expected | required, required


def validate(baseline, paths):
    current = inputs()
    expected, required = paths
    for f in expected:
        if baseline.get(f) != current.get(f) or (f in required and current.get(f) is None):
            raise RuntimeError(f"Changed or missing {f.relative_to(ROOT)}. Rebuild dependencies and restart.")


def settings():
    env = os.environ.copy()
    elan = Path(env.get("ELAN_HOME", Path.home() / ".elan"))
    pin = (ROOT / "lean-toolchain").read_text().strip()
    tools = elan / "toolchains" / pin.replace("/", "--").replace(":", "---") / "bin"
    env.update(ELAN_HOME=str(elan), LEAN_NUM_THREADS="2", LEAN_IMPORT_WORKERS="2",
               LAKE=str(tools / ("lake.exe" if os.name == "nt" else "lake")),
               PATH=str(tools) + os.pathsep + env["PATH"])
    if not Path(env["LAKE"]).is_file() or not (ROOT / "lakefile.toml").is_file():
        raise RuntimeError("Cannot verify project imports without the pinned Lake executable.")
    env.pop("LEAN_PATH", None)
    # Scope exceptions to this process and the project's own package checkouts.
    if os.name == "nt":
        i = int(env.get("GIT_CONFIG_COUNT", 0))
        for p in (ROOT / ".lake/packages").iterdir():
            if (p / ".git").exists():
                env[f"GIT_CONFIG_KEY_{i}"] = "safe.directory"
                env[f"GIT_CONFIG_VALUE_{i}"] = p.as_posix()
                i += 1
        env["GIT_CONFIG_COUNT"] = str(i)
    return tools / ("lean.exe" if os.name == "nt" else "lean"), env


class Worker:
    def __init__(self, source):
        self.uri = source.as_uri()
        self.version = 0
        self.imports = None
        self.failed_setup = False
        tool, env = settings()
        self.p = subprocess.Popen([tool, "-j2", "--worker"], env=env, cwd=ROOT,
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.send("initialize", {"capabilities": {}, "rootUri": ROOT.as_uri(),
                                 "processId": os.getpid()}, 0)

    def send(self, method, params, req=None):
        msg = dict(jsonrpc="2.0", method=method)
        if params is not None:
            msg["params"] = params
        if req is not None:
            msg["id"] = req
        data = json.dumps(msg, ensure_ascii=False).encode("utf-8")
        self.p.stdin.write(f"Content-Length: {len(data)}\r\n\r\n".encode() + data)
        self.p.stdin.flush()

    def receive(self):
        length = None
        while True:
            header = self.p.stdout.readline()
            if not header:
                raise RuntimeError("Lean worker exited. Restart after any import change.")
            if not header.strip():
                break
            if header.lower().startswith(b"content-length:"):
                length = int(header.split(b":")[1])
        if length is None:
            raise RuntimeError("Invalid Lean worker response")
        return json.loads(self.p.stdout.read(length))

    def check(self, text):
        self.version += 1
        doc = dict(uri=self.uri, version=self.version)
        if self.version == 1:
            self.send("textDocument/didOpen",
                      dict(textDocument=dict(**doc, languageId="lean4", text=text),
                           dependencyBuildMode="never"))
        else:
            self.send("textDocument/didChange",
                      dict(textDocument=doc, contentChanges=[dict(text=text)]))
        self.send("textDocument/waitForDiagnostics", doc, self.version)
        diagnostics = None
        while True:
            msg = self.receive()
            if "method" not in msg and msg.get("id") == self.version:
                if "error" in msg or "result" not in msg or diagnostics is None:
                    raise RuntimeError(f"Incomplete check: {msg}")
                return diagnostics
            method, params = msg.get("method"), msg.get("params", {})
            if method == "$/lean/ileanHeaderSetupInfo":
                self.failed_setup = params["isSetupFailure"]
                self.imports = [entry[0] for entry in params["directImports"]]
            if method == "textDocument/publishDiagnostics" and params.get("version") == self.version:
                diagnostics = (diagnostics or []) if params.get("isIncremental") else []
                diagnostics.extend(params["diagnostics"])

    def close(self):
        if self.p.poll() is None:
            try:
                self.send("exit", None)
                self.p.stdin.close()
                self.p.wait(timeout=3)
            except (BrokenPipeError, subprocess.TimeoutExpired):
                self.p.kill()
                self.p.wait()


def report(file, diagnostics):
    for d in diagnostics:
        loc = d["range"]["start"]
        level = {1: "error", 2: "warning", 3: "info", 4: "hint"}.get(d.get("severity"), "message")
        print(f'{file.name}:{loc["line"]+1}:{loc["character"]+1}: {level}: {d["message"]}')
    return any(d.get("severity", 1) == 1 for d in diagnostics)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Single file under PadicLittlewood/")
    parser.add_argument("--idle", type=float, default=120, help="Stop after N idle seconds. 0 checks once.")
    parser.add_argument("--self-test", action="store_true", help="Try valid, invalid and repaired edits in memory.")
    args = parser.parse_args()
    file = args.source.resolve(strict=True)
    if file.parent != ROOT / "PadicLittlewood" or file.suffix != ".lean":
        parser.error("Only a direct PadicLittlewood/*.lean module is supported.")
    sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace", line_buffering=True)
    baseline = inputs()
    w = Worker(file)
    paths = None
    previous = None
    checks = [("", False), ("\nexample : True := by trivial\n", False),
              ("\nexample : False := by trivial\n", True), ("", False)]
    try:
        while True:
            text = file.read_text(encoding="utf-8")
            if text == previous and not args.self_test:
                if time.monotonic() - last >= args.idle:
                    print("Idle timeout. Worker closed.")
                    return int(errors)
                time.sleep(0.25)
                continue
            start = time.monotonic()
            if paths is not None:
                validate(baseline, paths)
            extra, want_error = checks.pop(0) if args.self_test else ("", False)
            diagnostics = w.check(text + extra)
            if w.failed_setup or w.imports is None:
                report(file, diagnostics)
                raise RuntimeError("Lake setup failed. Check dependencies before retrying.")
            if paths is None:
                paths = closure(w.imports)
            validate(baseline, paths)
            if file.read_text(encoding="utf-8") != text:
                if args.self_test:
                    raise RuntimeError("Target edited during self-test.")
                previous = None
                continue
            errors = report(file, diagnostics)
            last = time.monotonic()
            signature = hashlib.sha256(text.encode("utf-8")).hexdigest()[:10]
            print(f"{file.name} {signature} v{w.version} {'ERROR' if errors else 'no errors'} "
                  f"{last-start:.3f}s ({len(diagnostics)} diagnostics)")
            if args.self_test:
                if errors != want_error:
                    raise RuntimeError("Unexpected diagnostics in self-test.")
                if not checks:
                    # Simulate a changed import in the validation baseline, without editing any file.
                    fake = baseline.copy()
                    dep = next((p for p in paths[1] if p.suffix == ".lean"), ROOT / "lean-toolchain")
                    fake[dep] = b"changed"
                    try:
                        validate(fake, paths)
                    except RuntimeError as exc:
                        print(f"Self-test passed. Simulated stale input rejected: {exc}")
                        return 0
                    raise RuntimeError("Dependency guard failed self-test.")
            elif args.idle <= 0:
                return int(errors)
            previous = text
    finally:
        w.close()


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError) as exc:
        print(f"Stopped: {exc}", file=sys.stderr)
        sys.exit(2)
