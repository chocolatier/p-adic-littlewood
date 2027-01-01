"""Read or reproduce a compact terminal graph and verify its next lift."""

from argparse import ArgumentParser
import lzma
from pathlib import Path
import subprocess


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("program", type=Path, help="compiled last_lift executable")
    cli.add_argument("graph", type=Path, help="portable .xz projection")
    cli.add_argument("--native", type=Path, help="export a full checkpoint for comparison")
    opts = cli.parse_args()
    program = opts.program.resolve(strict=True)
    if opts.native:
        result = subprocess.run(
            [program, "--export", opts.native], capture_output=True, check=True
        )
        data = result.stdout.replace(b"\r\n", b"\n")
        if opts.graph.exists():
            if lzma.decompress(opts.graph.read_bytes()) != data:
                raise ValueError("projection differs from the supplied graph")
        else:
            opts.graph.write_bytes(lzma.compress(data))
    exported = lzma.decompress(opts.graph.read_bytes())
    portable = subprocess.run([program, "-"], input=exported, stdout=subprocess.PIPE, check=True)
    if opts.native:
        direct = subprocess.run([program, opts.native], stdout=subprocess.PIPE, check=True)
        if direct.stdout != portable.stdout:
            raise ValueError("native and portable graph checks disagree")
    print(portable.stdout.decode("ascii").strip().replace("\r\n", "\n"))


if __name__ == "__main__":
    main()
