# Incremental Lean checks for one file

Use [warm.py](warm.py) for repeated edits to a single module in this project. It keeps one Lean 4.37.1 file worker open, reusing unchanged commands and imports. For a single edit the existing direct check or a targeted Lake build is usually faster.

From the project root in PowerShell, run the following in a terminal that can remain open while editing.

```powershell
python -B -u coordination/C/speed/warm.py PadicLittlewood/RowConstruction.lean --idle 120
```

Any Python 3.10+ should work with the standard library. The script resolves the pinned toolchain under `ELAN_HOME` or `~/.elan`, sets an explicit path to Lake and discards inherited `LEAN_PATH`. Windows Git exceptions for the project's package checkouts are scoped to child processes. It requires an existing Lake build of all imports. Only direct children of `PadicLittlewood/` are supported.

Save the file to trigger another check. Each completed check prints the file name, a short SHA-256 digest of the normalized source text, the document version, the diagnostic count and wall time. A failed proof can be repaired in the same session. The worker closes after 120 seconds without edits by default. Set `--idle 0` for one check. Use `--self-test` on a clean, compiling module to exercise a valid edit, an intentional failing proof of False, the repaired version and a simulated changed dependency, all in memory. The printed error on version 3 is expected in this mode. The digest identifies the on-disk text and excludes the self-test suffix.

## What gets checked

* The worker runs with two threads. On the first check, Lean uses Lake's `setup-file` in dependency build mode `never`, passing `--no-build --no-cache`. Missing or stale imports stop the check. A change to the import header may cause Lean to request a worker restart. Restart explicitly after changing imports.
* Before and after subsequent edits the checker compares local dependency sources by content and local build artifacts by size and modification time against the initial state. It follows the worker's direct imports and the local `:importArts` entries in Lake's traces. Project configuration and dependency pins are also checked. Unrelated project modules do not invalidate the session. Leave external package checkouts and the installed toolchain fixed while the worker runs.
* Only diagnostics for the requested document version are reported after Lean's `textDocument/waitForDiagnostics` completes. The checker does not write project build artifacts. A clean diagnostic report allows warnings and is for iteration only. Rebuild before importing new declarations or reporting a proof as checked. For example, use `lake build PadicLittlewood.RowConstruction`. After integration run the usual `lake build` and `lake env lean Verify.lean`.
* No background service or network port is used. This helper depends on Lean's version-specific worker protocol and trace layout. Stop and recheck its assumptions after a toolchain upgrade.

## Observed timings

Two clean-shell self-tests during concurrent Lean jobs gave the following seconds. Initial time includes the Lake import freshness check, Lean setup, and first diagnostics. The other columns measure checks on the same worker, including the local dependency guard. A live edit also incurs up to 0.25 seconds of polling latency.

| Module | Initial with validation | Valid append | Invalid append | Restore |
|---|---:|---:|---:|---:|
| RowCone | 27.188 | 0.250 | 0.266 | 0.265 |
| RowConstruction | 29.782 | 0.312 | 0.344 | 0.328 |

The invalid append was rejected and the next check cleared the error in each run. The simulated dependency mismatches on RowEndpoint and RowEigen also stopped validation as expected. Separate direct `lean -j2 -DautoImplicit=false` checks of RowCone with a prepared search path took 3.264 and 3.205 seconds. Those runs had different machine load and omitted Lake freshness checks. These samples illustrate the difference between setup and edit costs, with no guaranteed total speedup. Edits near the top of a large file can invalidate most of the saved work.
