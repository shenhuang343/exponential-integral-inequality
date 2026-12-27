# Independent replay of the integral result

The file [integral.json](integral.json) is the output of `lake check --from-export … --paranoid --json` for the nine statements listed in [Audit.lean](../Audit.lean). It records the default Lean checker, Lean paranoid, lean4lean, nanoda, con-leche and con-ron. All six accepted the export. The axiom audit reported `propext`, `Classical.choice` and `Quot.sound`.

| Input | Value |
| --- | --- |
| Source tree | [9e3a93d](https://github.com/shenhuang343/exponential-integral-inequality/tree/9e3a93dd366b2b053407b511a74a42400442cb99d7e33f5ca78271bc3c444ea0) |
| Lean | 4.37.1 |
| SHA-256 of the uncompressed NDJSON export | `98ba56afdf92495cfab7354a1b7fac9a788020458f94228f7e308a39e1763f87` |

The build and dependency steps in that JSON are marked *skipped* because the checkers take an export. We also cloned the public source, checked the dependency lock file, reused the local dependency cache, built the project modules from source and regenerated the export. The second export had the same digest and passed all six checks again.

## How to reproduce

Follow the build steps in the [repository README](../README.md). On Linux with bubblewrap and user namespaces available, run the following command from the repository root.

```sh
bash verification/replay.sh
```

The script builds the library, runs the axiom audit, replays the modules with `leanchecker` and passes the nine statements with their transitive dependencies to the external checkers. A roughly 254 MiB temporary export is removed when the script exits.

On the minimal host used here, the sandbox could not mount `/run/user` without an empty parent. We used the following invocation. The optional [wrapper](sandbox.py) adds a temporary filesystem for `/run` before the requested `/run/user` mount and preserves all other arguments.

```sh
COMPARATOR_BWRAP="$PWD/verification/sandbox.py" bash verification/replay.sh
```

The report concerns the formal statements in `ExpIntegral`. It does not check the bibliography, historical priority, or explanatory prose in the PDFs.
