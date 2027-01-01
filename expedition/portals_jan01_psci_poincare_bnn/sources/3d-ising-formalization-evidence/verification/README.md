# Verifying the Lean formalizations

[Recorded Linux result](comparator-linux-2026-12-20.md) · [Statements and proofs](../docs/theorems.md)

The combined [comparison profile](../3d-ising-lean/comparator.json) lists twenty theorem names. Its statement side imports [`Verification.Statements`](../3d-ising-lean/Verification/Statements.lean). Its solution side imports [`Verification.Proofs`](../3d-ising-lean/Verification/Proofs.lean). They use the same names in separate Lean sessions.

The standalone [challenges](../3d-ising-lean/Challenges/README.md) import Mathlib and each contain ten deliberate `sorry` placeholders. The [splitter](../3d-ising-lean/tools/split.py) turns them into modular comparator inputs. The solution imports the proof library independently. The [definition index](../3d-ising-lean/Challenges/DEFINITIONS.md) and [theorem index](../docs/theorems.md) help a reader assess the mathematical interpretation.

## Check the inputs offline

Use Python 3.9 or later. Run these commands from the top level of this repository, one directory above `3d-ising-lean/`.

```sh
python3 -I check.py
```

This compares the runner, configuration and source manifest with the [recorded digests](comparator-linux-2026-12-20.md#file-identities). It invokes `python3 -I verification/run.py --verify-only` to check all source files, the generated statements, import graph, theorem headers and profiles. The command needs neither Lean nor a network connection. It does not replay any proof.

The [source manifest](SHA256SUMS) uses paths relative to `3d-ising-lean/`. Keeping the Lake project in its own directory preserves every byte of the comparator inputs, including the documentation and lockfile. Instructions inside the project use that directory as their working directory.

## Run the combined profile on Linux

Use a non-root Linux account with Git, Python 3.9 or later, [elan](https://github.com/leanprover/elan), the [pinned Lean toolchain](../3d-ising-lean/lean-toolchain), and bubblewrap (`bwrap`) with working unprivileged user namespaces. Dependency resolution needs network access. Follow the trust assumptions printed by `lake help comparator` for the pinned toolchain.

```sh
python3 -I check.py
out="../ising-result-$(date -u +%Y%m%dT%H%M%SZ)"
python3 -I verification/run.py --out "$out" --threads 2
python3 -I verification/run.py --review "$out"
```

The runner verifies the manifest and copies only those files to a new workspace. It refuses to overwrite an existing output directory. A local `.lake/` cache stays behind. Let the comparator resolve its own dependencies in the fresh workspace. The JSON report can remain empty until the process exits.

The example uses two threads. The [recorded run](comparator-linux-2026-12-20.md) used 32 threads, took 30 min 41 s and reached 40.6 GB of peak job memory. Adjust the thread count to the resources available. The two [individual profiles](../3d-ising-lean/Verification/README.md) are also available through `--profile paper-I` or `--profile paper-II`. Use the same profile for `--out` and `--review`.

### Review the output

A successful run exits with code zero. The review requires `sandboxed = true`, `judgement = "accepted"`, an exact match with the selected configuration and success at every stage, including the default kernel. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The runner writes `evidence.zip` containing `report.json`, `run.json`, `config.json`, `SHA256SUMS` and `stderr.log`. To review an existing run, pass the directory containing those five files to `--review`. For a fresh run, compare the input digests, configuration, target count and judgements. Timestamps and output hashes will vary.

## Local Lean records

These small text files record additional checks from the macOS build of the same sources. They are separate from the sandboxed Linux result.

| Record | Coverage |
| --- | --- |
| [Selected axioms](local/axioms.txt) | `#print axioms` on each of the twenty selected theorems. |
| [Full proof library](local/library.txt) | All 2,025 proof modules loaded without importing either specification. The audit traversed 55,373 local declarations, including compiler-generated declarations. |
| [Numerical dependencies](local/numerics.txt) | The ten Paper II proofs avoid the listed data and fitting declarations. Two positive controls reach the embedded data. The file also lists the axioms for fourteen Appendix D results. |

To repeat the selected axiom and numerical dependency checks after fetching the dependencies, start at the repository root.

```sh
cd 3d-ising-lean
lake exe cache get
LEAN_NUM_THREADS=2 lake build Verification.Proofs
python3 -I tools/check.py --axioms
LEAN_NUM_THREADS=2 lake build Ising
lake env lean --stdin < ../verification/local/CheckNumerics.lean.txt
```

The [dependency check](local/CheckNumerics.lean.txt) follows both types and proof bodies. It distinguishes the numerical input table from general theorems about coefficients.
