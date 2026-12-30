# PR receipt: fault-tolerant qLDPC circuit distance study

- Live PR: https://github.com/Foundation-0/math0/pull/472 (state: OPEN)
- Commit SHA: 6b6dd078789878c4fc38d2193105eef7f0a21397
- Branch: feat/fault-tolerant-qldpc-circuit-distance (base: main)
- Study path: studies/fault-tolerant-qldpc-circuit-distance/ (159 files, all inside the study directory)

## Lean build and kernel check

- `lake build` in `lean/` (lean-toolchain `leanprover/lean4:v4.37.1`, standalone `lakefile.toml`): success, zero warnings, run under `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900`.
- `lean -DwarningAsError=true lean/FaultTolerantCircuit.lean`: exit 0 (proves zero warnings).
- `lake env leanchecker --fresh FaultTolerantCircuit`: exit 0, stderr `replaying FaultTolerantCircuit`.
- Audit of `lean/FaultTolerantCircuit.lean`: 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`; single `import Init`; 49 theorems. SHA-256 `60ed8e46e28eff9857eb3d8c1210e78598a6ed4a44d0355a25f14970eb98de3e` (unchanged from source). Compilation receipt regenerated at `results/lean.txt`. `.lake/` and `lake-manifest.json` deleted before commit.

## R4 replay and manifest

- `python3 -I -B run_r4_all.py` in the staged repo under `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`: exit 0, empty stderr, stdout byte-identical to `R4.txt` (diff clean).
- Three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`) produced byte-identical stdout (sha256 a058986407562e6678fb2a7dff0aedfded1c608a360afb35f70d01ec4661e539 each); 144/144 distinct mutations rejected (9 per code x 16 codes); 0 bare `assert`s in Python and C++ sources; Lean source binding PASS.
- `SHA256SUMS` regenerated over all 158 tracked files (excludes itself); `sha256sum -c SHA256SUMS` exit 0, all OK.
- No temporary binaries, `__pycache__` or `.pyc` created during replay; none committed.

## Hygiene and apros gate

- Scans over the staged tree: 0 internal IDs (Door/LPI/SOP/CS/KG/Track S/EXP-Q), 0 `/home/` or `/Users/` paths, 0 model/CLI/vendor names, 0 em dashes (U+2014), 0 `@`-mentions, 0 secrets, 0 ELF binaries, 0 `.log` files, 0 `__pycache__`/`.pyc`. Report renamed from the internal-ID filename to `REPORT.md`; Lean file moved to `lean/` with references updated in `REPLAY.md`, `REPORT.md` and `run_r4_all.py`.
- `verify_apros_gate.py --dupes --strict`: 0 failures on README.md, REPORT.md, BENCHMARK.md, BENCHMARK_RESULTS.md, PROOF.md, OBSTRUCTION.md, OBSTRUCTION132.md, PLANAR.md, DEPTH.md, REPLAY.md, R4.txt, PR title and PR body (only non-blocking A8 paragraph-length warnings). Live PR title and body re-fetched, byte-identical to the gated files, and re-gated: 0 failures.

## Cleanup

- `$HOME/.cache/pr_stage/math0-door71` deleted completely after verifying the live PR (confirmed absent).
