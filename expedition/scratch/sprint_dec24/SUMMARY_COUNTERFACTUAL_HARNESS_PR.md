# Receipt: `Foundation-0/counterfactual-harness` v1 (LPI-320 + LPI-321), 2026-12-24

- **Repo:** https://github.com/Foundation-0/counterfactual-harness (public, MIT, pure stdlib, Python >= 3.10)
- **PR:** https://github.com/Foundation-0/counterfactual-harness/pull/1 (`feat/counterfactual-harness-v1` -> `main`), OPEN, mergeable, awaiting 1 review
- **Head SHA:** `1eecbd9489ee771f380bd14f5fe9e66e0327dec0` (`main` bootstrap, licence only: `b011dd4f71178f15e7f9e5c723577da1aa812da2`)
- **CI:** PASS on Python 3.10 and 3.14, run `51608734653` (3 modes + `cmp` + installed-package self-test, real network isolation on the runner)
- **Repo guard:** 0/10 repos created today before this one. Code scanning default setup: `not-configured`; no CodeQL workflow added.
- **Branch protection on `main`:** 1 review + both CI checks, no force push or deletion. `enforce_admins=false`, so admins can bypass it.

## Verification
- **Unit tests:** 62 passed, 0 failed, 0 skipped, in each mode.
- **Planted faults:** 13/13 rejected, 13/13 matching clean cases accepted: brief items 1-11, plus staged-input tampering and a false isolation claim. Item 12 (mode parity) is a unit test + CI step, not counted in the 13.
- **3-mode R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`): one `verify.py` receipt SHA-256 locally, in the fresh clone and in CI:
  `bf4caa30dfa1883c010683a098a516a7e34e0dfeae4de741188b4bce6dc80c65`
  `self-test` receipt: `4d28db3402162d70b7fa1fcd3391ca6337dd8aa275b5148945ae307ae33f351a`
- **Fresh clone replay** (`/tmp/replay_cfh`, same head SHA): PASS in all 3 modes.
- **Mutation check (local only):** 49/49 one-line breaks caught; the unmodified control passes. The first round caught 45/49: 3 were test gaps (fixed), 1 was a redundant argument (removed).
- **Kernel refusing namespaces (local only):** 62/62 pass and isolation is reported unavailable. `mypy --strict`: clean.
- **`apros` gate** (`verify_apros_gate.py --dupes`): README 0 failures / 2 paragraph-length warnings; live PR body 0 failures / 1 warning. Leak grep: 0 hits.

## Deviations from the brief
1. Isolation tries `unshare --user --map-current-user --net --pid --fork --kill-child` first; `unshare -rn` is the fallback. Under `-rn` the command could write to `0444` inputs (reproduced), and background processes could outlive the run.
2. Added `core.py`, `perturb.py`, `selftest.py` and `verify.py` (`-I` drops the cwd from the path, so a clone needs a launcher).
3. No attribution trailers, per the no-vendor-names rule. README credits and links `sysneurobench`; no code was copied.

## Known limits (stated in the README)
- The filesystem is not isolated: hostile code also needs a container or separate user. `grade` trusts the verdict file.
- `claims_lock.py` from the topology blueprint is not included (outside this brief).
