Stacked on #29 (`feat/m3-mathlib-lake-env-and-exclude`), this fixes two failure modes encountered when running the M3 motif scanner on large Mathlib projects.

### What changed

- **Zero-eligible-theorem handling (`verge/lean_motif_scanner.py`):** When module exclusions or declaration filters leave zero eligible theorems (`k_before == 0`), `_post_process` now emits a valid empty scan report (`k_before = 0`, `k_after = 0`, `delta_k = 0`, `motifs = []`) instead of raising `K_after must be positive`. Whenever `k_before > 0`, the strict `k_after > 0` fail-closed invariant remains enforced.
- **Opt-in kernel-tactic expansion diagnostics (`--flag-tactic-noise`):** Adds a deterministic, exact-rational (`fractions.Fraction`, zero floats) head-constant classifier flagging motifs dominated by low-level elaboration/arithmetic primitives (`OfNat.ofNat`, `Nat.rawCast`, `HAdd.hAdd`, `HMul.hMul`, `Eq.trans`, `congrArg`, etc.) versus domain constants (`likely_kernel_tactic_noise`, `domain_head_ratio`). Leaving the flag off keeps report output byte-identical to #29 and does not alter motif scoring or selection.
- **Tests (`tests/test_motif_empty_and_tactic_noise.py`, `tests/test_motif_lake_exclusions.py`):** Covers zero-eligible reports, all 7 fail-closed guard paths, deterministic exact-`Fraction` ratios (`1/2`, `1/13`, `2/3`, `11/16`), tamper rejection, and live Lake exclusion scanning.

### Verification

- `tests/test_motif_empty_and_tactic_noise.py` and `tests/test_motif_lake_exclusions.py` pass across all three Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, Lean `v4.36.0`).
- Existing M9 auditor, Lean build (`78/78` empty-axiom check), `leanchecker --fresh`, benchmark, and torus sanitizer verified clean prior to commit.
