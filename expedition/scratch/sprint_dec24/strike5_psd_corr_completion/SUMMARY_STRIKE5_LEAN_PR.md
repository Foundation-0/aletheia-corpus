# Receipt: PSD & unit-diagonal correlation completion, Lean 4.37.1 PR

- **PR:** https://github.com/Foundation-0/quotient-lp-bounds/pull/29, `OPEN` / `MERGEABLE`, base `main`
- **Branch / commit:** `feat/psd-corr-completion-lean4` @ `ce9f0301c4453a579f67979f210fef490f2293ee` (18 new files, 0 existing files changed)
- **Theorems:** all 12 blueprint targets under their blueprint names; 166 theorems, 78 definitions, 877 declarations in 7 modules (`FiniteSums`, `Core`, `ExactTest`, `CycleElliptope`, `CrossLdDuality`, `LocalGlobalObstructions`, `MandatoryNegativity`)
- **Stronger than the blueprint (all proved for general parameters):**
  - `c4_completable_iff`: exact C4 criterion over Q, with an explicit rational chord (radical axis point)
  - `sym6_completable_iff` (`|3r| <= 2+rho`) and `skew6_completable_iff` (`3r^2 <= (1-rho)^2`)
  - `skew6_drop_one_completable`: all six 5x5 completions for `0 <= rho < 1`, `9r^2 < 4(1-rho)^2`
  - `band_psd_iff`; `isPsd_iff` / `isPd_iff`: verified exact PSD/PD decision procedure

## Verification (guarded `check.sh`, fresh GitHub clone of `ce9f030`, 59 s, RC=0)
- `sha256sum -c` 17/17; `lake build` RC=0 (`warningAsError`, zero dependencies)
- `leanchecker --fresh PsdCorrCompletion` RC=0
- `Audit.lean` RC=0: `#print axioms` on all 166 theorems, only `propext`, `Classical.choice`, `Quot.sound`; 0 `sorry`, 0 `native_decide`, 0 custom axioms. Concrete cases use `decide +kernel` (kernel evaluation, no added axiom)
- Planted faults: **32/32 rejected** (22 Lean, 10 oracle), 7/7 unchanged controls pass; plus `sorry` / axiom / `native_decide` caught by the audit
- Oracle: 40/40, bit-identical in 3 modes, stdout SHA-256 `1cf6da4237f04d27a628bb19324872f7fd6329fca2bfb3a69de88bc483fe6b3b` (differs from Round 1 `38a4ae51...` because the oracle was rewritten)
- `apros` gate `--strict --dupes`: 0 failures on README and live PR body (7 paragraph-length warnings, all on lists)

## Deviations and corrections
- **Round 1 oracle gap:** its C5 "all 4x4 submatrices" check used fixed edge orders and never compared with the induced submatrices (deleting vertex 2 gives order `r, -r, r`, which was not tested). The claim is true; the shipped oracle and Lean now check the real submatrices. The Round 1 file is unchanged.
- **#28 is still open**, so `certificates/` is not on `main` yet. This folder stands alone. #28 adds no root README row, so none was added.
- Not in the shipped oracle or Lean: the `K_{2,4}` and 512-mask chordality checks (outside the 12 targets).
- "Rank" is not a Lean statement; certificates are stated as sums of 2 or 3 squares.
- The first 3 small `lake build` probes ran without the pool guard; every later build and every `leanchecker` run used it.
- No systematic literature search for the two order six families; README and PR say so. No vendor or tool attribution in commits or PR, per the hygiene rule.
- **Cleanup:** `/tmp/wt_strike5_psd_corr`, the fresh clones and scratch files deleted after the pushed SHA was confirmed.
