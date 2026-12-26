# Stage S2_VERIFY_DEEPSEEK — Independent 3x R4 Verification & Clean math0 PR Staging

## Disposition

**PASS.** The Pure-`Init` Lean 4.36.0 package and its independent exact-arithmetic verifier were independently verified, cloned into a clean `Foundation-0/math0` working tree, staged on branch `feat/witt-jet-rank-wall-and-sub7-abc-slope`, audited for leaks and build artifacts, and committed locally as **Ahraz Arifuddin <ahraz.arifuddin@gmail.com>**. No push or PR creation was performed.

- **Committed SHA:** `9fe05a5b9cb2e983372a3c5c840a14643a44e4af`
- **Commit message:** `Add Witt jet rank obstruction and projective cost certificates`
- **Branch:** `feat/witt-jet-rank-wall-and-sub7-abc-slope`
- **math0 base commit:** `f46742919526f062065c8eea57240d6047d138af` (cloned with `--depth 1`)
- **Staged path:** `studies/witt-jet-rank-wall-sub7-abc/` (13 files, 1648 insertions)
- **Theorem count:** 58
- **Leanchecker RC:** 0 (`leanchecker -v WittWall` and all `--fresh` root-module replays)
- **3x R4 common stdout SHA-256:** `fbe2fb77ec17196ec6808dbaeb1ce635e9d6cd8b16e145356a58c7777cfeed4a`
- **Verifier SHA-256:** `739f7b879bb3db25ee9d742ffc6f94095c531b207ae47adb86f474c969fa1d6b`

## Independent Lean verification

Verified both in the source package (`pkg/`) and again in the staged math0 study directory.

1. **Clean build.**
   - Command: `lake clean && lake build --wfail`
   - Result: `Build completed successfully (16 jobs).` — RC 0.
   - Toolchain: `leanprover/lean4:v4.36.0` (`Lean 4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`).
   - Lake package: no dependencies (`packages: []`), `warningAsError = true`, default target `WittWall`.
   - All Lean files use only `import Init` or intra-package imports. No Mathlib, no external packages.

2. **Source and axiom audit.**
   - Scanned every Lean source for `sorry`, `sorryAx`, `axiom`, `native_decide`, `unsafe`, `opaque`, `implemented_by`, `extern` and placeholder shortcuts: **none**.
   - The only `decide` forms are `decide` and `decide +kernel`; the kernel-checked reduction path is used (not `native_decide`).
   - Generated `#print axioms` queries for all 58 declared theorems and ran them with `-DwarningAsError=true`: RC 0.
   - Axiom distribution:
     - 12 theorems depend on no axioms.
     - 5 theorems depend only on `propext`.
     - 24 theorems depend on `propext, Quot.sound`.
     - 17 theorems depend on `propext, Classical.choice, Quot.sound`.
   - Total: 58; zero custom axioms and zero unaccounted axioms. Only the three standard Lean axioms appear.

3. **Kernel replay (`leanchecker`).**
   - `lake env leanchecker -v WittWall` — RC 0; replayed `WittWall` plus `Rank`, `Retained`, `Threshold`, `Count`, `Envelope`, `Budget`.
   - `lake env leanchecker --fresh` on each root module:
     - `WittWall.Count` — RC 0
     - `WittWall.Rank` — RC 0
     - `WittWall.Budget` — RC 0
     - `WittWall.Envelope` — RC 0
     - `WittWall.Retained` — RC 0
     - `WittWall.Threshold` — RC 0
     - `WittWall` — RC 0

## Independent 3x R4 verifier run

The verifier `verify_abc_witt_wall.py` uses only Python standard-library exact integers and `fractions.Fraction`; it contains no floating-point literals, no bare `assert`s, and its own AST self-check rejects assertions and non-string/int/bool/None literals. It reads no Lean declarations or generated tables.

| Run | Command flags | Exit code | Stderr bytes | Stdout SHA-256 |
|---:|---|---:|---:|---|
| 1 | `python3 -I -B verify_abc_witt_wall.py` | 0 | 0 | `fbe2fb77ec17196ec6808dbaeb1ce635e9d6cd8b16e145356a58c7777cfeed4a` |
| 2 | `python3 -I -O -B verify_abc_witt_wall.py` | 0 | 0 | `fbe2fb77ec17196ec6808dbaeb1ce635e9d6cd8b16e145356a58c7777cfeed4a` |
| 3 | `python3 -I -B -W error verify_abc_witt_wall.py` | 0 | 0 | `fbe2fb77ec17196ec6808dbaeb1ce635e9d6cd8b16e145356a58c7777cfeed4a` |

Pairwise byte comparisons (`cmp`) passed. The verifier SHA-256 is `739f7b879bb3db25ee9d742ffc6f94095c531b207ae47adb86f474c969fa1d6b`, identical in `pkg/` and the committed study directory. The final line of all three runs is `all exact checks passed`.

## Staging and hygiene audit

- Cloned `https://github.com/Foundation-0/math0.git` with `--depth 1` into `scratch/pr_stage/pr_math0_abc_witt_rank_wall/repo`.
- Created branch `feat/witt-jet-rank-wall-and-sub7-abc-slope` from `f46742919526f062065c8eea57240d6047d138af`.
- Copied the exact package bytes (13 files) into `studies/witt-jet-rank-wall-sub7-abc/`:
  - `.gitignore`, `README.md`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`
  - `WittWall.lean` and `WittWall/{Budget,Count,Envelope,Rank,Retained,Threshold}.lean`
  - `verify_abc_witt_wall.py`
- Byte-for-byte `cmp` against `pkg/` passed for every copied file.
- Excluded `.lake/` and all `.olean`/`.ilean` artifacts; verified none appear in the committed tree or index. `.lake/` is ignored by the local `.gitignore`.
- Leak scan across the committed study directory found **zero** `/home/` paths, user paths, internal stage IDs, CLI/vendor/model names, `Co-Authored-By` trailers, forbidden person references, or placeholder/axiom markers.
- `git show --check HEAD` passed cleanly (no whitespace errors).
- Commit author and committer are both `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`; commit body contains no co-author trailer.
- Working tree clean after commit; branch has no upstream push performed.

## Verified mathematical content summary

The staged package proves finite integer and rational certificates in 58 theorems, with the broader analytic/Witt transfer recorded as a paper argument in `README.md`:

- **Rank / elimination tomography.** The factor 512 in `512(l+3)` is avoidable via the affine level-count construction: with `l = 4D - 2`, `D ≥ 2`, the differential coefficient drops to `256D = 64(l+2)` (`affine_progression`, `affine_budget`). The weighted simplex count gives explicit uniform volume bounds (`volume`, `gap`), nonlinear collision encoding (`collision`), the line obstruction (`line_obstruction`), the fixed-order Witt collision theorem (`witt_fixed_order`), and the determinant budget/cutoff bounds (`residual_step`, `determinant_budget`, `cutoff`). For the square three-centre jet matrix at `g = p`, `T = 2p - 1`, explicit dual/span certificates establish rank `3p - 1` for `p = 3, 5, 7` (`square_defect`), matching the general odd-prime proof in the README. Binary pole-cap stripping is characterized by the integer cone generators and ceilings `⌈4g/3⌉` and `⌈7g/5⌉` (`ceilings`, `generators`).
- **Projective slope and cost certificates.** The revised determinant / projective budget gives certified finite rational bounds `10^6 I ≥ 1849545`, `10^6 J ≤ 1271782`, `10^6 P_1 ≤ 192371`, with strictly positive finite reserve `650/10^6 > 5/8192` and slope barrier `11733/1600 < 22/3 < 11799/1600` (`Budget.projective_budget`, `Threshold.slope_comparison`). Exact integer envelopes attain minima `77456` (constant retention) and `74854` (varying retention) over the specified cells (`Envelope.minimax`, `Retained.minimax`).
- **Thresholds.** The six exact floor theorems and sufficient witness checks yield threshold pairs: original parameters `E(2)=85`, `E(5)=109`, `E(42)=389` with necessary lower bounds `84, 108, 388`; refined parameters `E(2)=85`, `E(5)=109`, `E(42)=388` with necessary lower bounds `84, 108, 387` (`Threshold.sufficient`, `original_witnesses`, `refined_witnesses`, `floor_*`, `homogeneous_floor`, `sharp_boundaries`). The certified slope improves below `22/3` and below the previous `11799/1600 = 7.374375`, but does not reach `7`; `E(2) < 70` and `E(42) < 300` are not achieved.
- **Scope caveat preserved.** Lean verifies the finite-field certificates, integer simplex inequalities, finite determinant budgets, rational intervals, envelope minima, and threshold implications. The analytic moment/exponential comparison, Witt ideal/valuation transfer, and arithmetic abc contradiction are paper proofs using external theory; no standalone formalization of the real logarithmic inequality is claimed.

## Artifacts / logs recorded in workdir

- Build log: `work/s2_build.log`
- Leanchecker log: `work/s2_leanchecker.log`
- Axiom audit: `work/s2_audit.lean`, `work/s2_axioms.log`
- 3x R4 outputs: `work/s2_r4.1`, `work/s2_r4.2`, `work/s2_r4.3` (and staged rerun `work/s2_stage_r4.{1,2,3}`)
