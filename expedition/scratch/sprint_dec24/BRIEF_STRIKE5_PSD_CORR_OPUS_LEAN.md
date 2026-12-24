# Brief: Zero-Mathlib Lean 4.37.1 Formalization — PSD & Unit-Diagonal Correlation Matrix Completion (`Foundation-0/quotient-lp-bounds`)

**Scope:** Pure Mathematics / Lean 4.37.1 Formal Verification (`--scope pure-lean`, ZERO ML/RL/neural code).
**Target Repo:** `Foundation-0/quotient-lp-bounds` (folder: `certificates/psd_corr_completion/`)
**Reference Package (READ FIRST):**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike5_psd_corr_completion/PSD_CORR_COMPLETION_EXPLORATION.md` (full math treatise + 12-theorem Lean 4 blueprint in Section 5)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike5_psd_corr_completion/verify_psd_corr_completion.py` (exact stdlib `Fraction` oracle: `46/46` PASS, `7/7` planted faults caught, 3-mode R4 SHA-256 `38a4ae51fc3f...`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike5_psd_corr_completion/SUMMARY_STRIKE5_ROUND1.md`

## 1. Mission
Build, formally verify, adversarially fault-test, and ship via a clean public PR on **`Foundation-0/quotient-lp-bounds`** a completely self-contained **Zero-Mathlib Lean 4.37.1** certificate library (`certificates/psd_corr_completion/`) formalizing **all 12 target theorems** (plus any clean helper lemmas) for **exact pure-`Rat` PSD and unit-diagonal correlation matrix completion**, directly upgrading the repo's existing `certificates/hall_operator_grassmannian_wall/` (`#28`) nuclear-norm layer to true PSD / unit-diagonal LD correlation matrices.

## 2. Hard Technical & Verification Requirements
1. **Workspace Hygiene:**
   - Clone `https://github.com/Foundation-0/quotient-lp-bounds.git` (or `gh repo clone Foundation-0/quotient-lp-bounds /tmp/wt_strike5_psd_corr`), inspect existing repo conventions (`certificates/hall_operator_grassmannian_wall/` and root `README.md` / `lakefile.toml` / CI workflows).
   - Create a clean feature branch (e.g., `feat/psd-corr-completion-lean4`) off `origin/main`.
2. **Lean 4.37.1 Zero-Mathlib Discipline:**
   - Check installed toolchain (`lean --version` and `$HOME/.local/bin/leanchecker`). Match the repo's existing Lean 4 toolchain (`4.37.1` or exact version in `certificates/hall_operator_grassmannian_wall/lean-toolchain`).
   - **Zero Mathlib** (`lakefile.toml` / `lakefile.lean` has ZERO external dependencies!).
   - **`warningAsError = true`** (zero warnings).
   - **Pure exact `Rat` / `Int` arithmetic ONLY** — zero `Float`, zero `Real`, zero `arccos`, zero `sqrt`.
   - **ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `unsafe`/`implemented_by`**.
   - **Standard Lean axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`)** — verified via `Audit.lean` `#print axioms` on EVERY public theorem AND via `$HOME/.local/bin/leanchecker --fresh PsdCorrCompletion` (`RC=0`).
   - **K-06 Lean Pool Guard:** Wrap `lake build` and `leanchecker` with:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --pool lean --exec --timeout-seconds 600 -- <cmd>`
3. **Required Modules & 12+ Theorems (`certificates/psd_corr_completion/PsdCorrCompletion/`):**
   Follow Section 5 of `PSD_CORR_COMPLETION_EXPLORATION.md`:
   - `Core.lean`: `Mat`, `Vec`, `IsSym`, `IsUnitDiag`, `quadForm`, `IsPsd`, `frobInner`, `sosMat`, `sosMat_isPsd`, `frobInner_sosMat_nonneg`, **`sos_dual_infeasibility`**, **`dual_frob_and_shrinkage_bounds`** (both Frobenius Cauchy-Schwarz bound AND shrinkage bound `s * (tr Z - frobInner Z M) <= tr Z`).
   - `CycleElliptope.lean`: **`c4_poly_identity`**, **`c4_primal_cond_indep_psd`**, **`c4_frustrated_dual_family`** (universal `r, q : Rat` + concrete `r=3/4` bounds `17/18` and `33/35`), **`c5_chebyshev_sos_refutation`** (universal `r >= 1/2` rank-3 chord-cancelling SOS certificate `<Z, M> = -4*r*(r+1)*(4*r^2-2*r-1)`, concrete `r=5/6` refutation `-55/81 < 0`, explicit rank-3 rational Gram completion `c5_feasible_four_fifths` at `r=4/5`, AND explicit `5/5` `4x4` submatrix completions at `r=5/6`!).
   - `CrossLdDuality.lean`: **`cross_ld_zero_sqrt_wall`** (exact quadratic-discriminant Cauchy-Schwarz over `Rat` with zero square roots!), **`cross_ld_per_locus_descent`** (`M(t) = M + t * Z_AB` linear cut clearance + zero-gap step `t*`).
   - `LocalGlobalObstructions.lean`: **`sym6_cross_ld_exact_gap`** (universal `-1/2 < rho < 1` dual + tight primal achieving `s*=(2+rho)/(3r)` + concrete `rho=0, r=7/10` and `rho=1/4, r=39/50` all `8/8` `3x3` cliques PD yet no global completion), **`skew6_all_5x5_local_vs_6x6_global`** (concrete `rho=0, r=3/5` AND `rho=1/4, r=9/20`: ALL `6/6` `5x5` principal submatrices explicitly PD-completable via rational `LDL^T`, yet universal rank-2 `Z_curl(t)` refutes global `6x6` completion + `s_AB^* <= 485/504`), **`toeplitz_ar1_hetero_bracket`** (`R_AA=Toeplitz(1,1/2,1/4)`, `R_BB=Toeplitz(1,3/5,9/25)`: `r=7/25` PD, `r=29/100` all `8/8` `3x3` cliques PD yet refuted by non-uniform `Z_het_c`, and `r=7/20` repaired along `t=7/100` strictly PD).
   - `MandatoryNegativity.lean`: **`mandatory_negativity_sharp_dim4`** (`n=3` always nonneg-completable via `x=a*b`; `n=4` universal bound `(1-r)*X_{03} <= 1 - r - (r - eps)^2`; concrete `r=2/3, eps=0` and strictly positive `r=2/3, eps=1/24` forcing `X_{03} <= -11/64` with explicit PD completions; plus `6x6` cross-LD mean `<= -1/5` at `r=3/5`).
   - `Audit.lean` + root `PsdCorrCompletion.lean` importing all modules and printing axioms for every public theorem.
4. **Companion Exact Oracle, Adversarial Fault Suite & Determinism:**
   - Copy/adapt `verify_psd_corr_completion.py` cleanly into `certificates/psd_corr_completion/verify_psd_corr_completion.py` (exact `Fraction`, zero floats, zero bare `assert`s, R4 3-mode parity `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical stdout).
   - Include a standalone adversarial fault-injection script (`certificates/psd_corr_completion/test_planted_faults.py` or `check.sh`) testing **`>= 10` planted faults** (both Python oracle faults AND Lean negative-compile fault tests verifying that corrupted constants/weights/signs fail `lake env lean`!) — every single planted fault MUST be rejected.
   - Generate `certificates/psd_corr_completion/SHA256SUMS` (verify `sha256sum -c SHA256SUMS` PASS) and run a **fresh-clone replay** (`check.sh` / `lake build` + `leanchecker --fresh` + `verify_psd_corr_completion.py` in a clean temp directory).
5. **External Writing & Public Hygiene Gate (`apros` MANDATORY):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and check `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/` if an `apros` linter exists) BEFORE writing `certificates/psd_corr_completion/README.md` and the PR description!
   - Plain, direct, evidence-led technical prose (Raz's voice, British spelling where natural, honest novelty accounting citing GJSW 1984, BJL 1996, Laurent 1997-2001, Parrott 1978, Bakonyi-Woerdeman 2011 as classical prior art and clearly isolating what the pure-`Q` Lean 4 formalization and concrete obstructions add).
   - **STRICT PUBLIC HYGIENE:**
     - ZERO em dashes (`—`) in `README.md` or PR body.
     - ZERO internal IDs (`Strike *`, `Direction *`, `Wave *`, `LPI-*`, `SOP-*`, `K-0*`, `AUDIT-*`, `PCC-*` internal shorthand if unmotivated — use mathematical names cleanly).
     - ZERO `/home/<user>` paths, ZERO model/CLI/vendor names, ZERO secrets, `WEIGHTS=0`, ZERO `__pycache__`.
   - Push the branch and open a PR on `Foundation-0/quotient-lp-bounds` via `gh pr create` (check `gh pr view` confirms `OPEN` & `MERGEABLE`).
   - Also update `certificates/psd_corr_completion/` cleanly (and optionally add 1 concise row to root `README.md` if existing certificates do so — match `#28` convention exactly!).
   - **Cleanup:** After verifying the pushed commit SHA and PR URL on GitHub, delete `/tmp/wt_strike5_psd_corr` (and any fresh-clone temp dir) cleanly.

## 3. Required Output Receipt
Write a concise receipt (`<=35L`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike5_psd_corr_completion/SUMMARY_STRIKE5_LEAN_PR.md`
containing:
- PR URL, branch name, commit SHA, `OPEN`/`MERGEABLE` status
- Exact theorem count across all modules, `lake build` RC, `leanchecker --fresh` RC, axiom audit (`propext`/`Classical.choice`/`Quot.sound` only, `0 sorry`, `0 native_decide`)
- Planted-fault count (Lean + Python) and 3-mode R4 SHA-256
- Fresh-clone replay confirmation + `apros` check result + cleanup confirmation.
