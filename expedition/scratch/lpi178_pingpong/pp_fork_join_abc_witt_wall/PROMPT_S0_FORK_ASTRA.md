# Multi-Architecture Ping-Pong — Stage `S0_FORK_ASTRA` (Blinded Fork A: Exact F_p-Rank Tomography of r=512(l+3) & Tower Collapse/Obstruction)

## Workspace
- Shared workdir (put helper scripts/experiments in `work/`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_fork_join_abc_witt_wall`
- Target PR staging repo (only final formalizer/stager writes/commits here): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_abc_witt_rank_wall`
- Target branch: `feat/witt-jet-rank-wall-and-sub7-abc-slope`
- **MANDATORY OUTPUT FILE:** Write your complete structured memo to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_fork_join_abc_witt_wall/STAGE_S0_FORK_ASTRA.md`!

## Visible Prior Stage Outputs
(Blinded first stage — read only the Problem Specification and referenced repo artifacts; do NOT read sibling blinded outputs.)

## Problem Specification
# Frontier Strike: Breaking (or Proving the Exact Structural Wall of) the Witt/Jet-Elimination Rank `r = 512(l+3)` & Sub-7 Projective `abc` Slope

## Context on Disk
- Local checkout of `lsernau/abc-lean@6b1a33c` (search under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` — e.g. `scratch/lpi178_pingpong/pp5_mistral_opus_pr211/scratch_r1/abc-lean` or `scratch/portals/`).
- Prior exact walls & results already established in `Foundation-0/math0`:
  - `math0#268` (`threshold_quadratic_m_wall`, $O(m^2)$ stock wall; see `scratch/lpi173_blitz/neon_duo_sub765_abc/FINDINGS.md`).
  - `math0#279` (exact binary Witt pole-cap threshold jump $\lceil 4g/3 \rceil \to \lceil 7g/5 \rceil$ — see `scratch/portals/openai_math_pr10/astra_hard_peel/HARD_PEEL_1K_REPORT.md`).
  - `math0#211` / `#270` (`scratch/portals/math0_pr211_270/REPORT.md` — flagged `r = 512(l+3)` in `OneDenominator` / `JetElimination` as the core driver of the double-exponential tower & Waring/abc thresholds `E(2) = 86`, `E(5) = 110`).

## Three Concrete Frontier Objectives
1. **Exact $\mathbb{F}_p$-Rank & Elimination Tomography of `r = 512(l+3)` (`OneDenominator` / `JetElimination`):**
   - Extract the exact matrix/linear-algebraic structure behind `r = 512(l+3)` in `lsernau/abc-lean@6b1a33c` (`OneDenominator`, `JetElimination`, `WittBounds`, `FormBounds.threshold`).
   - Compute exact $\mathbb{F}_p$-ranks (for $p \in \{2, 3, 5, 7\}$ and small $(l, m, g)$) using exact integer/finite-field Gaussian elimination (ZERO floats!).
   - Determine whether the true $\mathbb{F}_p$-rank collapses polynomially / linearly (lowering the tower or cutting the `512` factor dramatically!) OR prove an exact sharp lower bound / obstruction on the elimination rank.
2. **Sub-7 Projective `abc` Slope & Sharp Effective Threshold (`< 7.374375`, `< 7.0`, `E(42) < 300`, `E(2) < 70`):**
   - Test higher-symmetry projective auxiliary polynomials ($k$-variable homogeneous projective forms, pole-cap binary Witt threshold $\lceil 7g/5 \rceil$ vs $\lceil 4g/3 \rceil$, sharpened discrete Gumbel / non-product entropy measures, or non-uniform weight profiles) to either break `< 7.374375` / `< 7.0` unconditionally OR prove the exact minimax lower bound of the projective-auxiliary-form family!
3. **Unconditional Pure-`Init` Lean 4.36.0 Formalization + Exact Python Verifier (`3x R4`):**
   - Formalize the sharpest proved theorems (positive collapse / tightened slope / sharpened constant OR exact minimal rank/slope obstruction) in **100% Pure-`Init` Lean 4.36.0** (`0` Mathlib, `0` `sorry`, `0` custom axioms, `lake build --wfail` + `leanchecker -v` + `leanchecker --fresh` PASS) staged in `scratch/pr_stage/pr_math0_abc_witt_rank_wall/` on branch `feat/witt-jet-rank-wall-and-sub7-abc-slope`.
   - Include a zero-shared-code exact-$\mathbb{Z}/\mathbb{Q}/\mathbb{F}_p$ Python verifier passing `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, zero floats, zero bare `assert`s).
   - Strict hygiene: zero internal IDs, zero model/CLI/vendor names, zero `/home/` paths, zero `Co-Authored-By`, author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.


## Stage `S0_FORK_ASTRA` Instructions (Blinded Fork A: Exact F_p-Rank Tomography of r=512(l+3) & Tower Collapse/Obstruction)
Work BLINDED and independently on Objective 1 (and its exact impact on Objective 2). Locate the local lsernau/abc-lean@6b1a33c checkout on disk, extract the exact definitions of OneDenominator, JetElimination, r = 512(l+3), and FormBounds.threshold. Write an exact-Z/F_p Python script work/fp_jet_rank_exact.py computing exact F_p-ranks for p in {2,3,5,7} and small (l,m,g), and prove either a sharp reduction of the 512(l+3) jet/Witt dimension (integrating the pole-cap binary Witt threshold ceil(7g/5) from math0#279 if it strengthens elimination!) OR the sharpest exact minimal obstruction / lower bound explaining why 512(l+3) resists polynomial collapse. Record ALL verbatim definitions, exact tables, and full proofs in STAGE_S0_FORK_ASTRA.md.

## Hygiene Rules (Mandatory)
- Zero leaks in committed files: no `/home/<user>`, no internal IDs, no model/CLI/vendor names, no `Co-Authored-By`, no `.olean`.
- Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`, 0 `sorry`/custom `axiom`/`native_decide`, standard axioms only, `leanchecker -v` & `--fresh`).
- Independent exact-integer/`Fraction` Python verification (`0 float`, `0 bare assert`, `3× R4` byte-identical).
- Author & Committer for any local commit: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Do NOT `git push` or `gh pr create`.
