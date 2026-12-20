# Multi-Architecture Ping-Pong — Stage `S0_SCOUT` (Pre-Scout & Exact F_p-Rank Probe (GLM 5.3))

## Workspace
- Shared workdir (put helper scripts/experiments in `work/`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_fable_triangle_abc_wall`
- Target PR staging repo (only final formalizer/stager writes/commits here): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_fable_triangle_abc_wall`
- Target branch: `feat/sub7-abc-and-witt-rank-wall`
- **MANDATORY OUTPUT FILE:** Write your complete structured memo to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_fable_triangle_abc_wall/STAGE_S0_SCOUT.md`!

## Visible Prior Stage Outputs
(Blinded first stage — read only the Problem Specification and referenced repo artifacts; do NOT read sibling blinded outputs.)

## Problem Specification
### Crown-Jewel Problem Specification — Asymmetric Triangle (`GLM 5.3 Scout -> 1x Fable 5.2 Leap -> Astra 6.3 Adversary -> Mistral 5 Flash Lean Prover -> DeepSeek 1214 Verifier`)

**Target:** Breaking (or Proving the Exact Structural Wall of) the Double-Exponential `abc` Tower & Sub-7 / $E(42) < 300$ Barrier in `lsernau/abc-lean@6b1a33c` (`math0#268` × `math0#211`).

#### Exact Context on Disk
- Stock `lsernau/abc-lean@6b1a33c` (located in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp5_mistral_opus_pr211/scratch_r1/abc-lean` or check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` for `abc-lean` checkouts) yields `abc_explicit` with double-exponential height tower driven by:
  1. The Witt / jet-elimination dimension `r = 512(l+3)` (`OneDenominator` / `JetElimination` — flagged in PR `#211` `studies/post-abc-frontier-atlas/STRATEGIES.md` §5, saved under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/`).
  2. The $O(m^2)$ stock obstruction `threshold_quadratic_m_wall` proved in our freshly shipped `Foundation-0/math0#268` (docs at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon_duo_sub765_abc/FINDINGS.md`), which broke the 1-var Gumbel `7.552559` and `7.5` walls down to exact rational slope `11799/1600 = 7.374375` ($E(42) = 390$, $E(2) = 86$ collapsing Waring from $2^{2^{113}+6}$ to $2^{2^{86}+6}$) on 100% unmodified stock `abc-lean`, yet hit the $O(m^2)$ wall blocking slope `< 7` and $E(42) < 300$.

#### Three Exact Objectives (Seek the Highest-Impact Unconditional Breakthrough!)
1. **Objective 1 — Exact $\mathbb{F}_p$-Rank & Elimination Tomography of `r = 512(l+3)` / `OneDenominator`:**
   - Does the true $\mathbb{F}_p$-rank of the Witt / jet-elimination matrix collapse polynomially (unlocking a **single-exponential** or drastically lower-tower `abc` bound!) OR does it inherently grow exponentially (in which case prove an exact, sharp algebraic lower-bound obstruction theorem)?
2. **Objective 2 — Sub-7 Projective `abc` Slope & $E(42) < 300$ / $E(2) < 70$:**
   - Can a higher-symmetry projective auxiliary polynomial (e.g. $k$-variable homogeneous projective form, sharpened non-product discrete Gumbel / entropy measure, or direct jet-elimination decoupling replacing `FormBounds.threshold` / `OneDenominator`) shatter `7.374375` strictly below **`7.0`** and push $E(42) < 300$ (or $E(2) < 70$)?
3. **Objective 3 — Clean Unconditional Lean 4.36.0 Verification:**
   - Every proved theorem (positive collapse, sharper slope `< 7.374375` / `< 7.0`, sharper $E(n)$ / Waring threshold `< 2^(2^86+6)`, OR exact structural obstruction) MUST be formalized in clean, zero-`sorry`, zero-custom-axiom Lean 4.36.0 (`-DwarningAsError=true`, `leanchecker -v`, plus `--fresh` on Pure-`Init` certificate modules) with an independent `3× R4` exact Python oracle (`0 float`, `0 bare assert`), zero leaks, CLA `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.


## Stage `S0_SCOUT` Instructions (Pre-Scout & Exact F_p-Rank Probe (GLM 5.3))
Locate the stock lsernau/abc-lean@6b1a33c checkout on disk, extract verbatim Lean definitions and exact parameter dependencies of OneDenominator, JetElimination, r = 512(l+3), FormBounds.threshold, and our #268 threshold_quadratic_m_wall (from scratch/lpi173_blitz/neon_duo_sub765_abc/FINDINGS.md and scratch/portals/math0_pr211_270/REPORT.md). Write a clean exact Python script in work/f_p_rank_probe.py measuring exact F_p-ranks of the jet/Witt elimination matrices for p in {2,3,5,7} and small (l,m), plus exact projective 2-var vs 3-var discrete Gumbel slope tables. Summarize ALL verbatim formulas, exact file:line pointers, and empirical tables cleanly in STAGE_S0_SCOUT.md so Stage S1 needs ZERO setup turns!

## Hygiene Rules (Mandatory)
- Zero leaks in committed files: no `/home/<user>`, no internal IDs, no model/CLI/vendor names, no `Co-Authored-By`, no `.olean`.
- Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`, 0 `sorry`/custom `axiom`/`native_decide`, standard axioms only, `leanchecker -v` & `--fresh`).
- Independent exact-integer/`Fraction` Python verification (`0 float`, `0 bare assert`, `3× R4` byte-identical).
- Author & Committer for any local commit: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Do NOT `git push` or `gh pr create`.
