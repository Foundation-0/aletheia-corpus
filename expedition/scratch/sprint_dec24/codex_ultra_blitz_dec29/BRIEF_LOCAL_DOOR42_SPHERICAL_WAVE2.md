# Door 42: Exact-Rational Spherical Code Frontier Wave 2 — Clearing Henry Cohn's Live 12-Place Table Across Dimensions 13–20 and 25–32

## Context
Our Wave 1 spherical-code sweep (`door33_spherical_codes_dim22_23/`, now shipped as `Foundation-0/quotient-lp-bounds#32`) verified **80 distinct exact-rational spherical code improvements** across dimensions 21–24 (`2,824,408` exact pairs checked, zero floats in verifier) clearing Henry Cohn's live 12-place table (`spherical-codes.org`).

## Objective
Push this exact-rational algebraic-lift + coordinate-refinement engine across the **adjacent untapped high-dimensional regimes — Dimensions `13–20` AND `25–32` (EXCLUDING dims 21–24 already shipped in `quotient-lp-bounds#32`)** — to discover, construct, and exact-rationally certify **dozens to 100+ NEW strict improvements clearing Henry Cohn's live 12-place table (`https://spherical-codes.org/`)**!

### High-Payoff Targets & Constructions
1. **Live Prior-Art Pinning (`spherical-codes.org`, Law 4):**
   - Fetch LIVE `https://spherical-codes.org/` tables AND credited public coordinate files for dimensions `13–20` and `25–32` (also check `neilsloane.com/packings/` if needed for credited public seeds). Pin fetched pages/tables + UTC timestamps + SHA-256 hashes under `prior_art/`.
   - **STRICTLY EXCLUDE** dimensions `21, 22, 23, 24` (already covered by Wave 1) so every single certificate in `Door 42` is 100% net-new!
2. **Algebraic Design & Lattice Shell Lifts (Pure Structure — N1/N2):**
   - **Barnes–Wall $\mathrm{BW}_{16}$ ($\Lambda_{16}$), Nordstrom–Robinson, Kerdock, Preparata, Reed–Muller $\mathrm{RM}(1,4)/\mathrm{RM}(2,5)$, Golay/Leech-derived slices & extensions (`d = 16, 17, 18, 19, 20, 25, 26, 27, 28, 29, 30, 31, 32`)**, Coxeter–Todd $K_{12}$ lifts into $d=13..15$, and **orthogonal-shell / polar-cap / antipodal-extension / Steiner-system lifts**!
   - **Exact Stereographic / Pythagorean-Tuple Rational Projection:** Every final vector $v_i \in \mathbb{Q}^d$ MUST lie **EXACTLY on the unit sphere $S^{d-1}$** ($\sum_{j=1}^d v_{ij}^2 = 1$ in exact `fractions.Fraction` / integer common-denominator arithmetic, ZERO floating-point tolerance!) with strict rational inequality:
     $$\max_{i < j} \langle v_i, v_j \rangle < t_{\text{Cohn}}(d, N)$$
     clearing Cohn's published 12-decimal ceiling strictly (not merely by float rounding!).
3. **High-Precision Local Continuous Refinement + Exact Rational Lifting:**
   - For promising high-density sizes in `d ∈ [13..20] ∪ [25..32]` where credited public coordinates or algebraic starting configurations have slack under $L_p$-Riesz / minimax log-sum-exp smoothing + L-BFGS / sequential quadratic programming / active-set minimax optimization (written cleanly in fast C11 `-O3 -march=native` or vectorized NumPy!), optimize the maximum pairwise inner product strictly below Cohn's 12-place ceiling, then lift to **exact rational unit vectors on $S^{d-1}$** via exact inverse stereographic projection of high-precision rational parameters (`v_i = (2u, 1-|u|^2)/(1+|u|^2)` so $\|v_i\|^2 = 1$ is an algebraic identity!).
   - Credit ALL starting public coordinate sources explicitly in `comparisons.csv` and `README.md` (separating pure algebraic lifts from coordinate refinements transparently!).
4. **Zero-Shared-Code Exact Rational Independent Verifier (Laws 3 & 4):**
   - Write a standalone, **zero-float (`int` + `fractions.Fraction` ONLY)** Python verifier `verify_door42_spherical_codes.py` (ZERO bare `assert`s; R4 3/3 clean under `-I -B`, `-I -O -B`, `-I -B -W error`) that:
     - Verifies exact unit-sphere membership $\|v_i\|_2^2 = 1$ for every point in every certificate,
     - Exhaustively verifies $\langle v_i, v_j \rangle < t_{\text{Cohn}}(d, N)$ across ALL $\binom{N}{2}$ pairs in exact rational/integer arithmetic,
     - Verifies non-redundancy (marks inherited $N-1$ improvements vs explicit new constructions),
     - Includes adversarial mutation tests (perturbing a coordinate off $S^{d-1}$ or bumping one pair above Cohn's ceiling MUST fail!),
     - Seals everything with `SHA256SUMS`.

## Hard Operational Constraints
- **DO NOT touch GPU (`CUDA_VISIBLE_DEVICES=""`) and DO NOT run `lake build` (NO Lean!).**
- Keep RAM `< 2 GiB`, CPU threads `<= 4`.
- Keep individual JSON certificate files compact (exact integer numerators + common denominator / stereographic rational encoding or exact `Fraction` pairs, well under GitHub limits).

## Required Deliverable
Write the complete report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door42_spherical_codes_wave2/DOOR42_SPHERICAL_CODES_WAVE2_REPORT.md`
containing per-dimension breakdown (`d = 13..20, 25..32`), complete `comparisons.csv` against live `spherical-codes.org`, algebraic lift vs refinement breakdown, total exact rational pairs verified, R4 3/3 receipts, SOP-27 Why-Peel, and `SHA256SUMS`.
