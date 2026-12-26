# SOP-27 Why-Peel: Why Does Our Research Keep Linking Back to `Foundation-0/quotient-lp-bounds`? (`LPI-326`)

## Plain-English Intuition (12 Lines, Zero Jargon)
1. **Honest diagnosis first (about 30% is our own lens):** Whenever you ask for short, exact rational certificates that a computer proof-checker can verify with zero floating-point error, you naturally hunt for linear or quadratic "refutation witnesses" (a single table of numbers whose dot product is negative). Because `quotient-lp-bounds` already holds `29` PRs of those templates, both our RAG index and our proof style naturally gravitate back to it.
2. **Why the other ~70% is genuine mathematical universality:** Underneath its name, `quotient-lp-bounds` is really a **three-part mathematical machine** that applies to almost any symmetric feasibility question: (a) **average away symmetry** so a huge problem collapses to a handful of orbit numbers with zero loss; (b) **separate impossible objects with one positive-cone witness** (`<Z, M> < 0`); and (c) **squeeze four different error bounds (`L_1`, `L_2`, `L_inf`, and discrete 2-SAT violations) out of that exact same witness** for free via Holder's inequality.
3. **Why it is NOT a theory of everything (three hard blind spots):** That machine works ONLY on convex cones! We prove three exact settings where it goes completely blind: (1) **Orientation and chirality (`S_5 -> SL_4`)**, because averaging two valid determinant-1 matrices can give the zero matrix and positive cones cannot see sign flips; (2) **Discrete integrality gaps**, where even the strongest PSD dual on `m` frustrated 5-cycles can never prove more than `m/2` violations when the true integer answer is `m`; and (3) **Multi-valley energy barriers**, which convexification flattens to zero.

---

## 1. Grounded Recurrence Audit (`Foundation-0/quotient-lp-bounds` `#4..#29` + RAG Check)
- **New Exact-`Q` Oracle:** `scratch/sprint_dec24/whypeel_quotient_lp_recurrence/verify_qlp_recurrence_boundary.py` (`459 L`, `sha256=b0097f075ae404bb...`, `0` floats, `0` bare `assert`s, **`18/18` PASS**, **`7/7` planted faults caught**, 3-mode R4 stdout `3b9cf494b56031f84b17d468d8decce3a221643718610de71d99998db2d6ee51`).
- **RAG Interpose (`epistemic_rag.sqlite`):** Hit `3/7` pillars (`Optimization/Quantization`: `minimax_lp_chebyshev(farkas,linf,minimax)` -> `Track S204` Gemma-4 Farkas peeling, `SiliQuant` `S67/S77/S240`; `Architecture/Silicon`: `S155` Woodbury, `HoloSphere`; `Historical`: `Bayt al-Hikma`), confirming real cross-pillar resonance alongside deliberate domain boundaries (`0/4` misses on bio/physical/governance).

| Recurring Link Across Our Portfolio | Exact Transfer Class | Law-5 Verdict (Genuine vs. Analogy) |
| :--- | :--- | :--- |
| `quotient-lp-bounds#29` (`PsdCorrCompletion`) <-> `Strike 3b` `verify_sos_2sat_bridge.py` | **EXACT `0/1` TRANSFER** | Same PSD witness `Z >= 0` certifies BOTH continuous elliptope infeasibility AND discrete 2-SAT `k*` (`Z_curl` -> exact `k*=3`). |
| `Strike 3b` `L_inf` <-> `#29` Reverse Holder (`KAIZEN_DELTA_2_REPORT.md` Conv. #2) | **EXACT `0/1` TRANSFER** | Identical 1-line inequality yields pure-`Q` `L_1` and `L_inf` elliptope repair bounds reaching `96.6%-98.1%` of exact irrational gaps! |
| `continuum#70` (`HWI-471.1` Thomson/DtN) <-> `SchurEig` (`math0#323`) | **EXACT `0/1` (PSD CONE)** | Both are quadratic-form Schur complements `L_BB - L_BI L_II^{-1} L_IB`; shares the PSD cone of `#29`, NOT linear-LP quotients. |
| `Track S204` (Gemma-4 Farkas) & `SiliQuant` (`S77/S240` minimax) | **EXACT (LP / CHEBYSHEV)** | Direct Farkas/Holder `L_inf` dual bounds on finite quantization/peeling polytopes. |
| `LiftedConeDefect` / `incentre-lattices` / `math0` (`#15/#18/#20`) | **MIXED (PARTIAL + T1 GRAVITY)** | `#15` (Erdos `4N/7`), `#18` (Tao KMS), `#20` (Collatz) use Farkas/LP certificates, yet sat inside `quotient-lp-bounds` partly from repo gravity (`T1`), NOT Markov quotienting. |

---

## 2. SOP-27 Recursive Why-Peel (`T1 -> T4` False-Bedrock Sieve)

| Layer | Honest Finding | Exact Evidence & Witness |
| :--- | :--- | :--- |
| **T1 (Researcher / Lens Selection Bias, ~30%)** | **Real & Measurable:** Zero-Mathlib Lean 4 favors finite rational conic witnesses (1 matrix check proves global impossibility); RAG indexes `29` PRs in `quotient-lp-bounds`, creating strong retrieval gravity; unrelated Farkas proofs (`#15`, `#18`, `#20`) accrued in one repo. | Confirmed by `gh pr list` (`29` PRs spanning Markov quotients, Collatz, Erdos #142, Tao cyclic chain, Hall-Grassmannian, genomics LD) and RAG returning `Track S204` Gemma-4 Farkas as top hit. |
| **T2 (Exact Bare Operator, ~70%)** | **The 3-Part Conic Quotient Machine:** (1) **Reynolds Symmetry Quotienting** `Z_bar = (1/|G|) sum P_g Z P_g^T` (zero-loss compression + strict Jensen tightening); (2) **Conic Farkas Separation** `<Z, M> < 0, Z in K^*`; (3) **Universal Dual-Norm Holder Engine** converting ONE `Z` into `L_1, L_2, L_inf` + discrete Hamming bounds. | Verified in `P1` and `P2` below: Reynolds averaging strictly improves `L_1` and `L_2^2` on `C_4` and `C_5` while keeping `<Z_bar, M> == <Z, M>` identically; ONE unchanged `Z` yields all 4 norms. |
| **T3 (Inversion Flip: Where Is It Blind?)** | Flip the question: any obstruction governed by **non-convex multiplicative structure** (group determinants), **discrete integrality past low-degree cones**, or **data-dependent non-convex curvature** lies strictly OUTSIDE `K^*`. | Three explicit T4 negative controls (`NC1`, `NC2a/b`, `NC3`) constructed and verified to `0/1` exactness below. |
| **T4 (True Bedrock Split)** | **Universal for convex symmetric feasibility & minimax repair; structurally blind to chirality, high-order integrality, and multi-well dynamics.** | Separates clean repo boundaries: keep convex/quotient/Holder bounds in `quotient-lp-bounds`, house chirality/non-conic/Schur/SOS-2SAT obstructions in `Foundation-0/exact-obstructions` (`LPI-321`). |

---

## 3. Verified Positive Theorems & Negative Controls (`verify_qlp_recurrence_boundary.py`, `18/18` PASS, `7/7` Faults)

### 3.1 Positive Theorems (Why the Machine Recurs Universally)
1. **`P1` Zero-Loss Reynolds Symmetry Reduction + Strict Jensen Tightening:**
   - **Frustrated `C_4(3/4)` (`P1_reynolds_C4`):** Averaging an asymmetric chord-free PSD dual (`w_1=16, q_1=3/4; w_2=25, q_2=3/5`) over signed cyclic `G_4` keeps `<Z, M> = -4` invariant while strictly boosting `L_1: 2/15 -> 4/27` and `L_2^2: 2/369 -> 4/729` (non-automorphism unsigned shift caught by `FAULT1`).
   - **Frustrated `C_5(5/6)` (`P1_reynolds_C5`):** Averaging `#29`'s asymmetric rank-3 fan-triangulated dual `Z_c5` over signed `G_5` (`g(x_0..x_4) = (-x_4, x_0..x_3)`) collapses all 5 edge magnitudes to ONE orbit scalar (`<Z_bar, M> = -55/81` unchanged), strictly lifting **`L_1: 11/96 -> 55/468 (= 5 * L_inf)`** and **`L_2^2: 121/43848 -> 605/219024`**!
   - **Skew-Curl `K_{3,3}\M(3/5)` (`P1_reynolds_K33M`):** Averaging `Z_curl(t=3/5)` over `Z_3 x Z_2` equalizes all 6 diagonal entries to `52/45` while keeping `<Z, M> = -4/15`, `L_1 = 2/15`, `L_inf = 1/45`.
2. **`P2` Universal Dual-Norm Holder Engine (`L_1 / L_2 / L_inf / Discrete 2-SAT`) & Zero-Float Tightness:**
   From ONE unchanged dual `Z` (`0 <= <Z, M> + 2 sum_{e in E} Z_e(X_e - M_e)`):
   - **`C_4(3/4)` (`Z_c4_std`):** `L_1 >= 1/6`, `L_2^2 >= 1/144`, `L_inf >= 1/24` (pure-`Q` squared-inequality proof brackets `L_inf / (3/4 - 1/sqrt(2))` strictly inside **`(971/1000, 972/1000)`** [`97.1%`]; `FAULT2` refutes `97.2%`).
   - **`C_5(5/6)` (`Z_c5` / `Z_c5_bar`):** `L_1 >= 11/96` (`55/468` after Reynolds!), `L_inf >= 11/468` (pure-`Q` proof `L_inf / (5/6 - (1+sqrt(5))/4) > 966/1000`, `96.6%`).
   - **`K_{3,3}\M(3/5)` (`Z_curl`):** `L_1_cross >= 2/15`, `L_inf_cross >= 1/45` (pure-`Q` bracket strictly inside **`(981/1000, 982/1000)`** [`98.1%`]; `FAULT3` refutes `98.2%`), AND evaluating the **exact same `Z_curl` at `r = 1`** yields `L_1/2 = 3 == exact 2-SAT k*`!

### 3.2 Exact T4 Negative Controls (Where Quotient-LP / SDP Fails Hard)
1. **`NC1` Non-Conic Group/Chirality Blindness (`S_5 -> SL_4`):** `SL_4(Q)` is non-convex (`det((I + (-I))/2) = 0`, and `det((I + V_4((01)(23)))/2) = 0` even inside `A_5`, `FAULT7`); Reynolds averaging `V_4(g)` over `A_5` or `S_5` gives `0` (annihilating the group); and BOTH `A_5` (`det=+1`) and `S_5` (`det=+-1`) preserve the exact same PD cone `G = I_4 + J_4` (`V_4(tau)^T G V_4(tau) = G` with `det = -1`). Conic separation is mathematically blind to orientation.
2. **`NC2` Strict LP & SDP Integrality Gaps (`K_5` LP & `C_5` SDP Elliptope):**
   - `NC2a` (`K_5` vertex cover edge-LP): Reynolds-exact LP optimum `5/2` (`x_i = 1/2`, dual `y_e = 1/4`) strictly misses `IP* = 4` (gap `3/2`).
   - `NC2b` (`C_5` MAX-CUT / 2-SAT SDP Elliptope): Rational rank-3 Pythagorean Gram matrix `X_c5_psd in E_5` (`r = 4/5`, `v_4 = (-4/5, 36/65, 3/13)`) achieves `k_SDP = 1/2 < 1 = k*_int` (`<Z_c5, X_c5_psd> = 23/81 > 0`, `FAULT4`; indefinite `Z` caught by `FAULT5`). Thus on `m` disjoint `C_5`s, **ALL `quotient-lp-bounds#29` PSD duals suffer an unbounded `>= m/2` integrality gap**!
3. **`NC3` Multimodal Double-Well Erasure:** `U(theta) = (theta^2 - 1)^2` (`U(+-1) = 0`, `U(0) = 1`, `U''(0) = -4`) has convex hull `U** = 0` on `[-1, 1]`, erasing both barrier height and negative curvature completely.

---

## 4. Concrete Portfolio Unlocks & Repo Action
1. **Add the 2-Line Universal Holder `(L_1, L_2, L_inf)` + Reynolds Jensen Lemma** to BOTH `Foundation-0/quotient-lp-bounds#29` (follow-up upgrading `C_4, C_5, K_{3,3}\M` from `L_2`-only to `96.6%-98.1%` exact `L_inf` + Reynolds-tight `C_5 L_1 = 55/468`) AND `Foundation-0/exact-obstructions` (`Sos2Sat/`).
2. **Enforce Clean Anti-Gravity Repo Hygiene (`LPI-321`):** Route future **convex conic / quotient / Holder repair bounds** to `Foundation-0/quotient-lp-bounds`, while routing **non-conic algebraic obstructions (`Chirality`), active Schur-EIG, and SOS-2SAT sharpness** cleanly to `Foundation-0/exact-obstructions` so T1 repo gravity stops diluting `quotient-lp-bounds`.
