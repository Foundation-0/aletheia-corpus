# Door 18 — Arithmetic Tensor Complexity (`63/2` Tariff + `CUT` Cone) × Fast Matrix Multiplication (`FMM` Oblique / Ternary Flip-Graph / Exact Lower Bounds & Search Acceleration)

**Scope:** Non-Claude frontier mathematics & compute-multiplier engineering (`gpt-6.3-astra xhigh`, ZERO Lean — Lean pool is held by other workers; ZERO GPU; exact stdlib Python `int`/`fractions.Fraction` verification R4 3/3 byte-identical).

## Grounding Inputs (Read-Only, Bounded Slices — Zero Clones)
1. **Door 8A Sharp Arithmetic Tensor Complexity Tariff (`72 -> 36 -> 63/2`):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door8_tariff_and_saturation/DOOR8_TARIFF_AND_SATURATION_REPORT.md`
2. **Door 11 Complementary-Cap Presolver & `CUT` Realization:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door11_quotient_lp_presolver/DOOR11_QUOTIENT_LP_PRESOLVER_AND_CUT6_REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door11_quotient_lp_presolver/complementary_cap_presolve.py`
3. **Door 7 `GramControl` & Door 9 Compact $G_2$ 3-Form (`1,344` signed Fano automorphisms):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door9_logdet_g2_unification/DOOR9_LOGDET_G2_UNIFICATION_REPORT.md`
4. **Prior FMM Oblique Records / `dronperminov` / `t-core` / Ternary Search Artifacts (Read Summaries First!):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/`

## Output Directory
Write ALL new artifacts inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door18_tensor_complexity_fmm/`

## Three Coupled Frontier Objectives (Strict Law-5 Exact-Operator Discipline — Zero Smuggling, Ruthless Falsification!)

### Part A — Exact-Operator Bridge Test: Does `gln`'s Swap-Array Tensor Lower Bound (`63/2` Tariff) Transfer to FMM Bilinear Tensor Rank?
1. Strip all labels (`Stage A -> B`): compare the EXACT axioms of `gln`'s `SwapArrayLowerBound` (finite-grid subadditive marginals / complementary-cap tariff $x \ge \frac{2\gamma^3\log 2}{63}\rho^2$, $n^2 t \ge 8\gamma/7$) against the axioms of **bilinear matrix multiplication tensor rank** $R(\langle n,m,p\rangle)$ over $\mathbb{F}_2$, $\mathbb{Z}$, and $\mathbb{Q}$, AND **monotone / nonnegative / support-union / oblique-slice** tensor rank!
2. **Test BOTH sides rigorously:**
   - **Signed / Cancellative FMM ($\mathbb{F}_2, \mathbb{Q}$):** Construct an explicit minimal counterexample (e.g., Strassen $\langle 2,2,2\rangle$ rank `7 < 8`!) showing WHERE signed cancellation breaks subadditivity / complementary-cap monotonicity — OR if a signed-invariant sub-functional (such as slice rank / analytic rank / support-cut rank / Strassen's substitution rank) DOES satisfy the exact `SwapArrayLowerBound` axioms, prove the exact typed transfer theorem!
   - **Support / Nonnegative / Oblique-Slice Regime:** Test whether the `63/2` tariff + Door 11's `CUT`-cone inequalities yield **strictly sharper exact rational lower bounds** on nonnegative/support-monotone/oblique matrix multiplication rank or tensor-network contraction cut complexity compared to classical rank/flattening bounds!

### Part B — Exact Discrete Cubic / $G_2$ & `GramControl`-Style Invariants for Bilinear FMM Flip-Graph Equivalence & Pruning
In `dronperminov/fastmatrixmultiplication` and `fmm-oblique-records`, flip-graph search spends massive effort revisiting gauge-equivalent schemes under $(\mathrm{GL}_n \times \mathrm{GL}_m \times \mathrm{GL}_p) \rtimes S_3$ (or finite signed-permutation / $\mathbb{F}_2$ orbit symmetries) and getting trapped in local plateaus!
1. Test whether **pairwise Gram invariants** of an FMM factor triple $(U, V, W)$ are blind to distinct non-equivalent FMM schemes (just like Door 7's `GramControl` and Door 9's $\mathrm{SO}(7)/G_2$!) while **sparse 3-body cubic invariants** ($\sum_r u_{ir} v_{jr} w_{kr}$ / triple contractions / ternary support cuts) cleanly separate flip-graph equivalence classes!
2. Furthermore, test an **Octonionic / $G_2$ Multiplication Tensor Benchmark (`<7,7,7>` Fano cross-product / `<8,8,8>` octonion multiplication)**:
   - Standard naive octonion multiplication takes `64` scalar multiplications; known bilinear rank of octonion multiplication $\mathbb{O}$ over $\mathbb{Q}$ / $\mathbb{R}$ is bounded between `22` and `30` (De Groote / Howell-Lafon / Cariow; and for the 7D imaginary Fano cross-product $u \times_{\mathbb{O}} v$, naive `42` MACs vs bilinear rank!).
   - **HIGH-VALUE CONCRETE TARGET (directly multiplies Door 16's `FanoToricApexLayer` too!!):** Compute the EXACT bilinear rank (or beat the best-known explicit exact-$\mathbb{Q}$ / ternary $\{-1,0,1\}$ bilinear algorithm!) for BOTH:
     1. The **7D Fano octonionic cross product** $u \times_{\mathbb{O}} v$ (naive `42` multiplies — can we find an explicit exact-$\mathbb{Z}$/ternary bilinear algorithm with `<= 21` or even `<= 18` scalar multiplies, giving a **2×+ exact algebraic compute multiplier** directly usable inside Door 16's `FanoToricApexLayer`?!), AND
     2. Full **8D octonion multiplication** $\mathbb{O}$ & **Split-octonion multiplication** $\mathbb{O}_s$ (used in Door 14!), AND check our exact flip-graph + complementary-cap search on standard FMM targets (`<2,2,3>`, `<2,3,3>`, `<3,3,3>` over $\mathbb{F}_2$ / $\{-1,0,1\}$ against `local49` records!).

### Part C — Exact-$\mathbb{Q}$ Verification (R4 3/3) & Honest Accounting
1. Write `verify_door18_tensor_fmm.py` (stdlib Python `int`/`fractions.Fraction`, ZERO floats, ZERO bare `assert`s, R4 3/3 byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error`) that:
   - Verifies EVERY discovered bilinear algorithm (for Fano cross product $u \times_{\mathbb{O}} v$, octonion $\mathbb{O}$, split-octonion $\mathbb{O}_s$, and any FMM `<n,m,p>` schemes) **symbolically and identically over $\mathbb{Z}$ / $\mathbb{Q}$** (zero error, checking every single tensor entry $T_{ijk} = \sum_{r=1}^R U_{ir} V_{jr} W_{kr}$!),
   - Verifies the exact transfer theorem OR minimal counterexample for Part A (swap-array `63/2` tariff vs bilinear FMM),
   - Benchmarks exact flip-graph / branch-and-bound pruning speedup with controlled seeds & matched compute budgets!
2. Write `DOOR18_TENSOR_COMPLEXITY_X_FMM_REPORT.md` with:
   - Crisp top verdict table (`PROVED` / `FALSIFIED` / `OBSTRUCTION` / `NEW_EXACT_SCHEME` with honest Law-4 novelty check against classical Karatsuba/Strassen/De Groote/Cariow/local49 bounds!).
   - Exact bilinear rank & exact integer $(U, V, W)$ matrices for every verified scheme (especially 7D Fano cross-product $u \times_{\mathbb{O}} v$, $\mathbb{O}$, $\mathbb{O}_s$, and FMM!).
   - R4 3/3 receipt + `SHA256SUMS`.
   - Final verdict line: `# VERDICT: DOOR18_TENSOR_FMM_CERTIFIED` (or `# VERDICT: DOOR18_PARTIAL_OBSTRUCTION`).
