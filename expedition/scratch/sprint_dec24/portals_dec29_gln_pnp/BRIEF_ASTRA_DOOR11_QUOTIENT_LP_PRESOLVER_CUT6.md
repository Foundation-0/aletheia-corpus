# Worker Brief — Door 11 (Unlock #2 Engineering Wing · Tier 1 · ZERO Lean / ZERO GPU): Exact Complementary-Cap Block-Elimination Presolver & `CUT_6` $t^*=2/5$ Metric-Cone Separation Engine for `Foundation-0/quotient-lp-bounds`

**Environment & Hygiene Rules (STRICT):**
- CPU-only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`. **ZERO GPU use, ZERO Lean builds (`lake build` / `lean`), ZERO edits to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/quotient-lp-bounds` directly** (inspect it read-only; stage all new code, benchmarks, and PR-ready module files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door11_quotient_lp_presolver/`!).
- All Python modules & verifiers MUST be stdlib-only exact-$\mathbb{Q}$ (`fractions.Fraction`, `int`, ZERO floating-point arithmetic in exact proofs/certificates, ZERO bare `assert`s) and pass R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout + SHA-256).

---

## Scientific Context (Read Bounded Reference Files First)
1. Read the relevant sections of:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/NEON_ROUND3B_BEDROCK_PEEL_AND_PROFOUND_UNLOCKS.md` (Section 2 C1/C2 & Section 4 Unlock #2)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/neon_bedrock_checks/verify_neon_round3b_bedrock.py` (C1 $\mathrm{CUT}_6$ $t^*=2/5$ & C2 complementary-cap modularity theorem)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door4_extremal_rigidity/DOOR4_EXTREMAL_RIGIDITY_REPORT.md` (the `quotient-lp` potential = unit-flow optimum `5` on the 4-leg 2-stratum moduli graph)
2. Inspect read-only `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/quotient-lp-bounds` (structure, existing exact-$\mathbb{Q}$ solvers/certificates/tests, style conventions, and open PRs via `gh pr list --repo Foundation-0/quotient-lp-bounds --limit 20` so we fit seamlessly into the real repo architecture with zero duplication!).

## Core Objective (Turn Pure Math Into Verified Exact-$\mathbb{Q}$ Presolver & Separation Software)
Our Langlands / `constantterm/gln` Why-Peel uncovered two sharp combinatorial-LP operators that transfer **verbatim** (zero smuggling, Law-5 exact operator!) into `Foundation-0/quotient-lp-bounds`:

### Part A — Exact Complementary-Cap Block-Elimination Presolver (`complementary_cap_presolve.py`)
1. **Underlying Exact Theorem (Zero-Floating-Point Exact-$\mathbb{Q}$ Certificate):**
   Given a subadditive / triangle-constrained nonnegative capacity/potential functional $\delta$ on a finite set system or quotient-LP constraint block where:
   - Lower marginal caps $\delta(s_i) \ge D \cdot w(s_i)$ hold across a partition/cover $\{s_i\}$ of $Z$, AND
   - An upper aggregate cap $\delta(Z) \le D \cdot w(Z)$ holds with $\sum_i w(s_i) = w(Z)$ and subadditivity $\delta(Z) \le \sum_i \delta(s_i)$ (or complementary-pair caps $\delta(s) \le D|s|$ and $\delta(Z \setminus s) \le D|Z \setminus s|$ with attained total $\delta(Z) \ge D|Z|$):
   Then **EVERY** variable in the tight complementary block is forced to exact equality $\delta(s_i) = D \cdot w(s_i)$ in $O(m)$ linear time BEFORE invoking simplex / exact rational LP!
   - Also implement the **exact adversarial negative guard**: show explicitly (reproducing the $U_{1,2}$ extreme-nonmodular counterexample + the 3 shared-parity 4-bit counterexamples!) that dropping EITHER complementary cap or subadditivity breaks exact proportionality, so the presolver MUST emit a machine-checkable **Farkas-style exact-$\mathbb{Q}$ tightness certificate** proving every eliminated variable is forced with **0 shift** in the LP optimum!
2. **Integration with `Foundation-0/quotient-lp-bounds` Benchmark Suite:**
   - Run the presolver on BOTH:
     (a) Real benchmark instances / graph families inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/quotient-lp-bounds` (check which exact LP formulations exist there — quotient-LP / Farkas / Delsarte / timecut / ring-loading / flow-cut duals!), AND
     (b) A clean structured family of **tight-cap quotient-LP + moduli-graph flow-potential + metric-cut instances** (including Door 4's 4-leg 2-stratum moduli graph with optimum `5`, multi-stratum generalizations up to 64+ vertices/arcs, and exact tight-cap vs loose-cap stress tests!).
   - **Falsifiable Kill Gate (STRICT):** Exact rational LP optimum BEFORE presolve MUST equal exact rational LP optimum AFTER presolve on **100%** of instances (`0` rational discrepancy in `fractions.Fraction`), with measured exact variable/constraint reduction counts and wall-clock speedup vs unpresolved exact-$\mathbb{Q}$ LP! If real `quotient-lp-bounds` instances have 0 tight complementary blocks (honest negative on existing instances vs positive on moduli/cut-packing class!), report that **100% honestly** — zero inflation!

### Part B — Exact-$\mathbb{Q}$ $\mathrm{CUT}_6$ / Metric-Cone Separation & `SwapArrayLowerBound` Dual-Certificate Engine (`cut6_tariff_cert.py`)
1. Implement an independent, exact-$\mathbb{Q}$ Farkas / cutting-plane verifier for the **`SwapArrayLowerBound` metric-tariff polytope** ($n = 2, 3, 4$, $\gamma \in \{1/2, 3/4, 1\}$):
   - Certify the exact $n=2, \gamma=1$ projected optimum $t^* = 2/5$ ($d_{11} = 4/5$) with BOTH:
     - **Exact Primal $\mathrm{CUT}_6$ Decomposition** (nonnegative exact-$\mathbb{Q}$ weights on the 5 cuts of $K_6$ — verifying 0 pentagonal/hypermetric violations!), AND
     - **Exact Dual Farkas Certificate** proving $t \ge 2/5$ for EVERY feasible metric in the polytope!
   - **Push BEYOND $n=2$ (Genuine New Mathematical Discovery!):** Compute the EXACT rational projected optimum $t^*(n, \gamma)$ for **$n = 3$ and $n = 4$** (at $\gamma = 1$ and $\gamma = 1/2$) inside the metric cone (`MET`) AND check whether the $n=3$ optimum still lies inside the cut cone (`CUT`) or hits a genuine **pentagonal / $K_{2,3}$ hypermetric separation gap** (`MET \ CUT`)!! Also compute the exact rational integral / discrete limit constant $c^*(n)$ approaching the continuum $43/48$ (comparing directly against Door 8A's `72 -> 36 -> c*` scaling!).

### Part C — PR-Ready Staging & Exact Verification (`check_door11.sh` + `VERIFICATION.txt`)
- Write a single standalone verification script `verify_door11_presolver_and_cut6.py` testing BOTH Part A (presolver soundness, `0` rational optimum shift, Farkas certificate check, negative guard on $U_{1,2}$ & 4-bit CEs, variable-reduction benchmark) AND Part B (`t*(n, gamma)` exact primal+dual certificates for $n=2, 3, 4$, `MET` vs `CUT` gap check).
- Run R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`), verify byte-identical stdout + SHA-256, `0` bare `assert`s, `0` floats in exact proofs, `0` `__pycache__`.

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door11_quotient_lp_presolver/DOOR11_QUOTIENT_LP_PRESOLVER_AND_CUT6_REPORT.md` ending with `# VERDICT: DOOR11_PRESOLVER_AND_CUT6_CERTIFIED` (or honest partial/negative verdict if real `quotient-lp-bounds` instances don't exhibit tight complementary blocks). Include:
- Honest inventory of `Foundation-0/quotient-lp-bounds` open PRs & existing benchmark applicability
- Exact table of `t*(n, gamma)` for $n=2, 3, 4$ (primal + dual exact-$\mathbb{Q}$ certificates, `MET` vs `CUT` membership!)
- Presolver exact-$\mathbb{Q}$ reduction & zero-shift benchmark table + negative counterexample guards
- R4 3/3 checksum receipt (`VERIFICATION.txt`).
