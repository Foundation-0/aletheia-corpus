Perform a fast, razor-sharp **SOP-25 x SOP-27 Peel & Non-Vacuity Audit** for `LPI-161` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/`:

Complete in <= 240 seconds.

## Part 1 — Non-Vacuity Audit of P4 (`2612.03876v1`, Henriksson Lean 4 Selberg-Class GRH Counterexample)
1. Inspect `portals_hexagon/REPORT_PORTALS_HEXAGON.md` to get the exact Zenodo download URL (`doi:10.5281/zenodo.25378276`) and GitHub repo/commit (`TauCetiProject/TauCetiRoadmap@c04d95e`).
2. Download `SelbergZerosFull.lean` (or inspect via GitHub API / Zenodo API into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/selberg_audit/` — public files only, zero CAPTCHA bypass).
3. Audit `SelbergZerosFull.lean` statically AND verify the exact mathematical definition:
   - Count `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial` declarations.
   - Extract the **exact Lean `structure` / `def` of `SelbergClass` (or equivalent)** and the **exact main theorem signature**.
   - Check each of the 4 standard Selberg-class axioms:
     (S1) Dirichlet series $\sum a_n n^{-s}$ absolutely convergent for $\Re(s) > 1$ with $a_1 = 1$,
     (S2) Analytic continuation (meromorphic on $\mathbb{C}$, only possible pole at $s=1$ of finite order $m$),
     (S3) Functional equation $\Phi(s) = \omega \overline{\Phi(1-\bar s)}$ with $|\omega|=1$ and $\gamma$-factors $\Gamma(\lambda_j s + \mu_j)$ with $\lambda_j > 0, \Re(\mu_j) \ge 0$,
     (S4) Ramanujan hypothesis $|a_n| \ll_\varepsilon n^\varepsilon$ AND (S5) Euler product $\log F(s) = \sum_{n=1}^\infty b_n n^{-s}$ with $b_n = 0$ unless $n = p^k$ and $b_n \ll n^\theta$ for some $\theta < 1/2$.
   - **Key question:** Is P4's Lean theorem **genuinely non-vacuous** (satisfies all 5 Selberg axioms S1–S5 with zero hidden loopholes), OR does it weaken/omit an axiom?
   - Also check the local polynomial $P_t(X) = 1 - tX + tX^{24} - X^{25}$ with exact rational/SymPy or Python check: for which real $t$ do ALL 25 roots lie on $|X|=1$? (Check $t \in \mathbb{R}$ range — notice $P_t(X) = (1-X^{25}) - tX(1-X^{23})$!)

## Part 2 — Cross-Pollination Extraction from P1 (`NousResearch/math-and-science`)
Read `portals_nous_zenodo/REPORT_PORTALS_NOUS_ZENODO.md` and extract:
1. Top actionable items from the **60 open PRs** and **13 result dirs** (`instanton symbols`, `attention barrier`, `Clifford+T`, `spectral Turan/Wegner`, `MSRD`, `PPT dichotomy`, `Nikolaevskiy`, `factoring`, `rendezvous`, `Gaia DR4`), explicitly mapping exact operator links (Law 5 — strip labels, NO vocabulary smuggling!) to:
   - `Foundation-0/continuum` (instanton symbols vs our ASD/Yang-Mills & Schur-complement/Krein work),
   - `LPI-159` neural mediums (`attention barrier` vs our `SchurGreen`/`BorderedBessel`/`KreinStrassen` results!),
   - `Moissanite-Labs/siliquant` (`Clifford+T` / `GF(2^k)`),
   - `Foundation-0/math0` (`spectral Turan/Wegner`, `PPT dichotomy`, `proof-finder` / Palomar / Hexagon infra).
2. Summary of the self-reported verification/hygiene defects in `NousResearch/math-and-science`'s open issues.

## Part 3 — Mandatory SOP-25 x SOP-27 Recursive Why-Peel + 4-Test Sieve (`SOP27_WHY_PEEL_LPI161.md`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/SOP27_WHY_PEEL_LPI161.md` applying T1–T4 (False-Bedrock Sieve) + Future-Back Inversion + Recursive "Why?" Peeling to:
1. **The Selberg-Class Rigidity Wall (P2+P3+P4 vs our `math0` Universal Curvature-Rigidity Law `HasFullNorm`):** Why did our first scout tag P4 `NO_TRANSFER`? Peel that lexical false-bedrock (`T2/T3`): if P4 is non-vacuous, it certifies that **analytic functional equation + Ramanujan bound + continuous-parameter Euler product are NOT sufficient for GRH** — pinning down the exact minimal extra arithmetic axiom (e.g., algebraic/integral Hecke eigenvalues, bounded-degree $GL_n$ automorphy, or prime-power Haar-digit rigidity) required for critical-line rigidity!
2. **Strike 2A Surprises (`FB-02` `v_5=9` not `8`, `FB-13` branch-crossing vs stationarity, `FB-15` 10th sexagesimal digit `18` vs `17`):** Summarize from `math_resurrections/SUMMARY_STRIKE2A_MATH.md` and peel what each teaches about T1–T4 false bedrocks.
3. **Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/SUMMARY_SOP27_AUDIT_LPI161.md`** (**STRICTLY <= 30 lines**): exact P4 Lean audit counts (`sorry`/`axiom`/`SelbergClass` S1–S5 verdict), exact $P_t(X)$ unit-circle root range, top 4 concrete P1 (`NousResearch`) open-PR / dir overlaps, and the 1-line Selberg-vs-`HasFullNorm` rigidity peel verdict.
4. Write a 5-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/selberg_audit/receipt.txt`.
