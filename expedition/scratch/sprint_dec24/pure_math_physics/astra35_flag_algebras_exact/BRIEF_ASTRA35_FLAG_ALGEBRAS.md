# BRIEF: `ASTRA-35` — Exact-Rational Flag-Algebra SOS Certificates for Extremal Graph, Tournament & 3-Graph Bounds

## Mission & Scientific Standard
You are executing a pure-mathematics **SOP-28 Tangential Aperture** strike in **Extremal Combinatorics via Exact-Rational Razborov Flag Algebras** (`Foundation-0/math0` target).

Your goal is to construct, rigorously prove, and independently zero-float verify **exact-rational Sum-of-Squares (SOS) flag-algebra dual certificates** that achieve **genuine `N2` strict improvements over every located published/preprint rigorous bound as of 30 December 2026** (or `N1` first exact-rational zero-float proofs where only floating-point/unverified numerics exist), alongside **exact tight controls (`N0`)**.

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra35_flag_algebras_exact/`.
CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`). Available Python solvers/libraries may be used for SDP search (e.g. `scipy`, `cvxpy`, `scs`, `clarabel`, `numpy` inside `$HOME/.venvs/aletheia-gpu/bin/python3` or system python for *finding* rationalized certificates), **BUT the final verifier `verify_flag_algebras.py` MUST be 100% pure Python stdlib (`int`, `fractions.Fraction`, `json`, `itertools`, `math`, `hashlib`) with ZERO floats, ZERO external dependencies, ZERO bare `assert`s, and ZERO precomputed multiplication tables trusted from disk!**

## Stage 0: Rigorous Prior-Art Reconnaissance (Before Heavy Compute)
Survey current best-known rigorous bounds (up to Dec 2026: arXiv, Zenodo, Lidický–Pfender, Pikhurko, Bodnár–Pikhurko, Even-Zohar–Linial 2015, Burke–Lidický–Pfender–Phillips 2021, Razborov 2010, Baber–Talbot, Falgas-Ravry–Vaughan, Huang 2014, Balogh–Hu–Lidický–Pfender, Coregliano–Razborov, Open-Math-Agents / `formal-conjectures` / `solved-conjectures`) across high-leverage flag-algebra families with tractable exact-rational $N$-vertex spaces:
1. **5-Vertex Tournament Inducibility $I(T)$** (ONLY `56` unlabeled tournaments at $N=6$ and `456` at $N=7$! Huge symmetry compression -> very fast exact-rational $N=7$ SOS certificates! Check which of the 12 5-vertex tournaments still have open upper-vs-lower gaps after Burke–Lidický–Pfender–Phillips 2021 and any 2022–2026 work).
2. **5-Vertex Undirected Graph Inducibility $I(H)$** (open gaps among 5-vertex graphs such as `fork`/`Y`, `co-fork`, `4-pan`, `co-(4-pan)`, `bull`, `house`, `dart`, `K_4^- + K_1`, `K_{2,3}`, `P_5`, etc. — verify exact latest 2024–2026 status before targeting!).
3. **3-Uniform Hypergraph Turán Densities $\pi(F)$ & Forbidden-Subgraph Spaces** ($K_4^{(3)-}$-free, $K_4^{(3)}$-free, tight cycle $C_5^{(3)}$-free, $F_{3,2}$-free, $J_4$-free — check exact best-known rigorous upper bounds through Dec 2026).
4. **2-Color Ramsey Multiplicity / Directed Turán / Oriented Graph Extremal Constants** (e.g., $m(K_4)$, $m(K_4^-)$, oriented $C_4^{\to}$ / $P_4^{\to}$ inducibility, Caccetta–Häggkvist density bounds).

Record EVERY located reference, exact bound, method (exact rational vs floating-point SDP vs analytical), date, and URL/DOI in `PRIOR_ART_FLAG_ALGEBRAS.md`. **NEVER claim `N2` unless you have full-text-verified every stronger candidate source and beaten the sharpest known rigorous bound strictly!**

## Stage 1: Exact-Rational SOS Certificate Generation
Select the **highest-payoff portfolio** (target **4–8 open problems where genuine `N2` improvements — or `N1` exact-rational certifications of open floating-point bounds — land cleanly**, PLUS **2 exact known-tight `N0` controls** such as $I(C_3^{\to}) = 1/4$ or Mantel $\pi(K_3) = 1/2$ or $I(C_5) = 24/625$ or a tight 4-vertex tournament inducibility control!):
- Solve the symmetry-reduced flag-algebra SDP numerically to high accuracy, then **project & rationalize cleanly** (preserving exact positive semidefiniteness via exact rational `LDL^T` / `D_i > 0` or exact rational Gram matrix $Q_\sigma = L_\sigma D_\sigma L_\sigma^\top$ / Cholesky-like rational factorizations with exact integer numerators and common denominator!) so that EVERY model inequality holds **strictly in exact `int`/`Fraction` arithmetic**:
  $$U - d_H(M) - \sum_{\sigma} \langle Q_\sigma, \llbracket \mathbf{v}_\sigma \mathbf{v}_\sigma^\top \rrbracket_M \rangle \ge 0 \quad \text{for every unlabeled } N\text{-vertex model } M$$
  (plus exact slack verification and, where applicable, exact lower-bound constructions / blowup-iterated densities $L \le I(H) \le U$ in exact `Fraction` arithmetic!).
- For any target where the rationalized certificate fails to beat the sharpest known rigorous bound, **tag it honestly as `N0`** (do NOT inflate claims or drop inconvenient comparators!).

## Stage 2: Day-0 Hardened Zero-Float Pure-Stdlib Verification & Mutation Audit
Build `verify_flag_algebras.py` to our strictest **Day-0 hardened** standard (incorporating every audit lesson from our prior cross-audits):
1. **Zero trusted precomputed tables:** From the raw problem specification (`family` in `{"graph", "tournament", "3graph"}`, vertex count `N`, forbidden list `F`, target pattern `H`), `verify_flag_algebras.py` MUST independently enumerate ALL canonical non-isomorphic unlabeled $N$-vertex admissible models $M$, verify canonical isomorphism completeness (double-check orbit-stabilizer sum $\sum_M \frac{N!}{|\mathrm{Aut}(M)|} = \text{total labeled admissible models}$!), enumerate all typed flags for each listed type $\sigma$, and compute EVERY averaging product matrix $\llbracket F_a \cdot F_b \rrbracket_M$ in exact `int`/`Fraction` arithmetic directly from raw adjacency/edge incidence!
2. **Strict PSD & Inequality Verification:** Verify every matrix $Q_\sigma$ is symmetric with exact integer/rational entries and PSD via exact rational `LDL^T` (pivoting cleanly on zero/positive diagonal blocks, rejecting any negative pivot or uneliminated off-diagonal row!) — ZERO floating-point operations, ZERO true division `/`, ZERO bare `assert`s.
3. **Day-0 Hardening Guards:**
   - Reject duplicate JSON keys (`object_pairs_hook`), unknown schema keys, `bool` values passed as `int` (`isinstance(x, int) and not isinstance(x, bool)`), non-positive denominators, invalid vertex indices, asymmetric matrices, missing $N$-vertex models, and mismatched target definitions.
   - Include a self-audit AST check (0 floats, 0 true division, 0 bare `assert`s, stdlib-only imports) and a self-test of the orbit-stabilizer enumeration counts (e.g. graphs $N=3..6$: `4, 11, 34, 156`; tournaments $N=3..7$: `2, 4, 12, 56, 456`).
4. **Exhaustive Mutation Suite (`mutate_flag_algebras.py`):**
   - Mutate every certificate across structural, PSD, symmetry, bound-tightening (`U - eps`), duplicate-key, bool-index, missing-model, and asymmetric-matrix corruptions — achieve **`100%` kill rate (`0` survivors)**.
5. **`3x R4` Parity & `SHA256SUMS`:**
   - Run `verify_flag_algebras.py` and `mutate_flag_algebras.py` under all three strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming byte-identical stdout and empty stderr, and seal `SHA256SUMS`.

## Required Deliverables
1. `ASTRA35_FLAG_ALGEBRAS_REPORT.md` — Publication-grade report containing:
   - Executive summary & `N2` / `N1` / `N0` tally table
   - Full theorem table (exact rational `Fraction` upper bound $U$, decimal rounded UP to 9 places, best known lower bound $L$ with exact construction, sharpest located prior upper bound + citation, improvement margin, honest `N2`/`N1`/`N0` tag)
   - Exact mathematical definitions, orbit-stabilizer enumeration completeness receipts, type/flag block dimensions, and `3x R4` + mutation audit summary
   - Honest limitations & what remains open.
2. `PRIOR_ART_FLAG_ALGEBRAS.md` — Complete verified literature & prior-art ledger with exact numbers, dates, and URLs/DOIs.
3. `certificates/*.json`, `verify_flag_algebras.py`, `mutate_flag_algebras.py`, `generate_flag_algebras.py`, `verification.txt`, `mutation_audit.txt`, and `SHA256SUMS`.
