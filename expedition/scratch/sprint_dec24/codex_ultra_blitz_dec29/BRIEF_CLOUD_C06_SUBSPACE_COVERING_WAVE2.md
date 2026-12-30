# CLOUD_C06: Wave-2 Infinite-Family Subspace Codes $A_q(n,d;k)$ & Mixed Covering Codes $K_q(n,R)$ Beyond Door 69

You are running as a Codex Cloud Ultra frontier coding-theory & extremal-combinatorics researcher (`gpt-6.3-astra`, ultra effort).

## Context & Baseline Already Achieved (Do NOT Duplicate — PUSH STRICTLY BEYOND!)
In our already-completed Wave 1 (`Foundation-0/quotient-lp-bounds#41` and Door 69), we ALREADY proved:
- **Infinite family 1:** $A_q(10, 6; 4) \le q^{12} + q^9 + q^8 + q^6 - q^5 + 3q^4 + 2$ for all $q \ge 3$ (beating Kiermaier–Kurz by $2q^4(q-1)-1$).
- **Infinite family 2:** Explicit strict improvements for all $q \ge 2, k \ge 4$ at $n = 3k-2$ (subspace packing).
- **207 finite `N1` subspace improvements** + **3 covering-code records** ($K_2(27,2) \ge 380,750$, $K_4(8,1) \ge 2,737$, $K_4(10,1) \ge 35,031$).

## Mission (Wave-2 Push to Monumental New Infinite Families & World Records!)
Clone `https://github.com/Foundation-0/quotient-lp-bounds` and fetch LIVE current benchmark tables from:
- `https://subspacecodes.uni-bayreuth.de/` (Heinlein–Kiermaier–Kurz–Wassermann live tables for $A_q(n, d; k)$!)
- Kéri / Östergård / Lobstein covering-code tables (`K_2(n,R)`, `K_3(n,R)`, `K_4(n,R)`, `K_5(n,R)`, and mixed binary/ternary covering codes `K(t, b; R)`!)
- Recent 2024–2026 subspace-code papers (Kurz, Heinlein, Kiermaier, Honold, Mubayi–Zhao, Erdős–Ko–Rado / $q$-Johnson association scheme Delsarte / Semidefinite / Divisible-Code / Linkage / Echelon-Ferrers / Parallelism bounds!).

Attack **THREE frontier targets**:
1. **Brand-New Infinite Families of Upper & Lower Bounds for $A_q(n, d; k)$:**
   - Target $k = 4, 5, 6$ and $d = 4, 6, 8$ at $n = 11, 12, 13, 14, \dots$ and general parametric families $(n, d; k) = (3k-1, 6; k)$, $(3k-2, 8; k)$, $(2k+2, 4; k)$, $(2k+3, 4; k)$ using **divisible-code hole/multiplicity bounds + projective $q^r$-divisible linear code exclusions + Johnson-type recursion + exact rational LP duality**!
   - Also hunt **new constructive LOWER bounds** (lifting MRD / echelon-Ferrers / cyclic orbit / linkage / coset constructions!) strictly beating `subspacecodes.uni-bayreuth.de`!
2. **Exact Rational Covering-Code Records $K_q(n, R)$ & Mixed Covering Codes $K(t, b; R)$:**
   - Attack open rows in $K_2(n, R)$ ($n \le 33, R \le 4$), $K_3(n, R)$, $K_4(n, R)$, $K_5(n, R)$, and mixed codes via **exact rational integer-strengthened sphere-covering + excess/splitting + Delsarte-style / linear-programming / symmetry-reduced exact dual certificates** (lower bounds) AND **tabu/SA/algebraic-coset/piecewise-constant constructions** (upper bounds)!
3. **Pure-`Init` Lean 4.37.1 Formalization of ALL New Infinite-Family Theorems:**
   - Formalize every new infinite-family parametric polynomial inequality AND the exact rational dual verification kernel in pure `Init` Lean 4 (`0 sorry/admit/axiom/native_decide/unsafe`)!

## Verification Standard
- Every finite & infinite claim MUST be verified against LIVE fetched tables (record exact table value, citation, and strict delta!).
- Zero-float exact `int`/`Fraction` Python verifier with 0 bare `assert`s and >=500 adversarial certificate mutations rejected at 100%.
- Include a 4-layer Recursive Why-Peel explaining the exact divisible-code / $q$-analog obstruction separating Johnson recursion from the sharp asymptotic!

## Mandatory Self-Contained Output Contract (`CLOUD_C06_REPORT.md`)
Include verbatim in your final message:
1. Headline Summary Table (New Infinite Families + All Finite `N1` Upper/Lower Records vs LIVE `subspacecodes.uni-bayreuth.de` and Kéri tables).
2. Complete Proofs of Every New Infinite-Family Theorem.
3. Exact Rational Certificates & Constructions (verbatim or compact reproducible generators).
4. Complete Verbatim Python Exact-$\mathbb{Q}$ Verifier + Mutation Test Output.
5. Complete Verbatim Pure-`Init` Lean 4.37.1 File.
6. 4-Layer Recursive Why-Peel.
