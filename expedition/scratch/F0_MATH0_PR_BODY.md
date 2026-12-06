Three standalone, zero-import Lean `4.36.0` packages (`776` public theorems total; zero Mathlib, zero `sorry`, zero `native_decide`, zero `Classical.choice`) together with exact-$\mathbb{Z}/\mathbb{Q}$ Python verifiers and dedicated CI workflows under `packages/` and `.github/workflows/`.

### Packages Included (`776` Pure-`Init` Theorems)

1. **`packages/sum-or-gap-ulas18-lean/` (`331` theorems: `27 []`, `118 [propext]`, `186 [propext, Quot.sound]`)**
   - **`SumOrGap.lean` (`204` theorems):** Disproves Find et al. (`arXiv:1304.0513`) Question 1 for all primes $q \ge 154$ over strict cancellation-free `SumCircuit` DAGs. Certifies $\mathrm{rank}_{\mathrm{SUM}}(B) = 5$ for Watson's $5 \times 5$ matrix via fraction-free integer Gaussian elimination (`watsonB_no_4_partition`), constructs an explicit $24$-rectangle disjoint partition of $B \otimes B$ with $|P| + |Q| = 89 + 65 = 154 < 157$ (`watsonBB_partition24`, `watsonBB_PQ_sum`)—cutting per-block wire overhead by $3N$ relative to $157$ and enlarging the smallest prime $q = 157$ ($N = 24{,}807$) gaps fourfold to $99{,}228 = 4N$ (unequal) and $2{,}461{,}548{,}996 = 4N^2$ (equal-size)—and proves `pg2Mat` $K_{2,2}$-freeness via Lagrange's triple product mod $p$.
   - **`UlasStern18.lean` (`127` theorems):** Proves $B_{p_{18,n}}(-2/3) < B_{p_{18,n}}(-4/5)$ for all $n \ge 4$ (`ulas_k18_nonmonotone_all_ge_4`, refuting eventual monotonicity in Ulas `arXiv:1909.10844` Conjecture 4.2 at $k=18$) alongside the sharp threshold reversal at $n = 3$ (`ulas_k18_n3_sharp_threshold`).
   - **Verifiers:** `verify_sum_or_gap.py` (`8/8` negative controls), `verify_ulas_stern18.py` (`6/6` negative controls), and `verify_lean_axioms_coverage.py` (`4/4` negative controls + `331/331` exact parity with `axioms_manifest.txt`).

2. **`packages/open-math-lifts-lean/` (`277/277` literal `[]` theorems)**
   - **`OpenMathLifts.lean` (`277` theorems):** Formalizes `NCRing` noncommutative commutator incompatibilities and one-sided shift separation (`A`, `arXiv:1606.05050` §7); $n = 2m(2m+1)$ fooling-set matrices and explicit rank-$4m$ factorizations (`B`, `arXiv:1208.2920` §5 Q2); OEIS `A061313`, Stern–Brocot $SL_2(\mathbb{Z})$ matrices, Hirzebruch negative continued fractions, Zabolotskii's theorem for $n \ge 2$, and the $n = 1$ boundary (`C`); and tournament cube-volume lower bounds with constructive circulant attainment (`D`, ECCC TR05-023).
   - **Verifier:** `verify_open_math_lifts.py` (`277/277` coverage, `40/40` `locked_signatures.json` checks, exact-$\mathbb{Z}/\mathbb{Q}$ cross-checks across Families A–D, `4/4` negative controls).

3. **`packages/f4-octonion-cert-lean/` (`168/168` literal `[]` theorems)**
   - **`F4OctonionCert.lean` (`168` theorems):** Proves quaternion associativity, octonion alternativity and composition norm, `Jacobi(e2,e1,e4) = -12 e7`, commuting left-multiplication rigidity ($\mathrm{End}_{\mathbb{O}_L}(\mathbb{O}) = \mathbb{R} I_8$), universal diagonal $\times$ arbitrary $J_3(\mathbb{O})$ Jordanator vanishing versus the $J_4(\mathbb{O})$ failure witness at $(2,4) = -\frac{1}{2}e_6$, $(4,2) = +\frac{1}{2}e_6$, and invariant separation for $W(F_4)$ (`J6`), $W(B_4)$, and traceless $J_3(\mathbb{O})_0$ ($S_3$ and $S_3 \times \mathbb{Z}_2$).
   - **Verifiers:** `f4_octonion_verify.py` and `test_f4_octonion_verify.py` (exact Molien series, $30$ dense rational $J_3(\mathbb{O})$ pairs, unit-sphere $J_6$ Hessian spectra, exact rational orbit-kernel transitions, `6/6` negative controls, `9/9` unit tests; zero floats).

### Honest Scope Boundaries

- `SumOrGap.lean` establishes constant-factor `SUM`-vs-`OR` separations (`1973/1975` at $q = 157$, approaching $24/25$) over strict cancellation-free `SumCircuit` DAGs for primes $q \ge 154$; the main $\mathrm{gap}_{\mathrm{SUM/OR}}(n) = n^{1-o(1)}$ conjecture remains open.
- `UlasStern18.lean` refutes eventual monotonicity at $k = 18$ for $n \ge 4$; part 1 of Ulas Conjecture 4.2 (real-root counts) is outside scope.
- `OpenMathLifts.C.canonicalStrong` enforces `xs ≠ []` for $n \ge 2$ while `GoodTail [] = True` (`boundary` separates $n = 1$).
- `j3_diag_offdiag_jordan_zero` covers diagonal $\times$ arbitrary Hermitian pairs in Lean, supplemented by $30$ dense rational pairs in Python, rather than formalizing the full Albert classification theorem.

### Verification

- Isolated `lake build` (`RC=0`, `0` warnings), `VerifyAxioms.lean` (`776/776` within `{propext, Quot.sound}`; `445/776` literal `[]`), and `leanchecker --fresh` (`RC=0` on all `7/7` modules).
- All Python verifiers and unit tests pass bit-identically across `python3 -I -B`, `-I -O -B`, and `-I -B -W error` (`0` bare `assert`s, `0` floats, `0` `.lake/` or `__pycache__` artifacts).
- `scripts/check_freeze.py --base origin/main`: `OK: 110 frozen statements unchanged; 110 results use them`.
