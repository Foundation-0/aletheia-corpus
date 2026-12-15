You are an exact-arithmetic pure mathematician running a fast Stage-1 exact-$\mathbb{Z}/\mathbb{Q}$ certification for **`EXP-P7-TROTTER-WRP-PARITY`** (contractive normed-ring centered Trotter defect cancellation, char-0 vs $\mathbb{F}_2$ Boolean-Jacobian Frobenius walk separation, and classical Al-Battānī chord recurrence `W03`).

### Strict Rules
- **ZERO third-party code copied!** Everything is clean-room exact mathematics over `int` and `fractions.Fraction`.
- Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p7_trotter_frobenius_battani/` containing:
  1. `verify_p7_trotter_frobenius_battani.py` (Pure stdlib `fractions.Fraction`, `int`, `math.gcd` — **ZERO floats in certification path**, **ZERO bare `assert`s**, **ZERO unseeded RNG**, **ZERO hardcoded `/home/` paths** — use `Path(__file__).resolve().parent`!).
  2. `P7_TROTTER_FROBENIUS_BATTANI_CERT.json` (bit-identical under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, with `"all_checks_passed": true`).
  3. `FINDINGS.md` (`<=20` lines: exact identities, verified witnesses, SHA-256, and Pure-`Init` Lean `v4.36.0` blueprint).

### Three Clean-Room Exact-$\mathbb{Z}/\mathbb{Q}$ Pillars (Keep Script Crisp `<=280L`!)

1. **Pillar 1 — Contractive Normed-Ring Centered Trotter–Suzuki Defect Cancellation (`r*eta + C(r,2)*delta^2` & Asymmetric Obstruction):**
   - Consider $r$ steps of a product of operators $U_1, \dots, U_r$ vs target $V_1, \dots, V_r$ in a contractive normed ring ($\|U_k\|, \|V_k\| \le 1$) with single-step defect $E_k = U_k - V_k$ satisfying $\|E_k\| \le \delta$ and **pair-cancellation / centered average** $\|E_{2j-1} + E_{2j}\| \le \eta$ (or general cumulative prefix cancellation $\|\sum_{j=1}^m E_j\| \le \eta$):
     - Prove exact telescoping algebraic expansion:
       $$\prod_{k=1}^r U_k - \prod_{k=1}^r V_k = \sum_{k=1}^r \left(\prod_{j<k} V_j\right) E_k \left(\prod_{j>k} V_j\right) + \sum_{1 \le a < b \le r} \left(\prod_{j<a} V_j\right) E_a \left(\prod_{a<j<b} V_j\right) E_b \left(\prod_{j>b} U_j\right)$$
       (check exact telescoping identity on non-commuting exact integer/rational $2\times 2$ and $3\times 3$ matrices for $r = 2, 3, 4, 5, 6$!).
     - Certify the exact **centered symmetric cancellation bound**: when $V_j = I$ (interaction picture!) and $\|E_k\| \le \delta$, the first-order term is $\sum_{k=1}^r E_k$ (bounded by `prefix_bound` $\le \eta_{\text{tot}}$) while the quadratic remainder has exact cardinality $\binom{r}{2}$ giving the sharp bound $\eta_{\text{tot}} + \binom{r}{2} \delta^2$ (vs naive triangle inequality $r \delta$)!
     - Construct an explicit exact rational $2\times 2$ non-commuting matrix witness showing:
       - **Centered symmetric splitting** $S_2(h) = e^{\frac{h}{2}A} e^{h B} e^{\frac{h}{2}A}$ (polynomial Taylor truncation through $h^3$) cancels the $O(h^2)$ commutator term $\frac{h^2}{2}[A, B]$ identically over $\mathbb{Q}$, leaving pure $O(h^3)$ defect $\frac{h^3}{24}([A,[A,B]] - 2[B,[A,B]])$ (check exact coefficient over $\mathbb{Q}$!),
       - **Asymmetric first-order splitting** $S_1(h) = e^{h A} e^{h B}$ leaves nonzero $O(h^2)$ commutator defect $\frac{h^2}{2}[A, B] \ne 0$!

2. **Pillar 2 — Exact Characteristic-0 vs $\mathbb{F}_2$ Boolean-Jacobian Frobenius Walk Separation ($3^{16} = 43{,}046{,}721$ vs $3$):**
   - For the 1D Rule-150 / tridiagonal linear cellular automaton Jacobian $J_n$ on a ring of $n$ sites (each site $i$ depends on $i-1, i, i+1 \pmod n$: $J_{ij} = 1$ for $j \in \{i-1, i, i+1\} \pmod n$):
     - Over **characteristic 0** ($\mathbb{Z}$), every row sum of $J_n$ is $3$, so $\mathbf{1}^\top J_n^k \mathbf{1} = n \cdot 3^k$, and the single-row walk count $e_0^\top J_n^k \mathbf{1} = 3^k$: at $k = 16$, exact integer walk count $= 3^{16} = 43{,}046{,}721$ (and for $n \ge 33$, $J_n^{16}$ has exact trinomial coefficients $(1 + x + x^{-1})^{16}$ with sum $43{,}046{,}721$!).
     - Over **$\mathbb{F}_2$** (characteristic 2, Boolean XOR Rule 150!), **Frobenius Freshman's Dream** gives $(1 + x + x^{-1})^{2^m} \equiv 1 + x^{2^m} + x^{-2^m} \pmod 2$ identically!
     - Therefore at $k = 16 = 2^4$, over $\mathbb{F}_2$ the matrix $J_n^{16} \pmod 2$ has ONLY **3 nonzero entries per row** ($0, +16, -16 \pmod n$, for $n \ge 33$, row Hamming weight $= 3$ vs char-0 walk sum $3^{16} = 43{,}046{,}721$, ratio $3^{15} = 14{,}348{,}907\times$!!).
     - Verify exact identity for $m = 0, 1, 2, 3, 4$ ($k = 1, 2, 4, 8, 16$) on $n = 33$ and $n = 35$, AND verify exact trinomial parity $\binom{16}{a, b, c} \bmod 2$ equals $1$ iff $(a,b,c) \in \{(16,0,0), (0,16,0), (0,0,16)\}$ (pure exact integer proof of Frobenius collapse!).

3. **Pillar 3 — Historical-Corpus Exact Operator (`W03`: Al-Battānī Chord / Chebyshev Half-Angle & Step Recurrence):**
   - In classical trigonometry (Al-Battānī's *Kitāb al-Zīj*, chord $\operatorname{crd}(\theta) = 2\sin(\theta/2)$ on radius $R$, and exact cosine $c_m = \cos(m\theta)$), verify the exact rational algebraic recurrences over $\mathbb{Q}[c]$ with ZERO floats:
     - **Chord-squared identity:** $\operatorname{crd}^2(\theta) = 2 R^2 (1 - \cos\theta)$ and supplementary chord identity $\operatorname{crd}^2(\theta) + \operatorname{crd}^2(\pi - \theta) = 4 R^2$ (exact Pythagorean chord circle invariant!).
     - **Exact chord-step Chebyshev recurrence:** With $u_m = \operatorname{crd}(m\theta) / (2R) = \sin(m\theta/2)$ and $c = \cos(\theta/2)$ (so $x = 2\cos(\theta/2)$), verify $u_{m+1} = x u_m - u_{m-1}$ AND the cosine Chebyshev recurrence $T_{m+1}(c) = 2 c T_m(c) - T_{m-1}(c)$ with exact Pell invariant $T_m(c)^2 + (1 - c^2) U_{m-1}(c)^2 = 1$ identically over $\mathbb{Q}$ for $m = 1 \dots 12$ and exact rational Pythagorean triples $c = \frac{1-t^2}{1+t^2}, s = \frac{2t}{1+t^2}$ ($t \in \{1/2, 1/3, 2/3, 1/5, 3/4\}$)!
     - **Exact Half-Angle / Bisection Identity:** $\operatorname{crd}^2(\theta/2) = R (2R - \sqrt{4R^2 - \operatorname{crd}^2(\theta)})$ rationalized as $(2 R^2 - \operatorname{crd}^2(\theta/2))^2 = R^2 (4R^2 - \operatorname{crd}^2(\theta)) \iff \operatorname{crd}^2(\theta) = \operatorname{crd}^2(\theta/2)(4 - \operatorname{crd}^2(\theta/2)/R^2)$ — pure exact polynomial identity over $\mathbb{Q}$!

### Verification Gate
Run `verify_p7_trotter_frobenius_battani.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, verify identical SHA-256 of `P7_TROTTER_FROBENIUS_BATTANI_CERT.json` and `"all_checks_passed": true`, verify `"$HOME/.local/bin/aletheia" audit-check --safety-scan [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p7_trotter_frobenius_battani/` returns `PASS` with `0` leaks, `0` bare asserts, `0` unseeded RNG warnings, and write a compact receipt (`<=10` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p7_trotter_frobenius_battani_receipt.txt`.
