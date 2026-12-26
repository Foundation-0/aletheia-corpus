# Frontier Math Strike: Valuation-Lattice Positive-Part Differences (Erdos #539)

## Environment Rules (Strict)
- Stay strictly inside your current working directory. Do NOT inspect parent directories, do NOT run `ls ..`, and do NOT use WebSearch or WebFetch.
- Every numerical claim must use exact integer (`int`) or exact rational (`fractions.Fraction`) arithmetic, or compiled C++ (`g++ -O3 -std=c++20 -Wall -Wextra -Werror`) with exact integer arithmetic. Zero floating-point tolerances in proofs or certifications.
- Do not use em dashes or en dashes anywhere in reports or code comments.
- Any Lean 4 file you create must compile standalone with `lean` using ZERO imports (`0` Mathlib, `0` Std), ZERO `sorry`, ZERO `axiom`, and ZERO `native_decide` or `ofReduceBool`. Verify with `#print axioms` showing only standard Lean axioms (or none).

## The Open Problem
For any finite nonempty set $A \subset \mathbb{Z}_{>0}$ of size $n$, define its reduced-quotient set
$$Q(A) := \left\{ \frac{a}{\gcd(a, b)} : a, b \in A \right\}$$
and the extremal function
$$h(n) := \min_{\substack{A \subset \mathbb{Z}_{>0} \\ |A| = n}} |Q(A)|.$$

By unique prime factorization $a \mapsto v(a) \in \mathbb{Z}_{\ge 0}^d$, the map $a/\gcd(a,b) \mapsto (v(a) - v(b))_+$ (coordinatewise $\max(0, x_i - y_i)$) is an exact bijection onto the positive-part difference set
$$(S - S)_+ := \{ (x - y)_+ : x, y \in S \}, \qquad S \subset \mathbb{Z}^d.$$
Define the fixed-dimension extremal function
$$h_d(n) := \min_{\substack{S \subset \mathbb{Z}^d \\ |S| = n}} |(S - S)_+|, \qquad h(n) = \inf_{d \ge 1} h_d(n).$$

Note the elementary lower bound: since $a/b = (a/\gcd(a,b)) / (b/\gcd(a,b))$ determines every ratio $a/b$ from an ordered pair in $Q(A) \times Q(A)$, we have $n \le |A/A| \le |Q(A)|^2$, hence $h(n) \ge \lceil \sqrt{n} \rceil$.

## Mission
Push as far as possible toward a genuine new mathematical breakthrough on $h(n)$ and $h_d(n)$. Specifically:

1. **Exact First-Principles Reconstruction and Small-$n$ Extremal Map:**
   - First test and verify from scratch how $|(S - S)_+| < |S|$ occurs (including finding the exact smallest $n$ with $h(n) < n$, and exact values of $h(n)$ and $h_d(n)$ for small $n$ and $d = 1, 2, 3, 4$).
   - Do NOT assume any claimed asymptotic exponent without explicitly constructing the finite witness family and proving its exact bound! Re-derive the best upper-bound construction from scratch and check whether $h(n) \ll n^{2/3}$ holds and via what exact lattice/hypergraph mechanism.

2. **Hunt for Genuine New Theorems (Aim High):**
   - **Fixed-dimension theorem ($h_d(n)$):** Determine the EXACT asymptotic exponent $\alpha_d$ such that $h_d(n) = \Theta_d(n^{\alpha_d})$ (or exact sharp inequalities) for every fixed $d \ge 1$! For example: prove $h_1(n) = n$, prove the exact behavior of $h_2(n)$ (is $h_2(n) = n$ or $o(n)$? Prove it!), determine $h_3(n)$ (can $d=3$ already beat linear? Can $d=3$ achieve $n^{2/3}$?), and determine whether $\alpha_d$ decreases strictly with $d$, or stabilizes at $2/3$, or drops below $2/3$!
   - **Beating $n^{2/3}$ upper bound OR beating $n^{1/2}$ lower bound:**
     - Test systematically whether multi-dimensional constructions (e.g., projective/incidence sets, tensor products, antichains on discrete simplices, Ruzsa-type / Behrend-type / additive-combinatorial sets with small $(S-S)_+$, or sparse lattice slices) can beat the exponent $2/3$ (or improve the constant/log factor!).
     - Simultaneously test dual/entropy/projection/Loomis-Whitney/Shearer/Freiman-style lower bounds to see if $h(n) \ge c n^{1/2 + \varepsilon}$ or $h_d(n) \ge c_d n^{1 - 1/d}$ (or stronger!) can be proved unconditionally or for sharp structural classes!
   - **Exact Dichotomy / Structural Rigidity:** Identify the exact structural obstruction controlling $|(S-S)_+|$ (e.g., antichain decomposition, coordinate dominance order, positive-part Freiman homomorphisms, or exact minimum $n$ where $h(n) < n$).

3. **Exact Independent Verification & Zero-Import Lean 4 Formalization:**
   - Write `verify_erdos539.py` (strictly stdlib `int`/`Fraction`, zero floats, zero bare `assert`s, must produce byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`) verifying all finite witnesses, exact small-$n$ bounds, and algebraic identities.
   - Write `Erdos539Bounds.lean` (ZERO imports, ZERO `sorry`, ZERO custom axioms) formally proving your strongest algebraic/combinatorial theorems (e.g. exact lower bounds, fixed-dimension exact theorems, witness bounds, and the valuation-lattice positive-part identities) and confirm `lean Erdos539Bounds.lean` exits 0 with clean `#print axioms`.
   - Write `REPORT_ERDOS539.md` clearly stating: (a) what is completely proved (with full rigorous proofs), (b) what exact small-$n$ values and witnesses are certified, (c) honest scope & exact obstructions where full closure remains open.

## Deliverables (must exist in current working directory)
- `REPORT_ERDOS539.md`
- `Erdos539Bounds.lean`
- `verify_erdos539.py`
