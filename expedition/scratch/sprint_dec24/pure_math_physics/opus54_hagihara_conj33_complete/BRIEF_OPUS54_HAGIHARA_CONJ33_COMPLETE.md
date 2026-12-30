ALETHEIA-SCOPE: pure-lean

# Pure-Mathematics Frontier Strike: Completing Hagihara Conjecture 3.3 (`arXiv:2611.10920v2`) — Remaining Cases `(II-3)` & `(II-1)`

## Context & Prior Breakthroughs (Read First!)
In our immediately preceding pure-mathematics work (DO NOT duplicate; build directly on it!):
1. We unconditionally proved Hagihara `arXiv:2611.10920v2` **Example 3.7** (`#3904`) for all real $t < \alpha$ (already independently audited and passed!).
2. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus52_conjectures_wave2/OPUS52_CONJECTURES_WAVE2_REPORT.md`, we proved **Conjecture 3.3 in Case (II-2)** ($P(x) = -1/3 + p_1/x + O(x^{-2}), p_1 > 0$) AND **partial Case (II-3)** ($p_0 = -1/3, p_1 = 0, P \ge -1/3$ eventually, failures at order $x^0, x^{-1}, x^{-2}$) via the elementary Kneser-Casoratian criterion (**Theorem 1**) in $g(n) = 3^n f(n)$:
   $$\Delta^3 g = A\, g + B\, \Delta g, \qquad B(x) = 9P(x) + 3.$$

Only **THREE** exact pieces of **Hagihara Conjecture 3.3** remain open! Your mission is to pull this thread to its **terminal end** in working directory:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus54_hagihara_conj33_complete/`

and settle AS MUCH AS MATHEMATICALLY POSSIBLE — ideally **ALL remaining cases of Conjecture 3.3** (either rigorous proofs OR exact-rational counterexamples if Conjecture 3.3 actually fails in any boundary subcase!!):

---

## The Three Remaining Open Targets of Hagihara Conjecture 3.3

First inspect `arXiv:2611.10920v2` (and `opus52_conjectures_wave2/OPUS52_CONJECTURES_WAVE2_REPORT.md`) to lock down the EXACT statements of Theorem 3.1, Theorem 3.4, and Conjecture 3.3 for all sub-cases:

### Target 1 · Case `(II-3)` Critical Order $x^{-3}$ ($P(x) = -1/3 + p_2/x^2 + O(x^{-3})$, $Q(x) = 1/27 - p_2/(3x^2) + q_3/x^3 + O(x^{-4})$)
**Structural Euler-Cauchy Clue:**
In the rescaled variable $g(n) = 3^n f(n)$, the recurrence is $\Delta^3 g(n) = A(n) g(n) + B(n) \Delta g(n)$ (check exact index shifts carefully!). When $P(x) = -1/3 + p_2/x^2 + O(x^{-3})$ and $Q(x) = 1/27 - p_2/(3x^2) + q_3/x^3 + O(x^{-4})$, ALL THREE TERMS scale identically as $n^{\gamma - 3}$ for a power-law ansatz $g(n) \sim n^\gamma$!
- Compute the EXACT indicial cubic polynomial $\Phi(\gamma; p_2, q_3) = \gamma(\gamma-1)(\gamma-2) - 9p_2 \gamma - c_3(p_2, q_3)$ (verifying the exact shift term in $c_3$ from $B(n-1) - B(n)$ or $\Delta g(n)$ vs $\Delta g(n+1)$!).
- Notice that $3\gamma^2 - 6\gamma + (2 - 9p_2) = 0$ has discriminant $12(1 + 9p_2)$, which vanishes **precisely at $p_2 = -1/9$** (the exact lower boundary of Hagihara's case `(II-3)`, where $\Phi(\gamma; -1/9, \cdot) = (\gamma - 1)^3 + \text{const}$!).
- **Crucial Question:** Compare the exact real-root / non-oscillation threshold of the indicial cubic $\Phi(\gamma; p_2, q_3) = 0$ against Hagihara's stated `(II-3)` threshold $R_P(x)$ at order $x^{-3}$!
  - If the cubic discriminant threshold **matches** Hagihara's `(II-3)` order-$x^{-3}$ condition -> prove necessity rigorously (via discrete Euler-Cauchy comparison, Riccati/Casoratian transformation, or Birkhoff-Trjitzinsky / Frobenius-Euler asymptotic perturbation with explicit elementary error bounds — ZERO hand-waving!).
  - If the cubic discriminant threshold **DISAGREES** with Hagihara's `(II-3)` condition -> check immediately whether you have discovered an **EXPLICIT EXACT-RATIONAL COUNTEREXAMPLE** to Conjecture 3.3 (or to a subtle boundary case of Conjecture 3.3)!!

### Target 2 · Case `(II-3)` with $P$ Dipping Below $-1/3$, i.e. $p_2 \in [-1/9, 0)$
- Here $B(n) = 9p_2/n^2 + O(n^{-3}) < 0$, which blocked `Theorem 1`'s hypothesis $B(n) \ge 0$ in `OPUS-52`.
- Investigate BOTH:
  - Failures at order $x^0, x^{-1}, x^{-2}$ when $p_2 \in [-1/9, 0)$ (where $A(n) \sim c/n^e$ dominates $B(n) = O(n^{-2})$, or $a(n) \sim c_2/n^2$ vs $b(n) \sim 9p_2/n^2 < 0$!), AND
  - Failures at order $x^{-3}$ when $p_2 \in [-1/9, 0)$ (including the triple-root boundary $p_2 = -1/9$ via the exact Euler-Cauchy substitution $g(n) = n \cdot h(n)$ or $\Delta(g(n)/n)$ — since at $p_2 = -1/9$ the triple indicial root is $\gamma = 1$, dividing out $n$ or transforming to logarithmic scale $u = \log n$ should diagonalize the operator cleanly!!).

### Target 3 · Case `(II-1)` Outside Hagihara's Theorem 3.4 (and Any Remaining Sub-Cases of Conjecture 3.3!)
- Inspect Hagihara's exact statements of Case `(I)`, `(II-1)`, `(II-2)`, `(II-3)`, Theorem 3.1, Theorem 3.4, and Conjecture 3.3 in `arXiv:2611.10920v2`!
- Determine the exact gap between Theorem 3.4 and Conjecture 3.3 in Case `(II-1)` (and any other open case in Conjecture 3.3).
- Attempt a complete, rigorous proof (via shifted characteristic-root rescaling $g(n) = \rho^{-n} f(n)$, discrete Casoratian / Kneser comparison, or complex-conjugate oscillation analysis) — OR construct a certified exact-rational counterexample if any sub-case of Conjecture 3.3 is actually false!

---

## Strict Mathematical, Verification & Packaging Discipline
1. **Zero Hand-Waving, Zero Unproved Asymptotic Assertions:** Every lemma, inequality, shift identity, discriminant formula, and case split must be proved cleanly from elementary first principles (or completely cited standard theorems with ALL hypotheses verified!). Explicitly check every $O(x^{-k})$ error term so no hidden sub-leading sign flip breaks the proof!
2. **Exact-Rational Machine-Checked Certificates (`0` Floats!):**
   - Write pure-stdlib zero-float Python scripts (`int` / `fractions.Fraction` only, `0` floats, `0` bare `assert`s):
     - `verify_conj33_complete.py`: verifies every symbolic polynomial/shift identity, indicial cubic discriminant identity, Casoratian identity, and explicit exact-rational worked witnesses (including any counterexamples or sharp boundary examples across `(II-3)` $x^{-3}$, $p_2 \in [-1/9, 0)$, $p_2 = -1/9$, and `(II-1)`), with pinned `MANIFEST` / `STATEMENTS` and strict JSON parsing (`re.fullmatch`, no lone UTF-16 surrogates, no booleans-as-ints, `with open(...)`).
     - `independent_recheck.py`: zero-shared-code independent verifier re-checking all algebraic identities and exact rational witnesses from scratch (`0` floats, `with open(...)`).
     - `mutate_conj33_complete.py`: comprehensive mutation harness (`>= 200` adversarial mutations across every identity, boundary condition, sign, witness, and parser rule — target `100%` kill rate, `0` survivors, `0` crashes!).
   - Run `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`, `0` stderr, byte-identical stdout per script) -> `R4.json`, plus `SHA256SUMS` (`sha256sum -c SHA256SUMS` exit `0`).
3. **Brutal Law-4 Honesty (`PRIOR_ART_CONJ33_COMPLETE.md`):**
   - Clearly separate what is proved unconditionally, what is disproved (if any counterexample is found!), and any residual edge cases NOT settled (if any remain). Tag novelty honestly (`N1_provisional` vs `N0`).
   - Do NOT post anything externally (no GitHub/HF calls).
4. **Final Report:** Write a thorough, crystal-clear mathematical report to:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus54_hagihara_conj33_complete/OPUS54_HAGIHARA_CONJ33_COMPLETE_REPORT.md`
