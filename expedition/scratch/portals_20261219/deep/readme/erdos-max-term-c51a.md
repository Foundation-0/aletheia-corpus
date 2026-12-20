# Certified Lower Bound for the Erdos Maximum-Term Constant $C_{51a}$ (Erdos Problem #513)

## Result

We certify the exact rational lower bound

$$
C_{51a} \ge \frac{585078819674513593182403872439}{10^{30}} = 0.585078819674513593182403872439.
$$

This strictly improves both the recorded lower bound of [Ali2026-51a] ($0.58507881967451359318$, gain $+2.403872439 \times 10^{-21}$) and a certified exact-rational upper bound for the actual witness function $f_{q_{\mathrm{Ali}}}$ of [Ali2026-51a]:

$$
\beta(f_{q_{\mathrm{Ali}}}) < \frac{58507881967451359318240374}{10^{26}} < \frac{585078819674513593182403872439}{10^{30}} \le \beta(f_{q^*}),
$$

giving a genuine parameter improvement of $> 1.32439 \times 10^{-25}$ over $\beta(f_{q_{\mathrm{Ali}}})$ (and $\approx 1.43 \times 10^{-25}$ over the true value $\beta(f_{q_{\mathrm{Ali}}}) \approx 0.5850788196745135931824037294$).

## Mathematical Derivation

1. **He-Tang Scaling Identity ([HT2026], Theorem 2.8).**
   For any complex parameter $q = \varepsilon / K$ with $0 < |q| < 1$ (where $K = 1/|q| > 1$ and $|\varepsilon| = 1$), the transcendental entire function
   $$
   f_q(z) = \sum_{n=0}^{\infty} q^{n(n-1)/2} z^n
   $$
   satisfies
   $$
   \beta(f_q) = \liminf_{r \to \infty} \frac{\mu(r, f_q)}{M(r, f_q)} = \frac{1}{\max_{\theta \in \mathbb{R}} |P_q(\theta)|},
   $$
   where $T_n = n(n+1)/2$ and
   $$
   P_q(\theta) = 2 \sum_{n=0}^{\infty} q^{T_n} \cos((2n+1)\theta).
   $$

2. **Witness Parameter.**
   We take the 35-digit rational complex parameter in $\mathbb{Q}(i)$ near the exact two-peak KKT minimax optimum ($Q(1) = Q(x^*)$, $\nabla Q(1) \parallel -\nabla Q(x^*)$):
   $$
   q^* = \frac{-19120570938959226817781550399275126 - 20489743098086011847799113990568698\,i}{10^{35}}.
   $$
   Direct rational arithmetic verifies $0 < |q^*|^2 \le r^2 < 1$ for $r = 281/1000$.

3. **Truncation and Chebyshev Reduction.**
   Truncating $P_{q^*}(\theta)$ at $N = 12$ yields $P_{12}(\theta) = 2 \sum_{n=0}^{12} (q^*)^{T_n} \cos((2n+1)\theta)$.
   Using $\cos((2n+1)\theta) = \cos(\theta) R_n(\cos^2 \theta)$, where $R_0(x) = 1$, $R_1(x) = 4x - 3$, and $R_{n+1}(x) = (4x - 2) R_n(x) - R_{n-1}(x)$, we obtain
   $$
   |P_{12}(\theta)|^2 = Q_{12}(\cos^2 \theta), \qquad Q_{12}(x) = 4x \left| \sum_{n=0}^{12} (q^*)^{T_n} R_n(x) \right|^2 \in \mathbb{Q}[x],
   $$
   a degree-25 polynomial with exact rational coefficients on $x \in [0, 1]$.

4. **Exact Integer Bernstein Certification.**
   Set
   $$
   M_0 = \frac{1709171425067672191211069419290}{10^{30}}.
   $$
   Converting $Q_{12}(x) - M_0^2$ to the degree-25 Bernstein basis on $[0, 1]$, clearing denominators to exact Python integers, and applying exact integer de Casteljau dyadic subdivision certifies $Q_{12}(x) \le M_0^2$ for all $x \in [0, 1]$ using 48 leaves (maximum depth 47) that partition $[0, 1]$ with no gaps or overlaps.

5. **Exact Rational Tail Bound.**
   For $n \ge 13$, $T_n \ge T_{13} + 14(n - 13) = 91 + 14(n - 13)$, so for all $\theta \in \mathbb{R}$,
   $$
   |P_{q^*}(\theta) - P_{12}(\theta)| \le 2 \sum_{n=13}^{\infty} r^{T_n} \le \frac{2 r^{91}}{1 - r^{14}} = \tau_{12}(r) < 10^{-50}.
   $$
   Hence $\max_\theta |P_{q^*}(\theta)| \le M_0 + \tau_{12}(r)$, and exact rational multiplication confirms
   $$
   B_{\mathrm{new}} \cdot (M_0 + \tau_{12}(r)) \le 1, \qquad B_{\mathrm{new}} = \frac{585078819674513593182403872439}{10^{30}}.
   $$

6. **Certified Upper Bound for [Ali2026-51a].**
   For $q_{\mathrm{Ali}} = (-191205709389592268177816 - 204897430980860118477991i)/10^{24}$ and $x_0 = 6380400142128356294/10^{19} \in (0, 1)$, exact rational evaluation confirms
   $$
   Q_{12, q_{\mathrm{Ali}}}(x_0) > \left(\frac{1}{U_{\mathrm{Ali}}} + \tau_{12}(r)\right)^2, \qquad U_{\mathrm{Ali}} = \frac{58507881967451359318240374}{10^{26}},
   $$
   which proves $\beta(f_{q_{\mathrm{Ali}}}) < U_{\mathrm{Ali}} < B_{\mathrm{new}} \le \beta(f_{q^*})$.

## Verification

Run the standalone, zero-dependency, zero-float Python 3 verifier:

```bash
python3 -W error verify_c51a.py
```

The verifier performs:
- An AST zero-float self-audit (0 float literals, 0 `float()` calls, 0 floating-point module imports).
- Primary certification of $C_{51a} \ge 585078819674513593182403872439 / 10^{30}$ (48 Bernstein leaves, depth 47).
- Certified separation $\beta(f_{q_{\mathrm{Ali}}}) < U_{\mathrm{Ali}} < B_{\mathrm{new}} \le \beta(f_{q^*})$.
- 8/8 planted negative controls (impossible bound, endpoint violation, interior-peak violation between $Q(1)$ and $Q(x^*)$, $|q| > r$ violation, perturbed parameter, corrupted Chebyshev recurrence, insufficient truncation $N=8$, and false claim for $q_{\mathrm{Ali}}$).

Runtime: ~1.3 seconds on standard Python 3.
