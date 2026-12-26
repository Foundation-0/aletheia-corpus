# Asymptotic Convergence, Quantitative Bounds, and Weighted Cap-Set Structure for Product d-th Power Avoidance

Standalone companion repository for the `math.NT` / `math.CO` manuscript *Asymptotic Convergence, Quantitative Bounds, and Weighted Cap-Set Structure for Product $d$-th Power Avoidance* (Nakul Tiruviluamala, December 2026).

## Main Results

- **Theorem 1.1 (Asymptotic convergence $C_d \to 1$):** Proves $\lim_{d \to \infty} C_d = 1$ with completely elementary two-sided bounds $2^{-(d+1)} \le 1 - C_d \le (e^{12} + 4/3)\exp(-\sqrt{(\log d)/2})$ (tightened to $2^{-d}$ for odd $d$), plus the universal single-prime floor $C_d \ge \frac{8}{\pi^2}(1 - 2^{-(d-1)})$ (odd) / $\frac{8}{\pi^2}(1 - 2^{-d})$ (even), strictly improving $6/\pi^2$ for all $d \ge 4$.
- **Theorem 1.2 (Exact smooth-rough sandwich & weighted cap-set structure for $d = 3$):** Proves $\Gamma_r(d) \cdot \frac{6}{\pi^2} \prod_{j=1}^r \frac{p_j^2}{p_j^2 - 1} \le C_d \le \Gamma_r(d)$ for all $d \ge 2, r \ge 1$ without requiring $p_r \ge d - 1$; characterizes $d = 3$ avoidance via cap sets in $\mathbb{F}_3^r$; and evaluates $\Gamma_1(3) = 27/32$, $\Gamma_2(3) = 3/4$, and $\Gamma_3(3) = 1633/2250 < 0.7258$, improving the upper bound $C_3 < 0.73$ of Fleiner et al. (2026).
- **Theorem 1.3 (Exact single-prime thresholds for $2 \le d \le 6$):** Determines the saturated EGZ sets $\mathcal{D}_1(d)$ ($|\mathcal{D}_1(d)| = 2d - 2$) for $2 \le d \le 6$, yielding explicit two-sided intervals for $C_4, C_5, C_6$: $0.76228 < C_4 \le 0.94043$, $0.77892 < C_5 \le 0.96097$, $0.80111 < C_6 \le 0.98835$.

## Verification

```bash
python3 -W error anc/certify_wave108k.py
python3 -W error audit/hunt_counterexamples_108k.py
```

- Zero-float AST check: `0` violations (`SHA-256: 0c873b93b049196f457a0235d256b5b856d54940737b58718aed44a003644160`).
- Harness^2 Gates 1-5 sign-off: see `audit/HARNESS2_SIGNOFF.md`.
