# Exact Volume of a Two-Cut Simplex Polytope

Work ONLY inside the current working directory. Do NOT inspect parent directories or use web search.
Zero em dashes (U+2014) and zero en dashes (U+2013).

For each integer $m \ge 1$ and real parameter $\rho > 0$, define the $(m+1)$-dimensional polytope
$$P_m(\rho) := \Bigl\{ u \in \mathbb{R}_{\ge 0}^{m+1} : \sum_{i=0}^m u_i \le 1 + \rho,\quad \sum_{i=0}^m (i+1) u_i \le 2 + \rho \Bigr\}.$$
For example, at $m = 1$, $\operatorname{Vol}(P_1(\rho)) = 1 \iff (\rho + 2)^2 = 6$, so $\rho_{\mathrm{crit}}(1) = \sqrt{6} - 2 \approx 0.44949$; at $m = 2$, $\operatorname{Vol}(P_2(\rho)) = 1/3 \iff (\rho + 2)^3 = 15$, so $\rho_{\mathrm{crit}}(2) = 15^{1/3} - 2 \approx 0.46621$.

## Tasks
1. Derive an exact closed-form formula for $\operatorname{Vol}(P_m(\rho))$ for all $m \ge 1$ and $\rho \in (0, 1)$ (via Laplace transform, divided differences, or simplex slicing).
2. Let $\rho_{\mathrm{crit}}(m)$ be the unique positive solution to $\operatorname{Vol}(P_m(\rho)) = 2/(m+1)!$. Prove whether $\rho_{\mathrm{crit}}(m)$ is strictly increasing in $m$, determine $\lim_{m \to \infty} \rho_{\mathrm{crit}}(m)$, and determine whether $\rho_{\mathrm{crit}}(m)$ can ever drop below $1/3$ or below $\sqrt{6} - 2$.
3. Now replace the second linear cut $\sum_{i=0}^m (i+1) u_i \le 2 + \rho$ by a general convex cut $\sum_{i=0}^m u_i + \Phi(u) \le 2 + \rho$, testing both linear functionals $\Phi(u) = \sum_{i=1}^m c_i u_i$ ($0 \le c_1 \le \dots \le c_m$) and sublinear/max functionals such as $\Phi(u) = \max_{1 \le i \le m} i u_i$ or $\Phi(u) = \sum_{i=1}^m \alpha_i u_i^p$. Characterize the exact threshold condition on $(c_1, \dots, c_m)$ or $\Phi$ required for the polytope volume to exceed $2/(m+1)!$ at $\rho = 1/3$.

Write your complete proofs and sharpest criteria to `REPORT_POLYTOPE.md` and a fast exact-rational (`fractions.Fraction`, zero floats) verification script `verify_polytope.py` in CWD, and run `python3 -I -B verify_polytope.py`.
