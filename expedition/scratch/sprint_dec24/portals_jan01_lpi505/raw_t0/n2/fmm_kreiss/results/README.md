# Exact Dimension Exponent in the Hilbert-Space Kreiss Matrix Theorem

![Exact Hilbert-Space Kreiss Growth Exponent](exact_kreiss_exponent.png)

## Main Result

For a bounded linear operator $T$ on a complex Hilbert space, let

```math
K(T) = \sup_{|z| > 1} (|z| - 1)\Vert (zI - T)^{-1}\Vert,
\qquad
M(N, K) = \sup_{T \in \mathbb{C}^{N \times N},\ K(T) \le K}\ \sup_{n \ge 0} \Vert T^n \Vert.
```

For every $1 < K < \infty$, define

```math
d = \sqrt{1 - K^{-2}}, \qquad D = K + \sqrt{K^2 - 1}, \qquad
\beta(K) = 1 - D^{-2} = 1 - \frac{1}{(K + \sqrt{K^2 - 1})^2} = \frac{2d}{1 + d}.
```

**Theorem (`PROOF.md`, Section 1).** For every $K > 1$ and every $N \ge 1$,

```math
e^{-5K} (N / 4)^{\beta(K)} \;\le\; M(N, K) \;\le\; C_K\, N^{\beta(K)} (1 + \log N)^{3 - \beta(K)}.
```

More generally, for every Hilbert-space operator $T$ with $K(T) \le K$, minimal polynomial degree $m$ (or $\infty$ if nonalgebraic), and $L = \min(m, n + 1)$,

```math
\Vert T^n \Vert \;\le\; C_K\, L^{\beta(K)} (1 + \log L)^{3 - \beta(K)}.
```

### Consequences

- **Exact sharp exponent in both dimension $N$ and power index $n+1$:**
  ```math
  \lim_{N \to \infty} \frac{\log M(N, K)}{\log N}
  = \lim_{n \to \infty} \frac{\log \sup_{K(T) \le K} \Vert T^n \Vert}{\log(n + 1)}
  = 1 - \frac{1}{(K + \sqrt{K^2 - 1})^2}.
  ```
- **Near $K = 1$ (no jump):** $\beta(1) = 0$ and $\beta(1 + h) \sim 2\sqrt{2h}$ as $h \downarrow 0$.
- **Large $K$ (rules out any $O(1/K)$ saving):** $1 - \beta(K) \sim 1 / (4K^2)$ as $K \to \infty$, improving the asymptotic saving over Arnold's power-index bound ($1 - \frac{1}{2}\log_2(1 + (2eK)^{-2}) \sim 0.0244/K^2$) by a factor of about $10.2\times$ and proving no $c > 0$ can yield $M(N, K) = O_K(N^{1 - c/K})$ for all large $K$.
- **Exact canonical weighted-shift constant (Corollary 4):** the infinite forward shift $S e_j = \sqrt{1 + b/j}\, e_{j+1}$ on $\ell^2(\mathbb{N})$ has exact Kreiss constant
  ```math
  K(S) = \frac{2 - b}{2\sqrt{1 - b}}, \qquad 0 < b < 1,
  ```
  and the critical $\ell^q$ resolvent sampling exponent is $q_{\mathrm{crit}} = 2(K + \sqrt{K^2 - 1})^2$.

## Contents

- [PROOF.md](PROOF.md): complete computer-free proof (Sections 1 to 9), literature comparison, and scope notes.
- [verify.py](verify.py): standard-library exact rational and numerical checker (1,008 rational tridiagonal factorizations, 192 polynomial minor certificates covering every radius $R > 1$ for 12 shifts, stress tests, and negative controls).
- [exact_kreiss_exponent.png](exact_kreiss_exponent.png): comparison plot of $\beta(K)$ and $1 - \beta(K)$ against Spijker (1991), Nikolski (2013), Lorist-Meyries-Veraar (Aug 2026), and Arnold (Aug 2026).
- [SHA256SUMS](SHA256SUMS): integrity checksums.

## Reproduction

```bash
python3 -I -B verify.py
shasum -a 256 -c SHA256SUMS
```

## Status & Caveats

- The proof is a research manuscript and has not yet undergone independent peer review.
- Removing the logarithmic factor $(1 + \log N)^{3 - \beta(K)}$ remains open.
- **Lean 4 formalization complete:** All main theorems (Lemmas 1 and 2, Proposition 3, upper bounds in $N$, $m$, and $n+1$, explicit nilpotent lower bound, exact limits for $M_2(N, K)$ and $M_{\mathrm{pow}}(n, K)$, Corollary 4 on $K(S)$ and $q_{\mathrm{crit}}$, endpoint $K = 1$, and Section 7 asymptotics) are formalized unconditionally in [`formalization/exact-kreiss-exponent/`](../../formalization/exact-kreiss-exponent) (13 Lean files, 9,356 lines, 6,337 Lake jobs, 22 exported theorems, 0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
