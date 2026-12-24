# Joint Kernel Rank of a Pair of Weighted Truncation Maps Under a Triangular Polynomial Automorphism

Work ONLY inside the current working directory. Do NOT inspect parent directories or use web search.
Zero em dashes (U+2014) and zero en dashes (U+2013).

Consider a polynomial ring $R = K[x_0, x_1, \dots, x_m]$ over a field $K$ with positive integer coordinate weights $w(x_i) = w_i$ (especially geometric weights $w_i = B^i$ for an integer base $B \ge 3$), and weighted degree $W(x^a) = \sum_{i=0}^m a_i w_i$.

Let $T : R \to R$ be a triangular (de Jonquieres) algebra automorphism of the form
$$T(x_0) = x_0 + 1, \qquad T(x_r) = x_r + g_r(x_0, \dots, x_{r-1}) \quad (1 \le r \le m),$$
with $\deg_W(g_r) \le w_r$. Fix a truncation level $N = D w_m$ and a finite monomial support $S \subset \mathbb{Z}_{\ge 0}^{m+1}$, and define the pair of linear truncation maps
$$A_0(F) := F \bmod \{W \ge N\}, \qquad A_1(F) := T(F) \bmod \{W \ge N\}$$
mapping $K^S$ into $V_N \oplus V_N$, where $C_m = \dim_K V_N = \#\{a : W(a) < N\}$.

When $m = 0$, on any contiguous monomial block $x_0^s, \dots, x_0^{s+n-1}$, the shift matrix $M_{e,i} = \binom{s+i}{e}$ factors via the Vandermonde identity into unit-diagonal triangular matrices, so it has full rank $n$ over every field $K$.

## Tasks
1. For $m \ge 1$ and $S$ bounded by a weighted-degree polytope of normalized size $|S| / C_m < 2$, can the combined linear map $(A_0, A_1)$ EVER have a macroscopic rank drop $\operatorname{rk}(A_0, A_1) \le (2 - \varepsilon) C_m$ (with $\varepsilon > 0$ uniform as $B, D \to \infty$)?
2. Specifically, analyze BOTH: (a) characteristic $0$ (e.g., $K = \mathbb{Q}$), and (b) positive characteristic $K = \mathbb{F}_B$ when $g_r$ comes from the formal addition law $\psi_r(T(x)) = \psi_r(x) + \psi_r(1,0,\dots,0)$ with $\psi_r(x) = \sum_{i=0}^r B^i x_i^{B^{r-i}}$. Does the $m = 0$ Vandermonde triangular full-rank rigidity lift to $m \ge 1$, or do higher-coordinate syzygies / $B$-th power relations create a macroscopic rank defect?
3. Also determine whether restricting to an involution-invariant subspace ($F(T^{-1}(-x)) = \pm F(x)$), or passing to $d$-tuples of polynomials / differential-ideal filtrations, can lower the effective ratio of independent equations per unknown below the single-polynomial volume ratio.

Write your complete proofs, explicit small-$B$ predictions ($B \in \{3, 5, 7\}$, $m \in \{1, 2, 3\}$), and sharpest decision criterion to `REPORT_SHIFT_RANK.md`, plus a fast exact-integer verification script `verify_shift_rank.py` in CWD, and run `python3 -I -B verify_shift_rank.py`.
