# SOP-27 Why-Peel: 2-Adic Divided-Difference Classification & Lifting for Triangular Newton / Bessel Polynomials (`cloud4`)

## 1. Bare 2-Adic Mechanism

Let $T_i = i(i+1)/2$, $P_j(t) = \prod_{i=0}^{j-1}(t - T_i)$, and $F_x(t) = \sum_{j=1}^N c_j x^{j-1} P_j(t)$ with $N \ge 7$ and $c_j \in \mathbb{Z}$.

1. **Period-8 triangular residue lock (why the cutoff is strictly $j = 7$):**
   Modulo $4$, $T_i$ has period $8$:
   $$(T_0, T_1, T_2, T_3, T_4, T_5, T_6, T_7) \equiv (0, 1, 3, 2, 2, 3, 1, 0) \pmod 4.$$
   Among the first $8$ nodes $\{T_0, \dots, T_7\}$, **both** parities appear exactly **four** times: four even nodes ($0, 2, 2, 0 \bmod 4$) and four odd nodes ($1, 3, 3, 1 \bmod 4$). Because the second divided difference $V_j(u, v, w) = P_j[u, v, w]$ is a sum of products obtained by deleting two factors from $\prod_{i=0}^{j-1}(t - T_i)$ and substituting $u, v, w$ into the remaining $j - 2$ factors, whenever $u \equiv v \equiv w \pmod 2$ and $j \ge 8$, every summand retains at least $4 - 2 = 2$ factors of the form $(\text{same parity}) - (\text{same parity}) \equiv 0 \pmod 2$. Therefore $4 \mid P_{8+k}(u)$, $4 \mid U_{8+k}(u, v)$, and $4 \mid V_{8+k}(u, v, w)$ for all $k \ge 0$ (`Triangular.ztail`), annihilating all coefficients $c_j$ with $j \ge 8$ modulo $4$.
   At $j = 7$, only three even indices ($i = 0, 3, 4$) lie in $\{0, \dots, 6\}$, so $V_7(0, 0, 2) \equiv 2 \pmod 4$ survives and forces $2 \mid c_7$. Hence the 7-coefficient truncation is sharp.

2. **Exact 8-pattern classification on $(\mathbb{Z}/4\mathbb{Z})^7$:**
   Evaluating $S_x = F_x[u,v]$ and $D_x = F_x[u,v,w]$ at seven explicit same-parity witnesses (`Triangular.necessary`) cuts the $4^7 = 16,384$ coefficient vectors down to the exact $8$-element locus
   $$(c_1, \dots, c_7) \equiv (b, b, 2, -b, 2, 2e, 2f) \pmod 4, \qquad b \in \{1, 3\},\; e, f \in \{0, 1\},$$
   which is also sufficient across all $32$ same-parity residue classes of $(u, v, w, x) \bmod 4$ (`Triangular.small`, `Triangular.classification`).

3. **2-adic isometry & unique Hensel lifting (`Triangular.fibres`):**
   Setting $H(z) = S_x(u, u + 2z)$, the second divided-difference identity gives
   $$H(z) - H(r) = 2(z - r)\, D_x(u, u + 2z, u + 2r).$$
   Since $D_x \equiv 2 \pmod 4$ holds globally on same-parity triples, writing $D_x = 2(1 + 2b)$ yields $H(z) - H(r) = 4(z - r)(1 + 2b)$, so $v_2(H(z) - H(r)) = 2 + v_2(z - r)$ for all $z \ne r$. Thus $z \mapsto (H(z) - (x - 1))/4$ is an exact 2-adic isometry on $\mathbb{Z}_2$, forcing a unique preimage class modulo $2^k$ for every target $y \equiv x - 1 \pmod 4$ at modulus $2^{k+2}$.

4. **Why Bessel polynomials $B_n(x) = y_n(2x)$ land inside `Good`:**
   Because $(n - k)(n + k + 1) = 2(T_n - T_k)$, we have the exact triangular Newton expansion
   $$B_n(x) = \sum_{j=0}^n \frac{(n+j)!}{(n-j)!j!} x^j = 1 + 2x \sum_{j=1}^n \frac{2^{j-1}}{j!} x^{j-1} P_j(T_n).$$
   By Legendre's formula, $v_2(2^{j-1}/j!) = s_2(j) - 1 \ge 0$, so every coefficient lies in $\mathbb{Z}_{(2)}$. Clearing the odd denominator $M_N = \operatorname{odd}(N!)$ gives integral coefficients satisfying $(c_1, \dots, c_7) \equiv M_N \cdot (1, 1, 2, 3, 2, 2, 0) \pmod 4$, which lies in `Good` with $(b, e, f) = (M_N \bmod 4, 1, 0)$. For odd $x$ and common parity, $v_2(\Delta) - v_2(L) = v_2(2x \cdot D_x) = 1 + 1 = 2$. For odd $x$ and mixed parity, $P_4(t) \equiv t^2(t+1)^2 \pmod 2$ kills $V_j \bmod 2$ for all $j \ge 4$, leaving $D_x \equiv c_2 x V_2 \equiv 1 \pmod 2$ and $v_2(\Delta) - v_2(L) = 1$. For even $x$, $B[u,v,w] = 2x^2(1 + O(x))$ forces $v_2(\Delta) - v_2(L) = 1 + 2v_2(x)$.

## 2. Sharpness Boundary & Scope

- **Sharpness (all 11 negative controls rejected):** Dropping any single one of the 7 coefficient congruences breaks `Law`; breaking $u \equiv v \equiv w \pmod 2$ or $2 \nmid x$ breaks `Law`; and choosing $y \not\equiv x - 1 \pmod 4$ yields an empty fibre.
- **Formalisation boundary:** Lean 4.36.0 proves the full general classification and 2-adic lifting theorems (`Triangular.classification`, `Triangular.fibres`, Theorems I–II) for arbitrary integral $c$. The Bessel determinant valuation consequence (odd-denominator clearing plus mixed-parity and even-$x$ regimes) is proved mathematically and verified across $24,496$ Bessel triples and $16,192$ determinants in exact rational Python.

## 3. Escalation Tag

`LPI174_ESCALATE: YES`
**1-Equation Wall:** For order-$d$ Bessel–Vandermonde determinants $\Delta_d = \det\!\big(1, T_{n_i}, \dots, T_{n_i}^{d-1}, B_{n_i}(x)\big)_{0 \le i \le d}$ at $d \ge 3$ (governed by $B_x[T_{n_0}, \dots, T_{n_d}]$), does $v_2(\Delta_d) - v_2(V(T_{n_0}, \dots, T_{n_d}))$ remain an exact function of $(v_2(x), \text{node parities})$ via a sharp finite-coefficient cutoff $N(d)$ in the triangular Newton basis, or does higher-order cancellation break exact valuation rigidity at $d = 3$?
