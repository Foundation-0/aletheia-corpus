# Structural Peel: Balanced Signed 4-Cube Refinements for $K_5$ ($512$-Part) and $K_6$ ($2048$-Part)

## 1. Unified Coordinate Construction and Exact Catalogue Equivalence

Both constructions live on $\mathbb{F}_2^{n-3} \times \mathbb{F}_2^4 \times \mathbb{F}_2^{n-3} \times \mathbb{F}_2$ ($n \in \{5, 6\}$, fiber count $L = 2^{n-3} \in \{4, 8\}$, giving $32 L^2 = 512$ parts for $K_5$ and $2048$ parts for $K_6$):

- **Elliptic quadratic form on $\mathbb{F}_2^4$:** $Q_4(dv) = \mathbf{1}[|dv| \in \{1, 2\}]$ ($6$ zeros, $10$ ones, Arf invariant $1$).
- **Fractional 4-cube cut:** $F_4 = \{dv \in \mathbb{F}_2^4 : |dv| = 1\} = \{e_0, e_1, e_2, e_3\}$ within each constant-$w$ fiber ($dw = 0$).
- **Jordan–Wigner frustrated phase:** $\phi(v, i) = \operatorname{popcount}(v \bmod 2^i) \bmod 2$ satisfies edge symmetry $\phi(v, i) = \phi(v \oplus e_i, i)$ and frustrates every square of $Q_4$: $\phi(v, i) \oplus \phi(v \oplus e_j, i) \oplus \phi(v, j) \oplus \phi(v \oplus e_i, j) = 1$ for all $j < i$.
- **Step-graphon edge densities** for blue density parameter $r \in (0, 1/2]$ (equivalently low red probability $q = 1 - 2r \in [0, 1)$ and base average red probability $p = 1 - r$):
  - For $dw \neq 0$: red $= Q_4(dv) \oplus \langle du, dw \rangle \in \{0, 1\}$.
  - For $dw = 0, |dv| = 2$: red $= 1$; for $dw = 0, |dv| \in \{0, 3, 4\}$: blue $= 1$.
  - For $dw = 0, |dv| = 1$ (direction $i$): blue $= 2r$ if $a \oplus a' = \phi(v, i)$ else $0$ (red $= 1 - \text{blue}$).

Summing over all $(u, v, w)$ orbits produces 16 nonzero $(c, a, b, h, d)$ rows for $K_5$ and 25 rows for $K_6$, collapsing identically to the univariate polynomials of `[Kaw2026-89b]` ($q = 1 - 2r$) and `[Par2026]` / `[Du2026-89c]` / `[NW2026-89c]`:

$$P_5(r) = \frac{7459 - 3220 r + 5010 r^2 - 770 r^3 + 185 r^4 + 40 r^6}{2^{22}},$$
$$P_6(r) = \frac{801256 - 175500 r + 320700 r^2 - 30420 r^3 + 12420 r^4 + 1002 r^5 + 2640 r^6 + 240 r^8 + 320 r^9}{2^{34}}.$$

## 2. Why Closer Rationals Beat the Live Catalogue and Where the Continuous Algebraic Optimum Sits

Near the unique stationary point $r_n^* \in (0, 1/2)$ where $P_n'(r_n^*) = 0$, Taylor expansion gives $P_n(r) - P_n(r_n^*) \approx \frac{1}{2} P_n''(r_n^*) (r - r_n^*)^2$, with $P_5''(r_5^*) \approx 2.075477 \times 10^{-3}$ and $P_6''(r_6^*) \approx 3.507831 \times 10^{-5}$.

- **$K_5$ ($C_{89b}$):** $r_5^* = 0.345745170091481755813585854183\ldots$ (degree-5 algebraic root of $P_5'(r)=0$, $q_5^* = 1 - 2r_5^* = 0.30850965981703648837\ldots$), with continuous algebraic minimum $P_5(r_5^*) = 0.001648779434291846379485074303\ldots$.
  - Live catalogue `[Kaw2026-89b]`: $r = 3417/9883$ ($q = 3049/9883$, semiconvergent), excess $P_5(r) - P_5(r_5^*) = 2.488719 \times 10^{-18}$.
  - Compact convergent witness: $r = 15033/43480$ ($q = 6707/21740$), excess $1.0735 \times 10^{-23}$, improving the catalogue by $2.488708 \times 10^{-18} > 10^{-18}$.
  - Tighter convergent witness: $r = 157879/456634$ ($q = 70438/228317$), excess $9.9139 \times 10^{-28}$, improving $15033/43480$ by $1.0734 \times 10^{-23} > 10^{-23}$.
  - Kernel-proved derivative bracket (`stationary5`): $r_5^* \in (71423/206577,\; 157879/456634)$ (width $1.06 \times 10^{-11}$).

- **$K_6$ ($C_{89c}$):** $r_6^* = 0.283174943456218423526697305360\ldots$ (degree-8 algebraic root of $P_6'(r)=0$, $q_6^* = 0.43365011308756315294\ldots$), with continuous algebraic minimum $P_6(r_6^*) = 4.5207993343213840812577680804\ldots \times 10^{-5} = 0.74068776293521556787327272\ldots \cdot 2^{-14}$.
  - Live catalogue `[NW2026-89c]`: $r = 1609/5682$ ($q = 1232/2841$), excess $P_6(r) - P_6(r_6^*) = 4.480450 \times 10^{-22}$.
  - Compact convergent witness: $r = 19547/69028$ ($q = 14967/34514$), excess $3.5469 \times 10^{-26}$, improving the catalogue by $4.480095 \times 10^{-22} > 10^{-22}$.
  - Tighter convergent witness: $r = 88766/313467$ ($q = 135935/313467$), excess $2.7208 \times 10^{-29}$, improving $19547/69028$ by $3.5441 \times 10^{-26} > 10^{-26}$.
  - Kernel-proved derivative bracket (`stationary6`): $r_6^* \in (88766/313467,\; 19547/69028)$ (width $4.62 \times 10^{-11}$).

## 3. Why No Balanced Refinement Beats the Algebraic Minimum: The Four-Cycle / Schatten-4 Barrier

Replace the $2 \times 2$ sign split on every fractional edge $e \in F_4$ by *any* non-negative balanced kernel $M_e(x, y) = 1 + \Delta_e(x, y) \ge 0$ of *arbitrary* refinement size $m \ge 2$ (or continuous), satisfying $\mathbb{E}_y[M_e(x, y)] = \mathbb{E}_x[M_e(x, y)] = 1$ (so $\Delta_e$ has zero row and column averages) and $r M_e \le 1$:

1. **Forest invariance ($d = 0$):** Integrating out leaves kills every $\Delta_e$, so every forest row $(c, a, b, h, 0)$ is independent of the choice of balanced refinement.
2. **Color separation of cycles ($d \ge 1$):**
   - Every red cycle ($c = 0, d > 0$) must have diagonals at $|dv| = 2$ ($Q_4 = 1$, red), because repeated vertices ($|dv| = 0$) have $Q_4(0) = 0$ (blue). Hence the *only* red cycle motif is a non-degenerate square $C_4$ of $Q_4$: `(0, 4, 0, 0, 1)` with weight $R = 135$ ($K_5$) and $R = 6615$ ($K_6$).
   - Conversely, every blue cycle ($c = 1, d > 0$) cannot contain vertices at $|dv| = 2$, so within any $w$-fiber its fractional subgraph consists of disjoint complete bipartite graphs $K_{p,q}$ on repeated vertices of single base edges (cycle rank $d = pq - p - q + 1$), with $K_{2,2}$ weight $A = 75$ ($K_5$) and $A = 4590$ ($K_6$).
3. **Four-cycle non-negativity + Schatten-4 Hölder bound:** On any red $C_4 = (e_1, e_2, e_3, e_4)$,
   $$\mathbb{E}\!\left[\prod_{i=1}^4 (1 - r M_{e_i})\right] = (1 - r)^4 + r^4\bigl(t(C_4; M) - 1\bigr), \qquad t(C_4; M) = 1 + \operatorname{tr}(\Delta_1 \Delta_2 \Delta_3 \Delta_4) \ge 0.$$
   Non-negativity $M_e \ge 0$ caps the red $C_4$ reduction at $-r^4$ (dropping non-negativity allows $\lambda = 2$, i.e. `((3,-1),(-1,3))`, which plunges $t(C_4; M)$ to $-15$, verified as a negative control). Simultaneously, Schatten-4 Hölder gives $1 - t(C_4; M) \le \frac{1}{4}\sum_{i=1}^4 s_{e_i}$ where $s_e = \|\Delta_e\|_{S_4}^4 = t(K_{2,2}, M_e) - 1 \ge 0$, so attaining $t(C_4; M) = 0$ forces average $s_e \ge 1$ (i.e. $t(K_{2,2}, M_e) \ge 2$).
4. **Sharp kink optimality at $s = 1$ (`audit`):** For $r \in (0, 1/2]$, blue $K_{p,q}$ cycles have slope $\le d \cdot 2^{d-1} r^a \le d \cdot 2^{d-1} 2^{-(a-4)} r^4$ at $s = 1$. Summing gives $U = 85 < R = 135 \le 2A = 150$ ($K_5$) and $U = 5697.5 < R = 6615 \le 2A = 9180$ ($K_6$). Because $R > U$, pushing amplitude $s$ up from $0$ to $1$ strictly lowers the density for every $r \in (0, 1/2]$; above $s = 1$, red $C_4$ gain saturates at $-R r^4$ while blue $K_{p,q}$ costs grow strictly ($+K r^4$ with $K = 115$ for $K_5$, $K = 8725$ for $K_6$, decomposed by affine fiber rank $2320 + 4515 + 1890 = 8725$ with $2 \cdot 1890 > 2320$ in `ranks`). Thus $s \equiv 1$ — the $2$-part frustrated sign split — sits at the unique sharp kink; $3$-part or $4$-part balanced refinements cannot push $t(C_4; M)$ below $0$ and strictly worsen blue $K_{p,q}$ terms.

## 4. Asymmetric Layer Probabilities, Boundary Locks, and Vertex-Weight Stability

- **Diagonal-dominance gap (`audit`):** $T - W - 4\max(0, K - R) = 2040 > 0$ ($K_5$) and $90500 > 0$ ($K_6$). Direct exact Hessian evaluations confirm strict convexity across non-uniform fiber probabilities $r_w$ (perpendicular eigenvalue $+4.518 \times 10^{-4}$ for $K_5$, $+3.427 \times 10^{-6}$ for $K_6$) and across the 4 hypercube directions $(r_0, r_1, r_2, r_3)$ of $Q_4$ ($+3.065 \times 10^{-4}$ for $K_5$).
- **All 0/1 boundary edge orbits strictly locked:** Exact orbit-by-orbit directional derivatives $dM/dW_{\text{blue}}$ at $r_n^*$ confirm zero gradient on the fractional orbit ($+3.38 \times 10^{-13}$ for $K_5$, $+3.36 \times 10^{-15}$ for $K_6$) and strict outward lock on *every* boundary orbit:
  - $K_5$ ($512$-part): all 18 boundary orbits locked; tightest margin $+7.115 \times 10^{-6}$ on the complementary split half (`w1=0, |dv|=1, a1=1`).
  - $K_6$ ($2048$-part): all 12 boundary orbits locked; tightest margin $+3.889 \times 10^{-8}$ on the complementary split half (`w1=0, |dv|=1, a1=1`).
- **Non-uniform vertex weights ($K_5$):** Block-Walsh diagonalization of the full $512 \times 512$ pair-density matrix $M_{\text{pair}}$ at $r_5^*$ yields strictly positive eigenvalues on all $511$ zero-sum weight directions (minimum eigenvalue $+9.314 \times 10^{-4}$ on the $\alpha \neq 0$ sector, $+1.815 \times 10^{-3}$ on $\alpha = 0$), establishing strict local optimality even under arbitrary vertex-weight perturbations (extending `[NW2026-89b]` beyond uniform weights).

**Takeaway:** Within the fixed base skeletons on $\mathbb{F}_2^8$ and $\mathbb{F}_2^{10}$, the continuous algebraic minima $P_5(r_5^*)$ and $P_6(r_6^*)$ are rigid barriers against balanced refinements of any order, asymmetric fiber/direction weights, boundary edge perturbations, and non-uniform block weights. Breaking below $P_5(r_5^*)$ or $P_6(r_6^*)$ requires a genuinely new base incidence skeleton rather than further refinement of the $Q_4$ fractional layer.
