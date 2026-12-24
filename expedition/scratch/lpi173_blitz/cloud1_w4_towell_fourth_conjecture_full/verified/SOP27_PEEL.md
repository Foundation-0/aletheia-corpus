# SOP-27 Why-Peel — Towell's Fourth Conjecture $k = 4t + 1$ ($t \ge 2$), Completing Every Odd $k \ge 9$

## 1. Core Structural Mechanism

For odd $k = 2m - 1$ ($m = \frac{k+1}{2}$; here $k = 4t + 1$, $m = 2t + 1$), define $N = m^2 + m + 1 = \frac{k^2 + 4k + 7}{4} = 4t^2 + 6t + 3$.

1. **Exact lower bottleneck — why $N = m^2 + m + 1$ is universal across all odd $k$ (`redImpossible`, `blueImpossible`, `lowerGeneral`):**
   Paint $R = [1, m] \cup \{k, 2k\}$ red and $B = [1, N - 1] \setminus R$ blue.
   - **Blue ceiling:** Every blue integer is $\ge m + 1$, so distinct blue $z, w$ satisfy
     $$z + kw \ge (m + 2) + k(m + 1) = (2m - 1)(m + 1) + m + 2 = 2m^2 + 2m + 1 = 2N - 1.$$
     Meanwhile distinct $x, y \le N - 1$ satisfy $x + y \le 2N - 3 < 2N - 1$. Thus $N = m^2 + m + 1$ is the **exact first integer** where the blue ceiling equation $(N - 1) + N = (m + 2) + k(m + 1)$ enters $[1, N]$ (encoded as edge `hged` in the forcing certificate).
   - **Red isolation:** The maximum pair sum in $R$ is $k + 2k = 3k$, forcing $w \in \{1, 2\}$. For $w = 2$, $x + y = z + 2k \ge 2k + 1$ forces $2k \in \{x, y\}$, yielding $y = z$ or $z = k \in \{x, y\}$, violating distinctness. For $w = 1$, $x, y \le m$ gives $x + y \le 2m - 1 = k < z + k$; including $k$ forces $y = z$; and including $2k$ with $y \le m$ gives $z = k + y \in [k + 2, k + m]$, which falls cleanly inside the empty gap $(k, 2k)$ because $m < k$.

2. **Parametric 23-coordinate, 66-equation forcing core (`force`, `upperShift`):**
   Once $N = 4t^2 + 6t + 3$ enters the interval, $15$ low affine coordinates $\{1, 2, t-1, t, t+1, t+2, 2t, 2t+1, 2t+2, 2t+3, 6t+1, 6t+3, 8t+2, 8t+3, 10t+3\}$ and $8$ high quadratic coordinates $\{4t^2+t, 4t^2+2t+1, 4t^2+2t+3, 4t^2+3t+1, 4t^2+4t+1, 4t^2+5t+2, 4t^2+6t+2, 4t^2+6t+3\}$ satisfy $66$ exact polynomial identities $x(t) + y(t) = z(t) + (4t + 1) w(t)$ forming a **minimally two-colour-UNSAT** $4$-uniform hypergraph (all $66$ single-edge deletions are two-colourable; colour-symmetry half-tree has $49$ DPLL leaves).

3. **Why $t \ge 2$ works despite vertex coincidences at $t = 2, 3$:**
   At $t = 2$ ($k = 9$), the $23$ parametric labels collapse to $17$ distinct integers (`{1: [a,j], 2: [b,k], 4: [i,v], 18: [f,w], 23: [p,q,t]}`), and at $t = 3$ ($k = 13$) to $22$ distinct integers (`{2: [b,j]}`), becoming all $23$ globally distinct for $t \ge 4$. Crucially, **no colliding pair ever co-occurs in the same hyperedge**, so the $23$-label UNSAT hypergraph projects homomorphically onto an edge-distinct $17$-vertex ($t = 2$) and $22$-vertex ($t = 3$) UNSAT core without degenerating any edge. At $t = 1$ ($k = 5$), the lower formula gives $13$, which genuinely fails: `paintFive` ($\text{red} = \{1,2,3,5,9,10\}$) avoids $[1, 13]$ (`thresholdControl`), and $R_2^{\neq}(5) = 14$.

4. **Odd-$k$ completion:**
   Combined with the companion $k = 4t - 1$ ($t \ge 3$) study (`studies/towell-distinct-rado-4t-minus-1`), this completes $R_2^{\neq}(k) = \frac{k^2 + 4k + 7}{4}$ for **every odd integer $k \ge 9$**, with finite odd exceptions $R_2^{\neq}(3) = 11$, $R_2^{\neq}(5) = 14$, $R_2^{\neq}(7) = 22$.

## 2. Remaining Boundary Wall

- **Even $k$ ($k \equiv 0, 2 \pmod 4$):** The odd formula $(k^2 + 4k + 7)/4$ is non-integral for even $k$. Exact SAT checks give $R_2^{\neq}(2) = 10$, $R_2^{\neq}(4) = 14$, $R_2^{\neq}(6) = 20$. For even $k = 2m$, the blue bottleneck $(m + 2) + 2m(m + 1) = 2m^2 + 3m + 2$ flips parity with $m$, splitting $k \equiv 0 \pmod 4$ and $k \equiv 2 \pmod 4$ into separate affine forcing templates. Settling both even residue classes would close Towell's fourth conjecture for **all** $k$.

**`LPI174_ESCALATE: YES`** — Even-$k$ residue classes ($k = 4t$ and $k = 4t + 2$) are the sole remaining boundary to a complete resolution of Towell's fourth conjecture for all $k$.
