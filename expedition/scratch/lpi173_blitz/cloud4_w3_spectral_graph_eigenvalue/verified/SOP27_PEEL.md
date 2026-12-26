# SOP-27 Why-Peel — Exact Binary Gram Spectrum & Sharp Singleton Obstruction ($O - E \le S$)

## 1. Core Structural Mechanism

Consider two binary rows partitioned into an even number $k$ of column blocks of widths $n_i$, with shifted row weights $a_i + x$ and $b_i + y$ ($0 \le x \le t$, $0 \le y \le u$, $t, u \ge 1$, $0 \le a_i \le n_i - t$, $0 \le b_i \le n_i - u$). Under $\pm 1$ sign encoding, the off-diagonal Gram entry is $N - 2d$ where $d$ is the Hamming distance.

1. **Coordinate decoupling of Minkowski endpoints (`bounds`):**
   At fixed shifts $(x, y)$, block $i$ admits column-type multiplicities $(i_i, j_i, k_i, l_i) \ge 0$ with $i_i + j_i = a_i + x$, $i_i + k_i = b_i + y$, $i_i + j_i + k_i + l_i = n_i$. Varying $i_i$ across its integer feasibility interval sweeps $j_i + k_i = (a_i + x) + (b_i + y) - 2i_i$ across every step-$2$ integer in $[|a_i - b_i + (x - y)|,\; n_i - |n_i - a_i - b_i - (x + y)|]$. Summing over blocks yields a contiguous parity-arithmetic progression
   $$D(x, y) = [L(x - y), H(x + y)] \cap (L(x - y) + 2\mathbb{Z}),$$
   whose lower endpoint $L(z)$ depends strictly on the difference $z = x - y$ and whose upper endpoint $H(s)$ depends strictly on the sum $s = x + y$.

2. **Parity locking via even block count (`par`):**
   Because $L(z) \equiv L(0) + k z \pmod 2$, an even block count $k$ forces every $(x, y)$ into the single parity coset $L(0) + 2\mathbb{Z}$.

3. **Diagonal step-$2$ descent eliminates every second gap (`cut`, `step`, `descend`):**
   If a parity-compatible $d \in [\ell, h]$ is unrealizable for all $(x, y) \in [0, t] \times [0, u]$, then $L(x - y) \le d \iff H(x + y) < d$ everywhere on the grid. Stepping $(x, y) \mapsto (x - 1, y - 1)$ fixes $x - y$ (hence fixes $L(x - y) \le d$) while lowering $s = x + y$ by $2$, forcing $H(s) < d \iff H(s - 2) < d$ for all $2 \le s \le t + u$. Strong induction mod $2$ collapses all $s$-thresholds onto $\{H(0), H(1)\}$. Because `bridge` guarantees $L(0) \le H(1)$, any missed $d$ cannot satisfy $H(1) < d$ (else `cut(0,0)` forces $H(0) < d$, contradicting $d \le h$). Therefore $H(0) < d \le H(1)$, which via `step(2)` and `cut(1,0), cut(0,1)` traps every missing distance inside the single open interval $(E, O)$ where $E = \max(H(0), H(2))$ and $O = \min(L(-1), L(1))$.

4. **Why singletons are the sole obstruction (`bridge` + `Fits` collapse):**
   Block-by-block, every nonsingleton block ($n_i \ge 2$) satisfies $|a_i - b_i + 1| + |a_i - b_i - 1| \le (n_i - |n_i - a_i - b_i|) + (n_i - |n_i - a_i - b_i - 2|)$ with defect $\le 0$, whereas each singleton block ($n_i = 1$, forcing $a_i = b_i = 0$) incurs exact defect $+2$. Summing gives $L(1) + L(-1) \le H(0) + H(2) + 2S$, hence $O - E \le S$ and at most $\max(0, \lfloor S/2 \rfloor - 1)$ missing parity-compatible distances.
   - When $S = 0$, $O \le E$, so $(E, O) = \emptyset$ and the entire parity-compatible hull is gap-free.
   - When $S > 0$, the uniform shift bound `Fits q t u` on a singleton block ($a_i + t \le 1$, $b_i + u \le 1$, $t, u \ge 1$) forces $t = u = 1$, restricting $(x, y) \in \{0, 1\}^2$ so $(0, 0), (1, 1)$ stay $\le E$ and $(1, 0), (0, 1)$ stay $\ge O$ — making $(E, O)$ completely unreachable.
   - The explicit infinite family `family r s e` pairs $2s + e$ defect-$2$ singletons with $r$ zero-defect quadruples of width-$2$ blocks (plus one parity-balancing $(2,0,0)$ when $e = 1$), attaining $O - E = 2s = 2\lfloor S/2 \rfloor$ and $\max(0, \lfloor S/2 \rfloor - 1)$ missing distances for every $S \ge 0$ and arbitrary nonsingleton size $r \ge 0$.

## 2. Remaining Boundary Wall

1. **Odd block count $k$:** When $k$ is odd, $L(x - y) \equiv L(0) + (x + y) \pmod 2$ separates even-$s$ and odd-$s$ grids into opposite parity cosets. Because `descend` operates within each mod-$2$ chain independently, each parity coset is conjectured (and numerically confirmed across $870$ small odd-$k$ instances, $0$ gaps) to be completely gap-free — even when $S > 0$.
2. **Non-uniform per-block shift caps $(t_i, u_i)$:** Allowing nonsingleton blocks to shift by $t, u \ge 2$ while clamping singletons at $1$ breaks the $S > 0 \implies t = u = 1$ grid collapse; whether $(E, O)$ can then be bridged by $(2, 0)$ or $(2, 1)$ shifts is open.
3. **Higher-row binary Gram completion ($r \ge 3$ rows):** Extending from a single off-diagonal distance $d$ to the $\binom{r}{2}$-tuple of pairwise Hamming distances couples the cut-polytope triangle inequalities with singleton-block rank-$1$ column rigidity.

**`LPI174_ESCALATE: YES`** — Odd-$k$ gap-free coset theorem, non-uniform shift caps, and $r = 3$ binary Gram polytope singleton obstructions are clean next targets.
