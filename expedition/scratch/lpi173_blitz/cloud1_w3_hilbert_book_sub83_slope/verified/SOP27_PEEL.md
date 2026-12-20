# SOP-27 Why-Peel — Hilbert-Book Eventual Exact Slope 2 ($n_{\min}(r) = 2r + 3$)

- **LPI174_ESCALATE:** `YES`

## Bare Algebraic Mechanism

The signed-inertia Hilbert-Book arm problem (`Foundation-0/math0#203`, `feasibleDim_of_rows`) asks for $n$ rows $F \in \mathbb{R}_{\le 0}^{n \times r}$ with every row squared norm $\le 1$ whose Schur residual satisfies
$$\operatorname{residual}(\|x\|^2, Fx) = \|x\|^2 - \frac{1}{2}\|Fx\|^2 + \frac{(\mathbf{1}^\top Fx)^2}{2(n - 2)} < 0 \qquad (\forall x \ne 0).$$
Writing $A = -DF \in \mathbb{Z}_{\ge 0}^{n \times r}$ with $n = 2r + 3$ ($n - 2 = 2r + 1$), eliminating $t = (\mathbf{1}^\top Ax)/(2r+1)$ makes this equivalent to the coercive integer energy bound $\|Ax - t\mathbf{1}\|^2 > 2D^2\|x\|^2 + 2t^2$ for $(x, t) \ne (0, 0)$.

Previous constructions paid $\ge 2/3$ extra row per coordinate (slope $3$ and $8/3$) because local perturbations must simultaneously lift $\|Ax\|^2$ strictly above $2D^2\|x\|^2$ and cancel $\mathbf{1}^\top Ax$. The three-moment construction decouples those two costs:

1. **Diagonal coercivity margin inside the unit sphere:** Stack $D I_r$ ($r$ rows) with $M = (D+1)I_r + K$ ($r$ rows), where $K_{ij} = 2(i - j)^2 - 2$. Because $K_{ii} = -2$ and $K_{ij} \ge 0$ for $i \ne j$, every entry of $M$ is nonnegative ($M_{ii} = D - 1$) and the diagonal reduction from $D$ to $D - 1$ creates room $2D - 1$ inside the squared row-norm ceiling $D^2$ to absorb $\sum_{j \ne i} K_{ij}^2 < 4 r^5$. Meanwhile, the $+1$ in $(D+1)I_r$ supplies the full positive coercivity margin $+2D\|x\|^2$ in $D^2 I_r + M^\top M$.
2. **Rank-3 defect confinement:** Because $(i - j)^2 = i^2 - 2ij + j^2$, the perturbation kernel factors as $K = V H V^\top$ with $V_i = (1, i, i^2)$ and signature-$(1, 2)$ matrix $H = \bigl(\begin{smallmatrix}-2 & 0 & 2\\ 0 & -4 & 0\\ 2 & 0 & 0\end{smallmatrix}\bigr)$. Its entire negative contribution $2(D+1)x^\top K x$ lives in the 3-dimensional moment subspace $(S, T, U) = (\sum x_i, \sum i x_i, \sum i^2 x_i)$, independent of $r$.
3. **Three global tail rows:** Appending $(C + dj,\; C + dj^2,\; C - d(j + j^2))$ cancels $T$ and $U$ from $\mathbf{1}^\top Ax$ identically, dominates the negative quadratic forms in $(T, U)$ via $d^2(T^2 + U^2 + (T+U)^2) \ge d^2(T^2 + U^2)$ once $d^2 \ge 32D$ ($d = 32 R^2 r^2$ gives $d^2 = 32 D$), and covers the $-4DSt$ Schur cross-term through $3C^2 S^2$.

## Exact Boundary Wall & Why $r \ge 1369$ Is Not Intrinsic

1. **Sharp universal lower barrier ($2r + 3$ is unimprovable for all $r \ge 12$):** `#203`'s `feasible_lower_bounds` proves $n_{\min}(r) > 2r + \frac{2r}{r - 2\sqrt{r} - 1}$ for all $r \ge 12$. Because $\frac{2r}{r - 2\sqrt{r} - 1} = 2 + \frac{4\sqrt{r} + 2}{r - 2\sqrt{r} - 1} > 2$, no construction can reach $2r + 2$ for any $r \ge 12$.
2. **Exact barrier alignment at $r = 42$:** The `#203` lower bound itself forbids $2r + 3$ for $12 \le r \le 41$ (forcing $n_{\min}(r) \ge 2r + 4$) because $\frac{2r}{r - 2\sqrt{r} - 1} < 3 \iff (r - 3)^2 > 36r \iff r \ge 42$. Remarkably, comparing the two constraints on $C/D$ in the 3-tail-row ansatz gives the exact same threshold:
   - Row-norm ceiling ($r C^2 \le D^2$): $C/D \le 1/\sqrt{r}$.
   - Schur $t$-elimination floor ($3 C^2 > (2D + 3C)^2/(2r+1)$): $C/D > 2/(\sqrt{6r+3} - 3)$.
   This open window exists if and only if $2\sqrt{r} + 3 < \sqrt{6r+3} \iff r \ge 42$.
3. **Origin of the artificial $r \ge 1369$ cutoff:** Independent exact-integer Schur checks confirm that:
   - The verbatim integer choice $R = \lfloor\sqrt{r}\rfloor + 2$ already passes Sylvester's criterion at **$r = 140$** (failing at $r = 139$); the Lean threshold $r \ge 1369 = 37^2$ arises solely from the coarse Cauchy-Schwarz budget `(12 + 8R)^2 <= 11(7r + 4)` in `finish` (`7/4` instead of `2`, `11/12` instead of `1`, and $R = \lfloor\sqrt{r}\rfloor + 2$).
   - Replacing $D/C = R$ with a tight rational ratio $C/D \approx 1/\sqrt{r}$ ($s_{\mathrm{den}} = 10^4$, $s_{\mathrm{num}} = \lfloor 10^4\sqrt{r}\rfloor + 2$, $D = 10^{14} r^5 s_{\mathrm{num}}$, $d = \lfloor\sqrt{64D}\rfloor + 1$) makes the **exact same three-moment matrix** pass Sylvester's criterion starting at **$r = 42$** (failing at $r = 41$), hitting `#203`'s universal barrier down to the single integer!

## Escalation Direction (`LPI174_ESCALATE: YES`)

- Close the entire remaining $2r + 3$ gap $42 \le r \le 1368$ by replacing the integer $R = \lfloor\sqrt{r}\rfloor + 2$ with a tight rational pair $(p, q)$ satisfying $r p^2 < q^2$ and tightening the $t$-elimination inequality in `finish` from `7/4` to `2 - \varepsilon`.
- Determine $n_{\min}(r)$ on the small-rank regime $8 \le r \le 41$ where `#203` forces $n_{\min}(r) \ge 2r + 4$.
