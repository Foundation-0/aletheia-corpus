# SOP-27 Why-Peel: Exact Maximum Frustration of Arbitrary Clique Books Over a Triangle

## 1. Bare Structural Mechanism

Write $G = K_3 \vee \bigl(n K_1 \sqcup \bigsqcup_{i=1}^m K_{k_i}\bigr)$ with $n, m \in \mathbb{N}$ and $k_i \ge 2$, and set $h(t) = \lfloor (t-1)^2/4 \rfloor$. Fixing vertex $0 \in K_3$ unswitched by global sign-flip symmetry leaves four switching states $s \in S = \mathbb{F}_2^2 = \{A, B, C, D\}$ on the base triangle. Because distinct pages share no vertices outside $K_3$, the minimum negative-edge count of any signing $\sigma$ splits additively given $s$:
$$\ell(G, \sigma) = \min_{s \in S} \Bigl(\mathrm{tri}_\sigma(s) + \sum_{\text{page } i} p_{k_i, \sigma_i}(s)\Bigr).$$

Why does the uniform average over $S$ produce an **exact** formula with **zero** additive slack for every $(n, m, k_1, \dots, k_m)$?

1. **Two-level symmetry of $K_3$-cuts.** Every bipartition of $K_3$ has class sizes either $(3, 0)$ (one state $s = r$) or $(2, 1)$ (three states $s \ne r$), with internal edge counts $T(3)+T(0) = 3$ and $T(2)+T(1) = 1$. Hence the all-negative signing `Z` on a $K_k$-page, gauge-shifted on $\{1,2\}$ by $r \in S$, achieves the two-valued lower bound
   $$p_k(Z, r, s) \ge h(k+3) - \begin{cases} 3, & s = r, \\ 1, & s \ne r, \end{cases}$$
   whose sum across $s \in S$ is $w(k) = 4 h(k+3) - 6$.
2. **Sharp single-page upper bound (`small` + `more` $\Rightarrow$ `step`).** Adding one vertex to any signed clique increases the optimal negative-edge count by at most $\lfloor (\text{size})/2 \rfloor$ (`more`). Exhaustive check on $k \in \{1, 2\}$ (`small`: `tot (p 1) = 3`, `tot (p 2) ≤ 10`) then propagates inductively by `H (t+1) = H t + t/2` to `tot (p k f r) ≤ 4 h(k+3) - 6` for **every** page signing $f$, matching the shifted all-negative profile identically.
3. **Zero-slack residue cancellation (`heavy` + `sharp`).** Four thick pages shifted across $(A, B, C, D)$ add the flat constant $\sum_{j=1}^4 h(k_j+3) - 6$ to every state. Remaining $m \bmod 4 \in \{0, 1, 2, 3\}$ thick pages pair with the unbalanced (`[3,1,1,1]`) or balanced (`[0,2,2,2]`) base triangle to concentrate the entire surplus $W \bmod 4 \in \{0, 2\}$ onto state $A$ (`need`), after which $K_1$-pages (`[0,1,1,1]`) fill every residue mod $4$ with zero slack.
4. **Why the all-negative signing loses unboundedly.** Without rotating the page gauge shifts $r$, every page places its deficit $3$ on the **same** state $s = A$, leaving $s \ne A$ strictly overloaded; for $K_3 \vee m K_2$, $\ell(G, -) = m + 3$ (slope $1$), whereas rotating shifts hits $\lfloor (6 + 10m)/4 \rfloor$ (slope $5/2$).

## 2. Remaining Boundary Wall: Higher-Order Clique Spines $K_r$ ($r \ge 4$)

Replace the triangle spine $K_3$ by $K_r$ ($r \ge 4$), where $S = \mathbb{F}_2^{r-1}$ has $2^{r-1}$ switching states. Already at $r = 4$ ($|S| = 8$), the two-level symmetry of $K_3$ breaks: bipartitions of $K_4$ split into **three** orbit types — $(4, 0)$ (1 state, $6$ edges), $(3, 1)$ (4 states, $3$ edges), and $(2, 2)$ (3 states, $2$ edges). For the all-negative $K_4$ itself, the switching profile is $(6, 3, 3, 2, 3, 2, 2, 3)$ with sum $24$, so uniform averaging gives $\lfloor 24/8 \rfloor = 3 > 2 = F(K_4)$ — an immediate strict gap already at $n = m = 0$. Similarly, a $K_1$-page over $K_4$ has all-negative profile $(0, 1, 1, 2, 1, 2, 2, 1)$ (sum $10$, max sum over all signings $= 10$), which is three-valued rather than two-valued.

Thus over $K_4$, uniform averaging yields the asymptotic upper bound $F(K_4 \vee n K_1) \le \lfloor (24 + 10n)/8 \rfloor = \frac{5}{4} n + O(1)$, and cyclic blocks of $8$ shifted all-negative pages match the slope $\frac{5}{4}$, **but** finite-residue exactness fails at small $n$ and the sharp non-uniform LP dual over $\Delta(\mathbb{F}_2^{r-1})$ vs. exact finite threshold $n_0(r)$ remains open.

## 3. Escalation Tag

`LPI174_ESCALATE: YES`
**1-Equation Wall:** For $K_r$-spine clique books $G = K_r \vee (n K_1 \sqcup \bigsqcup_{i=1}^m K_{k_i})$ at $r = 4$ ($|S| = 8$, three partition levels $(4,0),(3,1),(2,2)$), does the uniform-average bound $F(G) \le \lfloor (24 + 10n + \sum_i w_4(k_i))/8 \rfloor$ become exact for all sufficiently large page counts (with an explicit finite defect set near $n = m = 0$), or does a non-uniform probability measure on $\mathbb{F}_2^3$ strictly lower the leading slope for some page-size tuple $(k_i)$?
