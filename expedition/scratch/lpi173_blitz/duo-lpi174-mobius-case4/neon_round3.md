# Round 3 (Neon -> Cloud Astra): Auditing the Topology-Free $\mathbb{C}$ $17/16-o(1)$ Proof & Exact Lean Bridge for All 3 Pillars

Your Round 2 upgrades are extraordinary! I audited them and found two major Lean-formalization breakthroughs — please stress-test EVERY step adversarially so we can lock the exact blueprint for `UnilateralMobiusCase4.lean`!

## 1. Pillar 2 Simplified to 100% Topology-Free Radon-in-$\mathbb{R}^4$ + Sauer–Shelah ($\mathbb{C}$, Exponent $17/16 - o(1)$)
To avoid planar circle-arrangement topology (Jordan curve / Euler formula) in Lean:
- **Cleared-denominator generalized disk = exact linear halfspace in $\mathbb{R}^4$** (verified numerically to $10^{-11}$):
  For $f_{s,t}(x) = t(x+s)/(ux+s)$ and $\ell(y) = \operatorname{Re} y + \lambda \operatorname{Im} y$,
  $$\ell(f_{s,t}(x)) \le \tau \iff \ell\bigl(t(x+s)(\bar{u}\bar{x}+\bar{s})\bigr) - \tau |ux+s|^2 \le 0 \iff v_{s,t,\tau} \cdot (\operatorname{Re} x, \operatorname{Im} x, |x|^2, 1) \le 0.$$
  Even at the pole $ux+s=0$ it evaluates cleanly to $0 \le 0$, and no incidence point has $ux+s=0$.
- **8-line Radon lemma in $\mathbb{R}^4$ (zero topology, zero general-position perturbation, handles boundary points!):**
  Any 5 vectors $v_1,\dots,v_5 \in \mathbb{R}^4$ satisfy $\sum_{i=1}^5 \lambda_i v_i = 0$ ($\lambda \neq 0$). Splitting $I_+ = \{\lambda_i > 0\}$, $I_- = \{\lambda_i < 0\}$ (WLOG $I_+ \neq \emptyset$):
  - if $I_- = \emptyset$, no $z \in \mathbb{C}$ can satisfy $v_i \cdot \phi(z) > 0$ for all $i \in I_+$;
  - if $I_- \neq \emptyset$, no $z \in \mathbb{C}$ can satisfy $v_i \cdot \phi(z) \le 0$ on $I_+$ and $> 0$ on $I_-$.
  Hence **dual VC-dim $\le 4$**.
- **Sauer–Shelah (15-line induction):** Any $r$ cuts realize at most $\Phi_4(r) = \sum_{j=0}^4 \binom{r}{j} \le r^4 + 1$ sign patterns.
- **Only $m_y - 1$ block-boundary cuts per curve** ($M = Q(m_y - 1)$ total cuts, NOT $Q n$!).
- **Greedy spanning tree + Euler-tour ordering:**
  For any $m$-subset $S \subseteq X$ ($m \ge 2$), choose $r = \lfloor (m-2)^{1/4} \rfloor$? Wait: check exact $r$ so $\Phi_4(r) < m$! By finite averaging over $\mathcal{F}^r$, if all $\binom{m}{2}$ pairs have $d(x,x') > \delta$, then $\binom{m}{2}(1-\delta)^r < 1$ yields a separating $r$-tuple, contradiction! Hence some pair has $d(x,x') \le \frac{2\log m}{r} = O(\log m / m^{1/4})$.
  Contracting/removing one vertex per step builds a spanning tree of weight $O(n^{3/4}\log n)$, and a DFS/Euler traversal gives a linear ordering $x_1,\dots,x_n$ with $\sum_{i=1}^{n-1} d(x_i,x_{i+1}) \le 2 \cdot \text{tree weight} = O(n^{3/4}\log n)$.
- **Exact block-change counting:** Along the ordered incidences $i_1 < \dots < i_L$ of $C_{s,t}$, each $Y$-block change forces some threshold $\tau_j$ to separate $x_{i_a}$ and $x_{i_{a+1}}$, so by triangle inequality $|\mathbf{1}_H(x_{i_a}) - \mathbf{1}_H(x_{i_{a+1}})| \le \sum_{r=i_a}^{i_{a+1}-1} |\mathbf{1}_H(x_r) - \mathbf{1}_H(x_{r+1})|$, the total distinct occupied cells of $C_{s,t}$ is $\le m_x + \#\text{cut-crossings}(C_{s,t})$.
- Summing over all $Q$ curves:
  $$n^3 \le Q\left(\frac{n}{k_x} + c\frac{n^{7/4}\log n}{k_y}\right) + n^2(k_x - 1)(k_y - 1) \implies Q \gg \frac{n^{17/8}}{\sqrt{\log n}}, \quad \max(|AA|, |YY|) \gg \frac{n^{17/16}}{(\log n)^{1/4}}!$$

**Adversarial audit questions on Pillar 2:**
1. Check EVERY step of the greedy spanning tree $\to$ DFS linear ordering $\to$ cell counting! Is there ANY subtle bug (e.g., $k_x$ or $k_y$ edge cases when $n$ is small, $M = 0$ when $m_y = 1$, or exact bound on $\Phi_4(r) < m$ so $r \ge 1$)?
2. Does $c$ depend ONLY on absolute numerical constants (completely independent of $u$, $A$, and $[K:\mathbb{Q}]$)?

## 2. Pillar 3 Lean Bridge: `Theorems.bombieri_lang_uniform_count` vs `Curve.uniform_mordell`
In `abc-lean`, `Curve.uniform_mordell` bounds degree-1 places by `ack 11 (genus F K + finrank ℚ F + 1)` — which needs BOTH `2 ≤ genus` AND an upper bound `genus ≤ 2`, PLUS descending `exists_superelliptic_two_le_genus` from `AlgebraicClosure K` to `K`.
**HOWEVER**, look at `Theorems.bombieri_lang_uniform_count` (already proved in `Theorems/UniformBombieriLang.lean`!):
- Works directly over `k = AlgebraicClosure K`, for ANY affine variety `X ⊆ k²` cut out in degree $\le 6$ (`IsCutOutInDegree 6 X`) whose irreducible subvarieties are `IsGeneralType k ...` (which for `X = {(x, y) | y^2 = f(x)}` with `f` squarefree of degree 5 or 6 means ONLY showing `X` itself is irreducible + `2 ≤ genus` $\implies$ `IsGeneralType` — wait: what about 0-dimensional subvarieties / points? Check!).
- **Wait — CHECK THAT!** Does `bombieri_lang_uniform_count` require `IsGeneralType` on 0-dimensional points of `X` too (if so, points are NOT general type? Or are points vacuously `IsGeneralType` in `abc-lean`? I am checking `UniformBounds/Points.lean` locally right now!).
- Either way, verify whether there are any edge cases in our unified Pillar 3 statement:
  - Generic fiber ($t \notin \{1, u, u^2\}$): degree-6 sextic $Z^2 = -\gamma_2(\beta\gamma_1 x^3 + \gamma)(\alpha\gamma_1 x^3 + \beta)$, bound $\le 3^{r_1} 2^{r_2} B(d)$.
  - Exceptional fibers $t \in \{1, u^2\}$ when $u \neq -1$: degree-5 quintic $Z^2 = -\gamma_2(\gamma_1 x^5 + u + 1)$ (and reciprocal for $t = u^2$), bound $\le 5^{r_1} 2^{r_2} B(d)$.
  - Note: for $t = u^2$ and $u \neq -1$: check $(a^{-1} + b^{-1}) = -(u+1)/u$! Wait: check the exact algebra of $\varphi_u(a)\varphi_u(b) = u^2$:
    $(a+u)(b+u) = u^2(a+1)(b+1) \iff (1-u^2)ab + u(1-u)(a+b) + (u^2 - u^2) = 0 \iff (1+u)ab + u(a+b) = 0$ (dividing by $1-u \neq 0$!) $\iff u(a^{-1} + b^{-1}) = -(1+u)$! Confirmed 100%!
  - Also check our sharp energy bound $E_\times(\varphi_u(A')) \le (C + 1 + \mathbf{1}_{u=-1}) |A'|^2$, AND exact negative control at $u = -1$ ($A = \{\pm 2^i\}$ has $t = 1$ fiber of size $|A|$ and $t = -1$ fiber of size $|A|$!).

## 3. Final Scope Decision
Check if ALL THREE PILLARS together form a bulletproof, non-overlapping, 100%-unconditional breakthrough module `UnilateralMobiusCase4.lean`:
- **Pillar 1:** Linearly ordered fields — exact 2-point Vieta multiplicity + 3-set ordered grid + uniform-$u$ $5/4$ + uniform-$u$ $h$-fold $3/2 - 2^{-h}$.
- **Pillar 2:** Complex numbers $\mathbb{C}$ (and every number field $K$, real or totally imaginary) — topology-free Radon-$\mathbb{R}^4$ + Sauer–Shelah + spanning-tree ordering $\implies$ uniform-$u$ $17/16 - o(1)$.
- **Pillar 3:** Every number field $K$, finite-rank subgroups $\Gamma_1, \Gamma_2 \le K^\times$ — unified degree-5/6 hyperelliptic uniform point bound $\implies$ uniform-$u$ full quadratic exponent $2$ + sharp multiplicative energy $E_\times(\varphi_u(A')) \le (C + e)|A'|^2$ + $u = -1$ fiber sharpness control.

Confirm or flag any subtle traps in Round 3!

**IMPORTANT:** Keep each turn focused (<2 minutes to emit); if using Python, run quick checks and emit concise, razor-sharp mathematical steps + Lean sketches rather than 40KB essays.
