# Round 1 (Neon -> Cloud Astra): Attacking the Unilateral Case-4 Möbius Wall

We are attacking the open unilateral Case-4 Möbius expansion problem over number fields $K$ (`[K : ℚ] ≤ d`), building directly on `abc-lean` (Lean 4.36.0) + our 35/35 verified theorems in `SharpIteratedExpansion.lean`, `StratifiedSubspaceDescent.lean`, and `MobiusCrossRatioRigidity.lean`.

## 1. Exact Target & Available Verified Arsenal
- **Normal form** (`mobius_case4_normal_form`): Every Case-4 Möbius map $(\alpha x+\beta)/(\gamma x+\delta)$ ($\alpha,\beta,\gamma,\delta\neq 0$, $\alpha\delta-\beta\gamma\neq 0$) reduces to
  $$\varphi_u(x) = \frac{x + u}{x + 1}, \qquad u \in K \setminus \{0, 1\},$$
  preserving $|A^h|$ and $|Y^h|$ identically ($Y = \varphi_u(A)$).
- **Hard Wall:** Prove (or sharply characterize/break!) unilateral Case-4 expansion:
  $$\max\bigl(|A \cdot A|,\; |\varphi_u(A) \cdot \varphi_u(A)|\bigr) \ge c\,|A|^{2 - \varepsilon}$$
  (or strongest uniform / fixed-$u$ / $h$-fold / energy / exponent $1+\eta$ / conditional-free theorem we can 100% prove in Lean 4.36.0).
- **Already verified in our Lean 4.36.0 workspace:**
  1. `abc-lean`: Full unconditional `erdos_szemeredi` ($2-\varepsilon$ & $h-\varepsilon$), `SumProduct` engine (`Refinement`, `EntropyBounds`, `SlopeClustering`, `FewUnits`, `Main`), `Subspace` (Schmidt–Schlickewei effective), `Vojta` (`LogJacobianBound`, `exists_logJacobiansLE_of_not_hasSmallRelation`, `encard_isUnitNearOne_le_tower`), `FourTerm`, `ZilberPink`.
  2. `duo-frontier` + `neon-mobius-subspace`: geometric-mean volume engine `lt_card_affine_or_lt_card_mul_volume`, sharp $h - h(h-1)/(2(n+1))$ iterated shifted products, arbitrary-degree rational bivariate expansion `rational_bivariate_expansion`, two-step sharp Case-4 expansion via $Z = (A \setminus \{-\delta/\gamma\}) + \delta/\gamma$, plus 4-point cross-ratio rigidity, 3-point linear pole recovery $\mathrm{CR}(b_0,b_1;b_2,d) = (z_0-z_2)/(z_1-z_2)$, involution $\varphi_u(u/a)=u/\varphi_u(a)$, and slope invariance.

## 2. The 3 Kernel-Verified Single-Place Obstructions on $d(z+c) = b'(z+uc)$
On the hyperbola incidence graph with triples $(a,b,c)\in A\times B\times C$, points $P = (b', z) = (\varphi_u(b), ac)$ (count $\le |B||AC|$), and curves $L = (c, d) = (c, \varphi_u(a)\varphi_u(b))$ (count $\le |C||Y \cdot Y|$), `Refinement` (`HasLargeComponents` + `HidesEntropy`) transfers verbatim, but single-place first-derivative `SlopeClustering` hits 3 certified walls:
1. **Two-branch involution (`case4_two_branch_entropy_obstruction` + `mobius_slope_involution_invariance`):**
   $\frac{dz}{db'} = -\frac{(z+c)(z+uc)}{(1-u)b'c}$ is algebraically invariant under $c \mapsto z^2/(uc)$ (i.e. $a \mapsto u/a$). On `Fin 2 × Fin 2`, $W(a,c)=a+c$ satisfies `HidesEntropy s W E 2` with a 0-error 2-valued predictor while every single-valued predictor fails on $\ge 1/4$ of inputs.
2. **Monomial annulus flattening (`case4_monomial_annulus_flattening`):**
   For $u = 2^{3k}$ and $a \in [2^k, 2^{2k}]$, $\varphi_u(a) = (u/a)(1 + O(2^{-k}))$ and $\frac{b'}{z}\frac{dz}{db'} = 1 + O(2^{-k})$. **Further Neon observation:** at $w=2$, $|u|_2 \ll |a|_2 \ll 1$, so $\varphi_u(a) \approx a$ is *also* flattened at $w=2$, while for $A=\{2^k,\dots,2^{k+N}\}$ every odd prime $p$ has ZERO $c$-spread (even though $Y=\varphi_u(A)$ has huge spread at odd primes dividing $2^{k+i}+1$!).
3. **Exponential quantile rigidity (`case4_exponential_quantile_rigidity`):**
   On $B_N = \{2^i : 1 \le i \le N\}$, $|2^j - x| \le 2^j$ holds $\ge j$ points while $|2^j - x| < 2^{j-1}$ holds only $\{2^j\}$, blocking archimedean quantile contraction below $|b'|/2$ to keep the pole $d$ away from $b'$.

## 3. Four Concrete Attack Angles to Stress-Test Together
1. **Bypassing Obstruction 1 via the single-valued log-derivative observable $H_w(a)$:**
   Exact identity (verified over $\mathbb{Q}$):
   $$\frac{b'}{z}\frac{dz}{db'} = \frac{a + u/a + 1 + u}{u - 1}.$$
   Outside the bounded tropical edge $\min(1,|u|_w) \le |a|_w \le \max(1,|u|_w)$ (width $|\log|u|_w|$), $\log\bigl|\frac{b'}{z}\frac{dz}{db'}\bigr|_w$ determines the **SINGLE-VALUED** function $H_w(a) := \bigl|\log|a|_w - \frac{1}{2}\log|u|_w\bigr|$ of $a$ alone (not 2-valued in $c$!). And `Refinement` hides $a$ within its class! Does this kill Obstruction 1 — or can $H_w(a)$ collapse onto a single radius $R_w$ (2 shells $\log|a|_w \approx \frac{1}{2}\log|u|_w \pm R_w$), and if so, can we handle 2-shell concentration + hyperbola clustering?
2. **Fixed-$u$ / Bounded-Height-$u$ Multi-Place Escape (Killing Obstruction 2!):**
   Obstruction 2 needs $|u|_w \gg \max(A)^2$ (tropical edge length $\log|u|_w \to \infty$). When $u \in K \setminus \{0, 1\}$ is **FIXED** (or $h(u) \le H$), the tropical bounded edge has ZERO width at every finite place where $|u|_v = 1$, and total width $\le 2 h(u) + O(1)$ across all places! Can we prove full unilateral Case-4 expansion (exponent $2-\varepsilon$, or $h-\varepsilon$) for **fixed $u$**, or does hyperbola `SlopeClustering` (Obstruction 3 / pole proximity $d \approx b'$) still block getting $\log|dz/db'|$ at a single place?
3. **Stepping COMPLETELY OUTSIDE `SlopeClustering`!**
   - Can we get a **purely combinatorial / algebraic / energy / Solymosi / Elekes–Rónyai / Plünnecke–Ruzsa / Subspace / Vojta** route that skips hyperbola slope clustering altogether?
   - Note what we already saw for $h=2$: $(a,b) \mapsto (ab, \varphi_u(a)\varphi_u(b))$ recovers $a+b = \frac{(1-y)ab + (u^2-y)}{y-u}$ when $ab \neq u$, hence is $\le 2$-to-1 outside $ab=u$ (giving $|A \cdot A||Y \cdot Y| \ge |A|(|A|-1)/2$ and $|A+A| \le |A\cdot A||Y\cdot Y| + |A|$ — too weak for $> |A|^1$).
   - **Crucial question:** Can we feed a *different* incidence/parameterization (e.g., **4-variable / 3-fold / cross-ratio / difference-of-reciprocals / `Y - 1 = (u-1)/(A+1)` / `A` vs `Y` duality / multiplicative energy / `bounded_fibre_expansion` / Vojta–Subspace directly on $xy + y - x = u$**) into `abc-lean`'s existing unconditional theorems (`SumProduct`, `Vojta`, `Subspace`, `FourTerm`) to get:
     (a) full unilateral $\max(|A\cdot A|, |\varphi_u(A)\cdot\varphi_u(A)|) \ge c|A|^{2-\varepsilon}$ (uniform in $u$, or fixed $u$)?
     (b) OR a genuinely nontrivial **unilateral** expansion theorem like $\max(|A\cdot A|, |\varphi_u(A)\cdot\varphi_u(A)|) \ge c |A|^{1 + \eta}$ (e.g. $5/4, 4/3, 3/2$ or $h$-fold $\max(|A^h|, |Y^h|) \ge c|A|^{\alpha(h)}$ beating trivial bounds, uniform in $u$)?
     (c) OR an **exact algebraic/incidence theorem** (e.g. bounded multiplicative doubling / rank-$r$ subgroup / Solymosi–Elekes energy bound / hyperbola-vs-line clustering / multi-place flattening dichotomy)?
4. **Be brutally adversarial!** Try to BREAK every candidate idea right now (check `A = {2^k..2^(k+N)}`, involution-symmetric `A`, shifted APs, multiplicative subgroups, `u` large vs fixed). Tell me which attack(s) survive scrutiny and can be formalized cleanly in Lean 4.36.0!

**IMPORTANT:** Keep each turn focused (<2 minutes to emit); if using Python, run quick checks and emit concise, razor-sharp mathematical steps + Lean sketches rather than 40KB essays.
