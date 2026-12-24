# SOP-27 Why-Peel: Breaking Sub-8.4 (`26879/3200`) to Sub-7.65 (`12233/1600`) & Certifying the Remaining Three-Puncture / $m^2$ Wall

- **LPI174_ESCALATE: YES** (for breaking the remaining $7.50656$ exact Gumbel three-puncture wall and the quadratic $m^2$ `JetElimination` × `WittVanishing.Range` depth-exponent wall; meanwhile, our fast peel **already broke `< 8.0` unconditionally** in Lean 4.36.0 down to **`12233/1600 = 7.645625 < 153/20 < 8`**!).

## Layer-by-Layer Why-Peel of `26879/3200 = 8.3996875`

1. **Layer 1 — Why `26879/3200` sat at `8.3997`:**
   Scaling `count_strict_sub_8_4` by $b A$ ($x_0 = d_0/b$, $x_1 = i_1/b$, $x_2 = i_2/b$, $y = u/b$, $q_s = 2^{-x_0}$, $q_1 = 2^{-x_1}$, $q_2 = 2^{-x_2}$) yields the exact continuous objective
   $$S_{\text{4-series}}(x_0, x_1, x_2) = 2\left[x_0 + 2 x_1 + x_2 - \frac{\gamma}{\log 2} + \frac{2}{\log 2} q_s\big(-\log(1-q_1) - \log(1-q_2)\big)\right],$$
   whose exact global minimum is **$8.397685$** (so `26879/3200` was within `0.002` of that 4-series ceiling).

2. **Layer 2 — Breakthrough Unlocked Right Here (Infinity Deduplication, `8.3997 → 7.6456`):**
   `GibbsBreakthroughAbc.lean` imposed `IsAuxiliary` at both $c = 0$ and $c = 1$, paying the negative-exponent pole series ($e \le -1$, corresponding to $x = \infty$) **twice**. Geometrically, $x = c + u^e w$ with $e < 0$ is the same puncture $\infty \in \mathbb{P}^1$ for every finite centre $c$:
   $$c + u^e w = u^e \bigl(c u^{-e} + w\bigr) \qquad (-e \in \mathbb{N}_{>0}).$$
   Pulling back the cleared pullback $R(u, w)$ at $c = 0$ along the polynomial Witt map $(u, w) \mapsto (u, c u^{-e} + w)$ transfers `HasPoleOrderLE` to `translate c P` with **zero** extra linear conditions (`hasPoleOrderLE_translate_of_neg`, 0 axioms!).
   - This collapses the 4 pole series to the exact 3 punctures $\{0, 1, \infty\}$: `2 * (E(L) + P_+) + P_- < E(U)`.
   - The linear-tail infimum drops from $8.397685$ to **$7.644220$**, optimal margins symmetrise ($q_1 = q_2 = 1/(1+q_s)$), and our Lean 4.36.0 proof certifies **`12233/1600 = 7.645625 < 153/20 < 8`** (linear corollaries `153*n/20 + 120` and `8*n + 100`, `E(42) = 415` saving 178 powers of two over upstream `593` and 33 over `448`) on 100% pure stock upstream `abc-lean`!

3. **Layer 3 — Exact Remaining Bare-Form Wall (for `LPI-174` Neon ↔ Cloud-Astra Ping-Pong):**
   - **Wall Equation 1 (Three-Puncture Gibbs Law, kernel-certified in `gibbs_three_puncture_sharpness_wall`):**
     $$2 L + 2 P_+ + P_- < U + \frac{H_m}{\beta} + \frac{m e^{-\beta U}}{\beta} \implies S_{\text{linear-tail}} \ge 7.644220, \qquad S_{\text{exact-Gumbel}} \ge 7.506560.$$
     Even replacing `tailBound m β c = m exp(-β c)` with the exact limiting Gumbel law $G_m = \sum_{j=1}^m \operatorname{Exp}(j) \stackrel{d}{=} \max_{1 \le k \le m} \operatorname{Exp}(1)$ (exact deficit $E_1(m e^{-\beta c})/\beta$ and exact pole integrals $\operatorname{Ein}(q_s q^e)/(e\beta)$) leaves a hard floor at **$7.506560$** (and $\tau(x) = 1-x$ invariance gives zero further reduction because it halves unknowns and conditions equally).
   - **Wall Equation 2 (Quadratic Depth Exponent in `Abc.FormBounds.threshold`):**
     The leading factor $2$ in $S = 2(j_{\text{eff}}/b)$ arises from `threshold = bound ^ ((2*m + 7) * C * (m + 1))` = $2^{O(m^2 \log \text{bound})}$, coupling `(m + 3)` in `JetElimination.eliminationDegree` with `(m + 1)` in `WittVanishing.Range.InVanishingRange.degree_le`. Breaking below $7.5$ into the `< 6` or `< 4` regime therefore requires multi-round innovation either inside `JetElimination` / `WittVanishing.Range` (reducing $m^2 \to m^{1+\delta}$ or $m$) or a non-independent/higher-dimensional auxiliary polynomial law beyond one-variable two-centre Gibbs counting.

**Escalation Verdict:** `LPI174_ESCALATE: YES` — exact bare-form wall:
`2*L + 2*P_+ + P_- < U + H_m/β + m*exp(-β*U)/β => S_Gumbel >= 7.506560` coupled with `threshold ~ Y^{O(m^2)}` (`eliminationDegree ~ N^{m+3}` × `InVanishingRange.degree_le ~ Y^{O(m+1)}`).
