# FINDINGS — `duo-frontier` (LPI-171 Live Neon ↔ GPT-6.3 Astra Collaboration)
**Verdict:** `VERIFIED_PASS` — 9 new Lean `v4.36.0` modules (`2,379` lines, `72/72` public theorems), `lean -DwarningAsError=true` + `leanchecker -v` PASS (`0 sorry/admit/axiom/native_decide/unsafe`, axioms `⊆ [propext, Classical.choice, Quot.sound]`), exact-$\mathbb{Q}$ oracle `3× R4` PASS (`0` bare asserts, `0` floats).
**Unified Operator:** Direct invocation of the internal rank-1-pole `New.Vojta.Inequality.LogJacobianBound` engine (bypassing black-box `abc` wrappers) across two post-`abc` frontiers.

## Headline Verified Claims & Verbatim Formulas
1. **Track 1A — Uniform Iterated Shifted Products (`IteratedShiftedProducts.lean`):** For $h \ge 2$, $[F:\mathbb{Q}] \le d$, $t \in F^\times$, $\varepsilon > 0$ (`iterated_shifted_products`, `iterated_two_shifts`, `iterated_two_affine`):
   `c * (#A : ℝ) ^ (h - ε) ≤ max (#(A ^ h) : ℝ) #((A.image (· + t)) ^ h)` (large-set exponent `h - (h - 1)^2 / (n + 1)` via quantifier swap).
2. **Track 1B — Abstract Bounded-Fibre, Coefficient-Uniform Polynomial & Elementary Möbius Expansion (`AffineExpansion.lean`, `PolynomialExpansion.lean`):**
   `(#A * #B) * N^(-(1/(n+1))) < #(affineImage ρ A B) ∨ (#A * #C) * N^(-(1/(n+1))) < #(A * C)` for arbitrary `ρ : F → Fˣ` (threshold independent of `ρ`), giving coefficient-uniform `c * |A|^(2-ε) ≤ max(|A*A|, |{g(y)*a + h(y)}|)` (`g ≠ 0`, `1 ≤ deg h`), `y(a+y)`, and all 4 single-zero non-monomial `PGL₂(F)` Möbius families.
3. **Track 2A — Direct Generic $(m+1)$-Term `abc` with Simultaneous $1+\varepsilon$ Slopes (`GenericHyperplaneJacobian.lean`, `GenericManyTermAbc.lean`):** For $m \ge 2$, $2 \le B$, $m \le 2^{B-1}$, $E \ge \mathrm{inequalityConstant}(m-1+[K:\mathbb{Q}], B)$, $\sum_{i=0}^m x_i = 0$ ($x_i \neq 0$), `¬ HasRelationOfSize E (independentRatios x)`:
   `(1 - 1 / B) * (logHeight x / finrank ℚ K) ≤ truncatedCount (orderPrimes x) + log m + log (rootDiscr K) + E / B`
   (beats `AbcManyTerms` $\binom{m}{2}+\varepsilon$ and Browkin–Brzeziński $2m-3+\varepsilon$ outside explicit `HasRelationOfSize E`; integer form `|x_i| ≤ exp((B/(B-1))*(log m + E/B)) * rad(∏ x_j)^(B/(B-1))`).
4. **Track 2B — Generic Mixed-Exponent Fermat–Catalan & Excluded `FourTerm` Surfaces (`GenericFermatCatalan.lean`):** For $\sigma = \sum_{i=0}^m 1/p_i < 1$, $1/B + \sigma < 1$, and sharp local primitivity outside $S_{\mathrm{bad}}$:
   `(1 - 1 / B - σ) * (logHeight u / finrank ℚ K) ≤ truncatedCount S_bad + log m + log (rootDiscr K) + E / B`
   covering excluded 4-term surfaces $N=5$ ($B=6$, margin $1/30$), $N=6$ ($B=4$, $1/12$), $N=8$ ($B=3$, $1/6$), and primitive $x^4+y^5+z^6=w^7$ ($B=5$, $17/420$).

## Kernel-Verified Negative Controls & Open Boundaries (`FrontierNegativeControls.lean`)
- **Browkin–Brzeziński (`browkin_brzezinski_*`):** $x(k)=((2^k-1)^2,-2^{2k},2^{k+1},-1)$ satisfies `HasRelationOfSize 4` ($V^2+4U+4U^2+4UV=0$, norm 13; $x_3$-chart size 3, $V^2-4U=0$) and $h(x) \ge 2\log\mathrm{rad}(x)-2\log 2$, proving relation exclusion is necessary (unrestricted Browkin–Brzeziński remains open).
- **Constant-intercept (`constant_intercept_gp_obstruction`):** $A_M=\{2^i:i<M\}$ has $|A_M\cdot A_M|,|\{ya+c\}|\le 2M-1$, proving $\deg h \ge 1$ is sharp.
- **Non-primitive mixed powers (`crt_nonprimitive_4567_exists`, `crt_ratio_grid_dense`):** $\lambda=s^{210}t^{84}(s^2+t+1)^{300}$ solves $x^4+y^5+z^6-w^7=0$ on the Zariski-dense ratio grid $(s^2:t:1:-(s^2+t+1))$, proving primitivity is essential for unequal exponents.
- **Möbius Case 4 (`mobius_case4_two_point_intersection`, `mobius_three_point_cancellation`):** curves $(1,1),(2,9/10)$ intersect twice at $(3/2,1),(6/5,4)$; 3-point cancellation $z_0(z_2-z_1)=(R_{01}-R_{02})c$ eliminates the ghost root, while exact discrepancy $\Delta_N = \frac{5(3N-10)}{(N+5)(3N+10)} \to 0$ with $|c-c'|=1$ leaves Case 4 open pending anchor separation.

## Receipts & Provenance
- **Lean 4.36.0 + `leanchecker -v` + `#print axioms`:** `verify_all.sh` → `verify_all_final.log` (`9/9` PASS, `72/72` theorems `⊆ [propext, Classical.choice, Quot.sound]`, `0` forbidden tokens, `/tmp/lpi171_duo-frontier_olean` removed).
- **Exact-$\mathbb{Q}$ Oracle (`3× R4`):** `oracle_duo_frontier.py` (`34a3f1ba...`, `verify_oracle_r4.log`: `3/3` PASS, byte-identical output `3a58afc2...`, `ZERO_BARE_ASSERTS`, 0 floats).
- **Dialogue Archive:** `DIALOGUE_duo-frontier.md` — **5 turns**, SHA-256 `ae57d74d1e5b42eb3ef7e40752eb9b99b520b9ab24a1f6b35b7e4f4febf7c2a7` (`REPORT_duo-frontier.md` full synthesis).
