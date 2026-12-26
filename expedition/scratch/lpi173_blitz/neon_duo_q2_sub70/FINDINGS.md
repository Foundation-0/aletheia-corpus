# Findings — Sub-62.02 Unrestricted / Sub-56.84 Binary Degree-2 Variance–Influence Records & Non-Hilbert Krein Duality

## 1. Headline Mathematical Results

1. **Unrestricted Heterogeneous Finite-Product Variance–Influence Record ($Q_2 < 62.02 < 63 < 69.9411 < 87$):**
   For every finite heterogeneous rational product space $\prod_{i : \operatorname{Fin} d} (\{0,\dots,m_i-1\}, p_i)$ with $m_i > 0$, arbitrary marginals $p_i$ (including zero-mass atoms), and every Efron–Stein degree-$\le 2$ function $f$ with $|f| \le B$ and $\max_i \operatorname{Inf}_i(f) \le M$,
   $$\operatorname{Var}(f)^2 \le \frac{24226084}{390625}\,B^2 M = 62.01877504\,B^2 M < 62.02\,B^2 M.$$
   - Improves on PR `#209` unrestricted ($86.92$) by $> 24.90$.
   - Shatters the $69.9411 = (2\sqrt{3}(1+\sqrt{2}))^2$ simplex-switching Hilbert-cover barrier by $> 7.92$.
   - Beats even PR `#209`'s binary record ($62.2238$) for all unrestricted finite alphabets.
   - Formalised in `Q2Sub63.unrestricted_heterogeneous_q2_sub6202` and `Q2Sub63.unrestricted_heterogeneous_q2_shatters_hilbert_wall`.

2. **Binary Heterogeneous Finite-Product Variance–Influence Record ($Q_2 < 56.837 < 57 < 60 < 63$):**
   When $m_i \le 2$ for every coordinate (arbitrary heterogeneous Bernoulli marginals including $0$ and $1$),
   $$\operatorname{Var}(f)^2 \le \frac{56837}{1000}\,B^2 M = 56.837\,B^2 M < 57\,B^2 M.$$
   - Improves on PR `#209` binary ($62.2238$) by $> 5.38$.
   - Formalised in `Q2Sub63.binary_heterogeneous_q2_sub5684` and `Q2Sub63.binary_heterogeneous_q2_sub57`.

3. **Three Simultaneous Bottleneck Breakthroughs:**
   - **Integrated square-domain switching ($U = 4$ unrestricted):** Replaces pointwise simplex switching ($U = 2(1+\sqrt{2})$) via the integrated Popoviciu–Span inequality `Q2Cert.integrated_popoviciu_span` and product-square coupling `Q2Sub63.section_budget_integrated_4B`.
   - **Directed binary forest owner orientation ($K_{\mathrm{own}} = \frac{3\sqrt{3}}{2}$):** Directs binary pairs along increasing minority atom weight $q_i = \min(p_{i,0}, p_{i,1}) \le 1/2$, uses $(1-q_j)^2 q_i(1-q_i) \le 27/256$ (`Q2Cert.binary_directed_weight_sq_le`), splits the resulting rooted forest by depth parity into two star-forests bounded by $4B$ each (`Q2Sub63.exists_binary_directed_owner_cover`), and proves the $8B$ forest constant is asymptotically sharp via $D$-ary branching trees reaching $72/11 > 6$ at $D = n = 10$ (`Q2Cert.branching_tree_exceeds_six_at_10`).
   - **Breaking the $(L^1, L^2, L^4)$ Hölder ceiling $\alpha = \sqrt{3}$:** Pure-algebra square-root Bellman backward induction (`b = 25/16, k = 144/157, d = 127/250`, `Q2Sub63.shifted_hilbert_bellman_rat`) on $c/t \le 3/250$ coupled with two-square $\theta$-elimination and five strictly positive degree-6 Bernstein intervals on $c/t \ge 3/250$ (`Q2Cert.fourth_moment_regime_rat_bracket`) establishes $(\alpha, \beta) = (1729/1000, 1199/5000)$ (`Q2Sub63.shifted_hilbert_site_1729_1199`).

4. **Non-Hilbert Krein Duality, Super-Heat Curvature, Seven-Witness Metric Hierarchy & Schatten-2/4 Duality:**
   - Exact rational super-heat perfect-square curvature identity (`NonHilbertKreinDuality.lean`): non-negative for every Hilbert signature ($\sigma \ge 0$), strictly negative for every indefinite Krein signature ($\sigma_i > 0, \sigma_j < 0$) and every $p \ge 1$, while midpoint parallelogram flatness (`midDefect = 0`) still holds everywhere.
   - Universal integer hypermetric theorem for cut-cone metrics + minimal five-point integer $\ell_2^2 \setminus \mathrm{CUT}_5$ witness `l2sq5Dist` (`+4` violation at $b = (1, 1, -1, -1, 1)$), completing a seven-witness separation hierarchy (`tripod`, `rect345`, `c4`, `oct`, `l2sq5Dist`, `k23`, `k33`).
   - Universal Schatten-2 / Schatten-4 matrix duality $\frac{1}{n}\|A\|_{S_2}^4 \le \|A\|_{S_4}^4 \le \|A\|_{S_2}^4$ with sharp rank-1, identity, and indefinite null-cone ($I_2$ under $\operatorname{diag}(1,-1)$) witnesses.

5. **Exact Lower-Bound Sharpness Controls:**
   - Degree-1 unbiased dictator attains $C = 1$ (`Q2Sub63.degree1_sharp_one_witness`).
   - Degree-2 2-bit OR attains $C = 9/8$ (`Q2Sub63.degree2_or_nine_eighths_witness`).

## 2. Verification Receipts

- **Lean Toolchain:** Lean `4.36.0` (`leanprover/lean4:v4.36.0`), Pure-`Init` ONLY (zero Mathlib).
- **Build & Replay:** All 3 modules compiled with `-DwarningAsError=true` (exit 0) and passed BOTH `leanchecker -v` and `leanchecker --fresh` (exit 0).
- **Public Theorem Count:** **251** total (`NonHilbertKreinDuality.lean`: 89; `Q2BellmanCertificates.lean`: 53; `Q2Sub63Sub57Record.lean`: 109).
- **Axiom & Forbidden-Token Audit:** `CheckAxioms.lean` audited all 251/251 public theorems -> **0** non-standard axioms (all $\subseteq [\text{propext}, \text{Classical.choice}, \text{Quot.sound}]$; 10 using `[propext, Quot.sound]`, 8 using `[propext]`). Code forbidden-token count (`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`extern`/`partial`): **0**.
- **3× R4 Exact-Rational Python Oracle (`verify_q2_nonhilbert.py`):** Byte-identical `EXACT_ORACLE_PASS` across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`; built-in AST audit `{'assert_nodes': 0, 'float_consts': 0, 'float_calls': 0}`; 5/5 negative controls rejected.
- **Staged Local PR (UNPUSHED):**
  - Path: `/tmp/pr_math0_q2_sub80_nonhilbert`
  - Branch: `feat/q2-variance-record-and-nonhilbert-duality`
  - Commit: `e068cde00712b4b4990b9524c04d21604cdcb839`
  - Author: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`
  - Leak audit (`git diff origin/main`): **0 hits**; `.olean` / `__pycache__`: **0**; `check_freeze.py --base origin/main`: **PASS** (`110` frozen statements unchanged).

## 3. Exact SHA-256 Hashes (Staged PR Study)

| File | SHA-256 |
|---|---|
| `lean/NonHilbertKreinDuality.lean` | `3c1de1d775bb0f39448d80dcf4ac36af7c91954e083810350f0905682a44441a` |
| `lean/Q2BellmanCertificates.lean` | `dea1caaee148e75e44091b053d953be24df5d6ef6b2e1f2bcdd83538fb281493` |
| `lean/Q2Sub63Sub57Record.lean` | `21908a00fc1a047cb1d583d984932733abdc912ed4c4ba6ee393e1758cf57feb` |
| `lean/CheckAxioms.lean` | `5faaf2a3b8f2530ecb5eee22295cb14deaba776337ea5f8a16e64b54e757760e` |
| `verify_q2_nonhilbert.py` | `46dd09f87d6aae4ce4d8644137f44c8808db639ba0743b674755ea2d46d98b08` |
| `README.md` | `f8912a72c0c264d2eea0ef4be6206db48e49d209288c1213b34291e4f55c21b5` |
| `BOTTLENECK_ANALYSIS.md` | `da4e2f74b2135dd9dc1ad8e987a5e2fe9e2fc59559b83293049a5453a8fd0a11` |
| `HEADLINER_ENTRY.json` | `d2596dd38a7db8f690228e22f38caae68cbf9726d722027957b7e3d41241d8c3` |
