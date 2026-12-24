ALETHEIA-SCOPE: pure-lean

# Pure Mathematics Lean 4 Formalization: Scaled-Deficit Credit-Safe Minimax, Multiplicative Total-Variation Coupling Stability, and Block Schur Complement Floors

You are formalizing a **100% pure mathematics** zero-Mathlib Lean 4 library (finite discrete online budget/renewal games, finite probability distributions under multiplicative weight perturbation, and rational block Schur complements & skew-symmetric linear recurrences).

## Pure-Math Source Reference (Extract ONLY the Pure Mathematical Theorems & Exact-Q Verifier Equations)
Read the pure-math sections (especially Section on Pure-Math Lean 4 Blueprint + `verify_spec_splice_exact.py`) in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike10_spec_splice/SPEC_SPLICE_THEORY_AND_WHY_PEEL.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike10_spec_splice/verify_spec_splice_exact.py`
- For exact coding style & conventions of the parent repo, also inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike7_deficit_credit_lean/SUMMARY_STRIKE7.md` (which shipped `studies/deficit_credit_minimax/` in PR #23 of `Foundation-0/quotient-lp-bounds`).

**IMPORTANT:** Translate every statement into clean, self-contained **pure mathematics** (finite discrete distributions, nonnegative vectors, positive-definite/semidefinite matrices, discrete online budget automata, and linear recurrences). Do NOT use applied-systems jargon in file names, docstrings, or README.

## Five Theorem Groups to Formalize (Pure Lean 4.36.0/4.37.1, ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, std-3 axioms ONLY)

1. **Module 1: `MultiWidthCredit.lean` — Unconditional Causal Minimax Floor via Credit-Safe Action Envelope (Parametric Extension of `studies/deficit_credit_minimax`)**
   - Parametric discrete online game with step cost $E \ge 0$, per-unit action weight $A > 0$, unit gain $q > 0$, action set $k \in \{k_{\min}, \dots, K_{\max}\}$ ($k_{\min} \ge 1$), reset/cooldown length $R \ge 1$, debt ceiling $D \ge 1$, and realized outcome $a \in \{0, \dots, k\}$.
   - Scaled deficit update: $d' = \max(0, d + E + A k - q a)$ when $d < D$, transitioning to cooldown of $R$ safe rounds (each incurring gain $q$ and cost $0$) if $d + E + A k - q a \ge D$, returning at level $e = D - 1$.
   - **Credit-Safe Envelope Policy:** $K_{\text{safe}}(d) = \min(K_{\max}, k_{\min} + \lfloor(D - 1 - d)/A\rfloor)$ (with $K_{\text{safe}}(d) = k_{\min}$ if $D - 1 < d$).
   - **Prove:**
     - **Theorem 1a (Unconditional Floor Attainment):** Under $K_{\text{safe}}(d)$ with re-entry $e = D - 1$, EVERY finite trajectory (and every simple cycle in the finite automaton) satisfies competitive ratio $\le 1 + \frac{E + A k_{\min}}{q(R + 1)}$ **UNCONDITIONALLY for ALL** $(E, A, q, R, D, k_{\min}, K_{\max})$ with $A > 0, q > 0, R \ge 1, D \ge 1, k_{\min} \ge 1$! (No side condition $F(R+1) \le q(R+1) + 2P$ needed!)
     - **Theorem 1b (Universal Infinite-State Causal Lower Bound):** Every deterministic causal policy choosing $k_t \ge k_{\min}$ when active and paying $R$ cooldown rounds after hitting the debt bound has worst-case competitive ratio $\ge 1 + \frac{E + A k_{\min}}{q(R + 1)}$.
     - **Theorem 1c (Sharpness / Strict Separation Witnesses):** Exact rational witnesses separating static action (`2`), streak-reset (`8/5`), AIMD (`5/4`), flat deficit (`10/9`), `+1` envelope breach (`23/22`), and `K_safe` (`37/36`), plus the exact regime (`41/36`) where single-width fixed-action deficit strictly fails the floor while `K_safe` attains it!

2. **Module 2: `CouplingTVBound.lean` — Tight Multiplicative-Weight Total-Variation Bound & Exact Maximal Coupling**
   - Let $w, \tilde{w} : \mathrm{Fin}\, n \to \mathbb{Q}$ satisfy $w_i > 0$, $\tilde{w}_i > 0$, and multiplicative perturbation $r^{-1} w_i \le \tilde{w}_i \le r w_i$ for rational $r \ge 1$.
   - Let $q_i = w_i / \sum_j w_j$ and $\tilde{q}_i = \tilde{w}_i / \sum_j \tilde{w}_j$.
   - **Prove:**
     - **Theorem 2a (Exact Algebraic Core):** For every rational $p \in [0, 1]$ and $r \ge 1$, the elementary square identity $((r+1)p - 1)^2 \ge 0$ implies $\frac{r p}{r p + (1 - p)} - p \le \frac{r - 1}{r + 1}$, with equality iff $p = \frac{1}{r + 1}$!
     - **Theorem 2b (General $n$-Element Tight Total-Variation Theorem):** For ALL $n \ge 1$ and ALL positive weight vectors $w, \tilde{w}$ with $r^{-1} w_i \le \tilde{w}_i \le r w_i$:
       $$\operatorname{TV}(q, \tilde{q}) := \frac{1}{2} \sum_{i=1}^n |q_i - \tilde{q}_i| \le \frac{r - 1}{r + 1}.$$
       (HINT: Partition indices into $S = \{i : \tilde{q}_i \ge q_i\}$ and $S^c$, let $P = \sum_{i \in S} q_i \in [0, 1]$, show $\sum_{i \in S} \tilde{q}_i \le \frac{r^2 P}{r^2 P + (1 - P)}$? WAIT — CHECK THE EXPONENT! If $r^{-1} w_i \le \tilde{w}_i \le r w_i$ on BOTH $S$ and $S^c$, then the ratio $\tilde{w}_i / \tilde{w}_j$ can change by $r^2$, giving $\frac{r^2 - 1}{r^2 + 1}$ UNLESS the hypothesis is $w_i \le \tilde{w}_i \le r w_i$ (one-sided ratio $r$, which corresponds to $\tilde{z}_i \in [z_i - \varepsilon/2, z_i + \varepsilon/2]$ with $r = e^\varepsilon$, giving $\frac{r-1}{r+1} = \tanh(\varepsilon/2)$)! **AUDIT THIS CAREFULLY!** Check whether the exact bound under $r^{-1} w_i \le \tilde{w}_i \le r w_i$ is $\frac{r^2 - 1}{r^2 + 1} = \tanh(\varepsilon)$ while under $1 \le \tilde{w}_i / w_i \le r$ (equivalently max-ratio $\max_i(\tilde{w}_i/w_i) / \min_j(\tilde{w}_j/w_j) \le r$) it is $\frac{r - 1}{r + 1} = \tanh(\varepsilon/2)$!! Prove BOTH exact sharp theorems and give the exact equality witness!)
     - **Theorem 2c (Exact Maximal Coupling Identity):** For any two finite probability distributions $p, q$ on $\mathrm{Fin}\, n$ with $p_i > 0$, define $\alpha_i = \min(1, q_i / p_i)$ and $Z = \sum_i \max(0, q_i - p_i)$. Prove that if $Z = 0$ then $p = q$, and if $Z > 0$ then $p_i \alpha_i + (1 - \sum_j p_j \alpha_j) \frac{\max(0, q_i - p_i)}{Z} = q_i$ for every $i$, AND prove the exact argmax margin-stability theorem: if $u_a - u_j > 2\varepsilon$ for all $j \ne a$ and $|\tilde{u}_i - u_i| \le \varepsilon$ for all $i$, then $\tilde{u}_a > \tilde{u}_j$ for all $j \ne a$!

3. **Module 3: `RenewalUnimodality.lean` — Exact Discrete Geometric Renewal Speedup & Ratio-of-Expectations Theorem**
   - For rational $p \in (0, 1)$, positive base cost $c_0 > 0$, marginal cost $c_1 > 0$, overhead $\eta \ge 0$, define the geometric renewal gain $N(k) = \frac{1 - p^{k+1}}{1 - p}$ and cost $C(k) = c_0 + \eta + c_1 k$ (for $k \ge 1$) and $C(0) = c_0$.
   - Prove the exact first-difference identity, strict unimodality / convexity of the break-even threshold, the exact discontinuous $0 \to k^* \ge 2$ jump witness when $\eta > 0$ ($S_1 = 64/65 < 1 < S_2 = 28/25$), and the exact Ratio-of-Expectations identity $\mathbb{E}[A_k] / \mathbb{E}[\min(k, A_k + 1)] = p$ vs biased expectation of ratios (`39/64 < 3/4`).

4. **Module 4: `SchurBlock.lean` — Exact Rational Matrix Pythagorean Decomposition & Nested Schur Monotonicity**
   - Prove for rational matrices of arbitrary finite dimensions $m, n$ over $\mathbb{Q}$:
     - Matrix Pythagorean / Orthogonal Projection identity: if $W^* G_{AA} = G_{BA}$ and $G_{AA}^\top = G_{AA}$, then for EVERY $W$:
       $$E(W) := G_{BB} - W G_{AB} - G_{BA} W^\top + W G_{AA} W^\top = (G_{BB} - W^* G_{AB}) + (W - W^*) G_{AA} (W - W^*)^\top$$
       and for every PSD metric $M \succeq 0$ (expressed via $M = L^\top L$) and PSD $G_{AA} = R^\top R$, $\operatorname{tr}(M E(W)) \ge \operatorname{tr}(M S_{B|A})$ with equality iff $L (W - W^*) R^\top = 0$!
     - Nested Schur monotonicity identity $S_{C|A} - S_{C|(A,B)} = S_{CB|A} S_{B|A}^{-1} S_{BC|A} \succeq 0$ (exact $2\times 2$ / general block algebraic identity + exact witnesses `358/27`, `269/135`) and the exact metric-$M$ separation witness (`2 < 3 < 11 < 87`).

5. **Module 5: `SkewSymRollout.lean` — Exact Skew vs Dissipative Linear Recurrence Sensitivity**
   - Prove exact norm identities for discrete linear steps $I + h K$ (skew $K^\top = -K$: $\|(I+hK)v\|^2 = \|v\|^2 + h^2 \|Kv\|^2$, strictly norm-expanding!), Cayley step $(I - \frac{h}{2}K)^{-1}(I + \frac{h}{2}K)$ (exact isometry $\|(I+\frac{h}{2}K)v\|^2 = \|(I-\frac{h}{2}K)v\|^2$), zero diagonal projection ($K_{ii} = 0 \implies \operatorname{tr}(D K) = 0$ for every diagonal $D$), and the exact rational `625:1` / `5x` rollout sensitivity witnesses!

## Target Repo, Hygiene, Verification & PR Delivery
1. Clone `Foundation-0/quotient-lp-bounds` into `/tmp/wt_strike10_credit_coupling` off `origin/main` (branch `feat/scaled-credit-tv-coupling`, completely independent of PRs #19-#23!).
2. Place all files cleanly under `studies/scaled_credit_and_coupling/` (`lakefile.lean`, `lean-toolchain`, `ScaledCreditCoupling.lean`, 5+ submodules, `Audit.lean`, `README.md`, `SHA256SUMS`).
3. Wrap ALL `lake build` and `lake env leanchecker --fresh ScaledCreditCoupling` commands in `flock /tmp/aletheia_lean_build.lock ...`!
4. Run negative planted-fault audit (confirm planted `sorry`, `axiom`, `native_decide` are rejected!).
5. Enforce strict `apros` plain-English first-principles `README.md`: **ZERO** em dashes (`—`), **ZERO** internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Strike *`, `Round *`, `Opus`, `Neon`, `Astra`), **ZERO** `/home/<user>` paths, **ZERO** ML/RL/LLM jargon, **ZERO** secrets.
6. Push branch & open PR on `Foundation-0/quotient-lp-bounds` (verify `OPEN` + `MERGEABLE`), clean up `/tmp/wt_strike10_credit_coupling`, and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike10_spec_splice/lean_opus/SUMMARY_STRIKE10_LEAN.md` (`<= 30` lines: PR URL, commit SHA, theorem count, `leanchecker --fresh RC=0`, any corrections found—especially Theorem 2b's exact $r$ vs $r^2$ bound!—and SHA-256 manifest).
