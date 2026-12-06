# Immutable Preregistration: `EXP-MATH2STAT-WSP-V1`
## Exact Mathematical-Operator $\leftrightarrow$ Neural Statistical-Parameter Compiler (`Math2Stat`)

- **Study ID:** `EXP-MATH2STAT-WSP-V1`
- **Date (UTC):** `2026-12-06`
- **Status:** `LOCKED_PRE_EXECUTION` (immutable before any synthetic or live-LLM measurements)
- **Workspace:** `studies/math2stat-wsp-v1`
- **Compute Policy:** `$0.00` spend, CPU-only (`CUDA_VISIBLE_DEVICES=""`), strictly offline (`HF_HUB_OFFLINE=1`, `local_files_only=True`), all PyTorch/HF runs wrapped via `host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 300`, peak RSS `< 2,560.0 MiB` (`2.5 GiB`).
- **Honesty & Anti-Smuggling Contract (Law 4 & Law 5):** Every hyperparameter is selected strictly on `cal_fit` / `cal_val` (`0` `test_eval` peeking). Verifier-covariance compilation queries ONLY discrete binary `PASS`/`FAIL` outcomes from a programmatic math verifier on the base model's own candidate predictions (`0` ground-truth answer smuggling on failing traces). If any sub-hypothesis fails or hits a single-layer readout/overlap wall on live pretrained weights, we report `FALSIFIED` or `PARTIAL_MARGIN_ONLY` honestly and diagnose the exact minimal obstruction.

---

## 1. Hypotheses, Mathematical Operators & Matched Nulls

### `H-M2S-1` — Gauge-Aligned Benign-Nullspace Algebraic Weight Compilation (`KG-2`)
Given a base linear module $W_0 \in \mathbb{R}^{d_{\text{out}} \times d_{\text{in}}}$, benign input covariance $G_{\text{benign}} = \frac{1}{N_b} X_b^\top X_b$, and a target mathematical operator $T_{\text{math}}$ in canonical coordinates embedded via gauge frames $(\Phi_{\text{in}}, \Phi_{\text{out}})$, compiling
$$\Delta W_{\text{compiled}} = \left(\Phi_{\text{out}} \delta T_{\text{math}} \Phi_{\text{in}}^+\right) P_{\ker(G_{\text{benign}})}$$
(estimated strictly from benign calibration activations) achieves simultaneous exact mathematical execution and benign preservation, beating:
- **`M0` (Base):** $\Delta W = 0$.
- **`M1` (Unaligned Graft):** Random orthogonal gauge misalignment $Q \neq I$.
- **`M2` (Unconstrained Regression):** Unprojected OLS / algebraic regression on realistic math inputs with ambient benign context ($\sigma_{\text{ctx}} = 0.45$), causing benign KL/PPL collapse.
- **`M4` (Matched-Norm Random Null):** Random perturbation with $\|\Delta W_{\text{rand}}\|_F = \|\Delta W_{\text{compiled}}\|_F$ across 5 fixed seeds `[20261206..20261210]`.

**Operators (`d_in = d_out = 64`, `r_benign = 32`):**
1. `mod7_fourier_add`: Exact $(a + b) \bmod 7$ group-character Inverse DFT operator ($r_m = 7$).
2. `lin_recurrence_fib`: Exact multi-step linear recurrence operator ($r_m = 8$).
3. `parity_carry_walsh`: Exact 4-bit binary parity-carry Walsh-Hadamard operator ($r_m = 16$).

**Spectral Overlap Sweep ($\rho \in \{0.0, 0.25, 0.50, 0.75, 1.0\}$):** Tests the exact Pareto lower bound $2(\|\Delta W v_\parallel\|^2 + \|\Delta W v_\parallel - y_{\text{target}}\|^2) \ge \|y_{\text{target}}\|^2$ proved in Lean (`0` violations permitted).

**Pass Criteria (`KG-2`):** Across all 3 operators, `M3` achieves held-out math exact accuracy `>= 0.99`, beats `M0`/`M1`/`M4` by `>= 0.50`, holds benign KL `<= 0.01` and benign PPL ratio `<= 1.01`, reduces benign KL by `>= 90%` vs `M2` (with `M2` benign collapse KL `>= 0.15`), and satisfies `0` Pareto bound violations across the overlap sweep.

---

### `H-M2S-2` — One-Shot Closed-Form Verifier-Covariance Compilation $\Delta W^*$ (`KG-3` & `KG-4`)
Given ONLY discrete pass/fail verifier outcomes on model candidate outputs (`PASS` vs `FAIL`) and hidden/logit statistics $(G_{\text{benign}}, G_{\text{fail}}, C_+, C_-)$, the closed-form Generalized Ridge-Nullspace update (ZERO backprop!)
$$\Delta W^* = (G_{\text{benign}} + \lambda G_{\text{fail}} + \alpha I)^{-1}(C_+ - \gamma C_-)$$
uniquely minimizes the exact regularized verifier-margin quadratic objective
$$J(\Delta W) = \frac{1}{2}\operatorname{tr}(\Delta W^\top (G_{\text{benign}} + \lambda G_{\text{fail}} + \alpha I) \Delta W) - \operatorname{tr}(\Delta W^\top (C_+ - \gamma C_-)).$$

**Arms (both Tier 1 Synthetic & Tier 2 Live Offline `Qwen/Qwen2.5-0.5B`):**
- **`M0`:** Base model ($\Delta W = 0$).
- **`M5`:** One-shot closed-form $\Delta W^*$ (ZERO backprop; $(\lambda, \alpha, \gamma, \text{scale}, \tau)$ selected strictly on `cal_val` subject to `val_benign_ppl_ratio <= 1.03`).
- **`M5_hybrid`:** $\Delta W^*$ initialization + 1-step verifier-weighted CE refinement on `cal_fit`.
- **`M0_gd1`:** Cold-start ($\Delta W = 0$) + 1-step verifier-weighted CE refinement on `cal_fit`.
- **`M6_shuf`:** Shuffled-verifier-label null (permuted `PASS`/`FAIL` labels across 5 seeds `[20261206..20261210]`).
- **`M7_benign_only`:** Verifier-blind / benign-only null (uses benign covariance & unverified candidate statistics with ZERO `PASS`/`FAIL` contrast).
- **`M5_internal_mlp` (Tier 2 diagnostic):** Same closed-form compiler mapped into untied internal `layers[23].mlp.down_proj` via frozen `lm_head` gauge to honestly test internal-layer vs readout behavior.

**Tier 1 Synthetic Criteria (`KG-3`):** `M5` gains `>= +0.15` held-out math pass rate over `M0`, strictly beats `M6_shuf` and `M7_benign_only`, achieves margin gain `>= +0.25`, holds `benign_test_ppl_ratio <= 1.05`, and `M5_hybrid >= M0_gd1`.

**Tier 2 Live Offline `Qwen/Qwen2.5-0.5B` Protocol & Honest Verdict Tiers (`KG-4`):**
- `360` exact deterministic single-digit-answer math problems (`90` each in `mod10_add`, `mod10_mul`, `three_term_arith`, `mod7_rem`), strictly disjoint `(family, operands)` splits (`cal_fit = 160`, `cal_val = 80`, `test_eval = 120`), top-$K = 5$ candidate traces verified ONLY by exact binary verifier `V(problem, candidate) in {PASS, FAIL}`.
- `60` original diverse benign English passages (`cal_fit = 24`, `cal_val = 12`, `test_eval = 24`, including numeric/scientific facts to stress-test digit preservation), evaluated on full-vocabulary next-token PPL & KL.
- Also reports exact head/projection effective rank (`erank`), benign-math subspace overlap, and Ledoit-Wolf shrinkage sensitivity across $N_{\text{benign\_tokens}} \in \{64, 128, 256, 512, 1024\}$ (transfer diagnostic for `SiliGoedel-Qwen4` MoE router + LoRA compilation).
- **Verdict Mapping:**
  - `CONFIRMED`: `benign_test_ppl_ratio <= 1.05` AND `M5` pass-rate gain vs `M0 >= +0.05` AND `M5` beats `M6_shuf` and `M7_benign_only` on pass rate AND positive held-out verifier margin gain (`> 0`).
  - `PARTIAL_MARGIN_ONLY`: `benign_test_ppl_ratio <= 1.05` AND `M5` beats `M0`, `M6_shuf`, `M7_benign_only` on held-out verifier log-odds margin (`>= +0.10` over `M0`), with pass-rate gain `< +0.05` (explicitly diagnosing any readout/rank wall).
  - `FALSIFIED`: violates `benign_test_ppl_ratio <= 1.05` OR fails to beat `M0`/`M6_shuf`/`M7_benign_only` on both pass rate and verifier margin.

---

### `H-M2S-3` — Statistical-Rank Obstruction Law (`KG-5`)
For an exact operator of rank $r = 16$ (`d_out = 8`), sweep $N_{\text{cal}} \in \{4, 8, 12, 14, 15, 16, 20, 24, 32, 48, 64\}$ across 5 fixed seeds `[20261206..20261210]`.
Compute a strictly `cal`-only a-priori spectral rank & condition certificate (`cert_rank`, `cert_nullity`, `cert_sigma_min`, `cert_cond_num`, `cert_identifiable`; ZERO `X_eval` peeking!).
- **Pass Criteria (`KG-5`):**
  - `100%` of underdetermined trials ($N_{\text{cal}} < 16$) are flagged `NON_IDENTIFIABLE` a priori and exhibit `mean_oos_rel_err >= 0.20` (unregularized).
  - `100%` of well-posed overdetermined trials ($N_{\text{cal}} \ge 20$) are flagged `IDENTIFIABLE` a priori and achieve noiseless `mean_oos_rel_err <= 1e-10`.
  - Under observation noise ($\sigma = 0.05$), ridge shrinkage strictly beats unregularized OLS at the $N_{\text{cal}} = r = 16$ double-descent singularity.
  - `0` false positives and `0` false negatives in the `cal`-only identifiability certificate.

---

## 2. Formal Proof (`KG-1`) & Verification / Hygiene Gates (`KG-6`)

- **`KG-1` (Pure-`Init` Lean `4.36.0`):** `lean/MathToStatCompiler.lean` (`>= 140` non-vacuous public theorems, `0` Mathlib, `packages = []`, `100%` literal `[]` axioms verified live via `VerifyAxioms.lean`, `lake build` `0` warnings, `$HOME/.local/bin/leanchecker --fresh RC=0`, `0` `.lake/` residual). Covers all three families for arbitrary dimensions: (1) Gauge-Aligned Nullspace Injection & Spectral Overlap Obstruction, (2) Closed-Form Verifier-Covariance Global Optimality & Strict Monotonic Margin Gain, (3) Constructive Fraction-Free `N_cal < r` Kernel Existence & Full-Rank Exact Recovery.
- **`KG-6` (Zero-Shared-Code Exact-$\mathbb{Q}$ Oracle, Strict Verifier, `>= 15` R5 Controls, `3x -I`, Hygiene):** Strict AST allowlist on `math2stat_oracle.py`, nested/string-aware Lean lexer (`--live-lean` default), strict JSON (`allow_nan=False`, duplicate-key rejection, `payload_sha256`), `>= 15` R5 negative controls (`0` bare `assert`s, `-W error`), `3x` `python3 -I -B` bit-exactness, `SHA256SUMS`, `PYCACHE=0`, `ELF=0`, `0` `/home/<user>` literals, and `aletheia audit-check PASS`.
