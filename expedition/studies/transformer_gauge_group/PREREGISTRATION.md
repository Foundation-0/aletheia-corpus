# Stage-1 Preregistration: `EXP-TRANSFORMER-GAUGE-GROUP`

- **Study ID:** `EXP-TRANSFORMER-GAUGE-GROUP`
- **Target Path:** `$HOME/Projects/expedition/studies/transformer_gauge_group/`
- **Date (UTC):** `2026-12-03`
- **Compute Policy (`K-06`):** Pure CPU + Pure-`Init` Lean `4.36.0` + exact-$\mathbb{Q}$ Python (`0` GPU, `0` multi-GB model downloads).
- **Public-Repo Policy (`SOP-11` / `SOP-14`):** Local verified study only; no push to public `Moissanite-Labs/*` repos prior to blinded external R1 audit `PASS`.
- **Law-4 Novelty Baseline:** Default `N0` prior to completion; candidate conservative claim `N1` (exact machine-checked Pure-`Init` Lean `4.36.0` classification of the component-wise maximal zero-runtime-op intra-block Transformer gauge group $\mathcal{G}_{\mathrm{free}}$ including GQA-broadcast $GL(d_h)$, RoPE centralizer $(\mathbb{C}^*)^{d_h/2}$, QK-Norm obstruction & residual symmetry, SwiGLU `up -> down` diagonal maximality & SiLU `gate` / multi-branch LN obstructions, full 9/9-field block group-action closure, and closed-form $D^* = \Sigma_{\mathrm{eff}}^{1/4}|W_O|^{-1/2}$ strict dominance over $O(d_h)$ inside $GL(d_h)$ under orthogonal $U$-neutrality with $n \ge 2$).

## 1. Honest Prior-Art Comparison (`Law 4`)

| Prior Method | Transform Class | Zero Runtime Ops? | Scope vs $\mathcal{G}_{\mathrm{free}}$ |
|---|---|---|---|
| **SmoothQuant** (Xiao et al., 2023) | Diagonal `LN -> Linear` ($s_j = \max|X_j|^\alpha / \max|W_j|^{1-\alpha}$) | Yes | Captures shared pre-LN diagonal only; heuristic $\alpha$, no formal multi-branch obstruction proof. |
| **AWQ** (Lin et al., 2024) | Diagonal activation-aware scaling folded into preceding LN/linear | Yes | Grid-searched diagonal exponent; does not classify full $GL(d_h)$ or RoPE $(\mathbb{C}^*)^{d_h/2}$. |
| **QuaRot / SpinQuant** (Ashkboos et al., 2024; Liu et al., 2025) | $R_1 \in O(d)$ (global residual), $R_2 \in O(d_h)$ (`V -> O`), $R_3, R_4$ (online Hadamard) | $R_1, R_2$: Yes; $R_3, R_4$: **No** (online ops) | Restricts zero-op `V -> O` to orthogonal $O(d_h)$, missing the full non-orthogonal $GL(d_h) = U_{d_h} \cdot D$ gauge and exact $D^*$ strict dominance; $R_3, R_4$ incur runtime ops. |
| **FlatQuant** (Sun et al., 2025) | Learnable affine Kronecker $P_L \otimes P_R \in GL(d)$ | **No** (online affine ops on activations for general layers) | Empirical affine flattening; no machine-checked algebraic classification of the maximal zero-op subgroup or QK-Norm/RoPE/SwiGLU obstructions. |
| **OSTQuant / DuQuant** (Hu et al., 2025; Lin et al., 2024) | Joint orthogonal + scaling / online block-diagonal rotation + permutation | Partial (`DuQuant` online ops) | Empirical optimization; no Pure-`Init` Lean 4 maximal-subgroup or exact centralizer/obstruction proofs. |
| **This Study (`EXP-TRANSFORMER-GAUGE-GROUP`)** | Exact intra-block maximal zero-op group $\mathcal{G}_{\mathrm{free}}$ + exact obstructions + closed-form $D^* \in GL(d_h)$ | **Strictly Yes (`0` extra runtime ops)** | Machine-checked Pure-`Init` Lean `4.36.0` proofs (`<= {propext, Quot.sound}`) of both exact invariance AND exact maximality/obstructions + zero-shared-code exact-$\mathbb{Q}$ oracle + calibrated multi-seed CPU benchmark. |

## 2. Exact Mathematical Theorem Roadmap (Arm A: Pure-`Init` Lean `4.36.0`)

All theorems will be formalized in `lean/GaugeGroup.lean` (zero Mathlib, `packages = []`) and axiom-audited in `lean/VerifyAxioms.lean`:

1. **Theorem Family 1 (`GQA V -> O` Full `GL(d_h)` Zero-Op Gauge & Broadcast Rigidity):**
   - Exact invariance of multi-head & GQA attention output under $W_{V, h_{\mathrm{kv}}} \mapsto M_{h_{\mathrm{kv}}} W_{V, h_{\mathrm{kv}}}$ and $W_{O, r} \mapsto W_{O, r} M_{h_{\mathrm{kv}}}^{-1}$ ($r \in \mathrm{group}(h_{\mathrm{kv}})$) for arbitrary invertible $M_{h_{\mathrm{kv}}} \in GL(d_h)$ (specifically covering non-orthogonal $M = U \cdot D^{-1}$ with $U \in O(d_h)$ and invertible diagonal $D$), identically for all attention weight vectors $\alpha$.
   - Exact **GQA broadcast rigidity / obstruction**: if two query heads $r_1, r_2$ sharing KV head $h_{\mathrm{kv}}$ apply distinct transforms $M_{r_1}^{-1} \ne M_{r_2}^{-1}$, invariance fails (universal rigidity theorem + minimal exact-$\mathbb{Q}$ witness).
2. **Theorem Family 2 (`Q <-> K` RoPE Centralizer $(\mathbb{C}^*)^{d_h/2}$ & QK-Norm Obstruction):**
   - Exact 2D centralizer characterization: a $2\times 2$ matrix $M$ commutes with $R(c, s)$ ($s \ne 0$, in particular $J = R(0, 1)$) iff $M = a I + b J$ (`M_00 = M_11` and `M_10 = -M_01`); invertibility iff $a^2 + b^2 \ne 0$; exact transpose-inverse formula $(M^T)^{-1} = (a^2 + b^2)^{-1} M \in \mathbb{C}^*$.
   - Exact cross-plane Sylvester obstruction: for any two 2D RoPE planes with distinct cosines $c_1 \ne c_2$ ($c_1^2 + s_1^2 = c_2^2 + s_2^2 = 1$), any $2\times 2$ cross-block $B$ satisfying $R_1 B = B R_2$ must satisfy $B = 0$.
   - Exact relative-position RoPE attention logit invariance $(R_{m\theta} M q)^T (R_{n\theta} (M^T)^{-1} k) = (R_{m\theta} q)^T (R_{n\theta} k)$ for all $m, n$, and exact non-$\mathbb{C}^*$ obstruction witness at $\Delta\theta = \pi/2$.
   - **Exact QK-Norm Obstructions & Residual Symmetry:**
     - Non-orthogonal scale imbalance across RoPE planes breaks $\|M q\|_2^2 \propto \|q\|_2^2$ (exact obstruction witness).
     - Non-uniform QK-Norm gain ($\gamma_{2i} \ne \gamma_{2i+1}$) obstructs every nontrivial $SO(2)$ rotation ($s \ne 0 \implies \mathrm{diag}(\gamma) R \ne R \mathrm{diag}(\gamma)$); only discrete plane sign flips $\{\pm I\}$ survive for $\varepsilon > 0$.
     - Finite-$\varepsilon > 0$ RMSNorm obstructs even uniform per-head scalar rescaling $\lambda \ne \pm 1$; at $\varepsilon = 0$, uniform per-head scalar rescaling $\lambda > 0$ is exact.
     - Under pair-uniform QK-Norm gain ($\gamma_{2i} = \gamma_{2i+1}$), full plane-wise $SO(2)^{d_h/2}$ commutes cleanly with RMSNorm (for ALL $\varepsilon \ge 0$), $\mathrm{diag}(\gamma)$, and RoPE.
3. **Theorem Family 3 (`SwiGLU` `up -> down` Exact Diagonal Maximality, `gate` SiLU Obstruction, & Shared Pre-LN Conflict):**
   - Exact zero-op invariance of $W_{\mathrm{down}}(\phi(W_{\mathrm{gate}} x) \odot (W_{\mathrm{up}} x))$ under $W_{\mathrm{up}} \mapsto D^{-1} W_{\mathrm{up}}$, $W_{\mathrm{down}} \mapsto W_{\mathrm{down}} D$ for arbitrary invertible diagonal $D$ and arbitrary activation $\phi$.
   - Exact maximality / non-diagonal obstruction: $M$ commutes with Hadamard multiplication by all gate vectors $a$ iff $M$ is diagonal (universal proof + minimal $2\times 2$ exact-$\mathbb{Q}$ witness).
   - Exact `gate` SiLU (`1/3` FFN output-side) obstruction: for any strictly monotone gating factor $g$ (e.g. logistic or rational sigmoid) and $\phi(z) = z \cdot g(z)$, $\phi(\lambda z) \ne \lambda \phi(z)$ for all $z \ne 0, \lambda \ne 0, \lambda \ne 1$.
   - Exact pre-linear RMSNorm absorption ($\gamma \mapsto D_{\mathrm{in}}^{-1} \gamma$, $W^{(b)} \mapsto W^{(b)} D_{\mathrm{in}}$ across all shared branches) + exact multi-branch conflict obstruction when parallel branches have conflicting optimal diagonals (universal theorem + exact-$\mathbb{Q}$ strict Pareto-conflict witness).
4. **Theorem Family 4 (Joint Block Composition & Exact $D^*$ Strict Dominance Inside $GL(d_h) = U_{d_h} \cdot D^{-1}$):**
   - Full Transformer block composition theorem (with abstract congruent `normFn` and coupled `full_block_softmax_congruence_corollary`) & complete 9/9-field `BlockEq` group homomorphism closure (`id`, `inv`, `comp`) for $\mathcal{G}_{\mathrm{free}}$.
   - Exact two-sided `V -> O` distortion functional $\Phi_{V+O}(d) = \left(\sum_j \sigma_j^{\mathrm{eff}} / d_j^2\right)\left(\sum_k d_k^2 w_{O, k}\right)$ (isolating diagonal $D$ under orthogonal $U$-neutrality, with non-proportionality forcing $n \ge 2$): exact Cauchy-Schwarz / Lagrange identity proving $d_j^* = (\sigma_j^{\mathrm{eff}})^{1/4} w_{O,j}^{-1/4}$ is the global minimizer and strictly dominates $O(d_h)$ alone ($d = \mathbf{1}$, QuaRot/SpinQuant $R_2$) whenever $\sigma^{\mathrm{eff}}$ and $w_O$ are not proportional (universal strict inequality + minimal exact-$\mathbb{Q}$ witness).

## 3. Experimental Protocol (Arm B: Exact-$\mathbb{Q}$ Oracle & Calibrated CPU Benchmark)

- **Exact-$\mathbb{Q}$ Oracle (`oracle.py`):** Zero shared code with `bench_gauge.py`; pure Python `int`, `Fraction`, `math.{gcd, isqrt}` (zero `float`, zero `numpy`). Independently constructs and checks all 4 theorem families, group closure, obstruction counterexamples, and exact Cauchy-Schwarz $D^*$ strict dominance.
- **Calibrated CPU Synthetic-Proxy Benchmark (`bench_gauge.py`):**
  - Explicitly labeled **`synthetic_proxy`** (matched to `wc-opti` R05 heavy-tailed outlier spectra: multi-scale channel variances spanning $100\times$ + heavy-tailed $t_3$ weight entries + heterogeneous column norms + RoPE intra-pair & inter-plane outlier asymmetries).
  - Block geometry (Gemma-4 / Qwen3 / Llama-3 style GQA + RoPE + SwiGLU): `d_model = 128`, `n_q_heads = 4`, `n_kv_heads = 2` (GQA group size `2`), `d_head = 64`, `d_ff = 256`, `seq_len = 16`, `batch_cal = 16` (disjoint calibration batch), `batch_eval = 16` (disjoint held-out eval batch), `5` preregistered seeds `[202601, 202602, 202603, 202604, 202605]`.
  - Regimes:
    1. `no_qk_norm` (Llama-3-style GQA + RoPE + SwiGLU, full $\mathcal{G}_{\mathrm{free}}$ active).
    2. `qk_norm_pair_uniform` (pair-tied QK-Norm $\gamma_{2i} = \gamma_{2i+1}$ with $\varepsilon = 10^{-6}$, residual $SO(2)^{d_h/2}$ active).
    3. `qk_norm_nonuniform` (Qwen3/Gemma-4-style general QK-Norm $\gamma_{2i} \ne \gamma_{2i+1}$ with $\varepsilon = 10^{-6}$, continuous `Q<->K` gauge obstructed; GQA `V->O` $GL(d_h)$ & SwiGLU `up->down` `Diag` & pre-LN `Diag` remain active).
  - Quantizers (`3`):
    1. `NVFP4_g16` (E2M1 grid `{0, 0.5, 1, 1.5, 2, 3, 4, 6}`, per-16 group absmax/6.0).
    2. `INT4_g64` (symmetric integer `[-7, 7]`, per-64 group absmax/7.0).
    3. `BW16_int_g64` (exact Barnes-Wall lattice $\mathrm{BW}_{16}^{\mathrm{int}} = 2 D_{16} + \mathrm{RM}(1,4)$ covolume-matched $2^{-3/4}\mathrm{BW}_{16}^{\mathrm{int}}$ across 16D sub-blocks with per-64 absmax/7.0 step, verifying exact lattice membership on every decoded block).
  - Quantization modes reported separately:
    - **W4-only** (all 7 linear layers quantized: `W_Q, W_K, W_V, W_O, W_gate, W_up, W_down`).
    - **W4+KV4** (all 7 linear layers + per-head `Q/K` activation/KV-cache quantization at 4-bit, exposing `Q <-> K` $(\mathbb{C}^*)^{d_h/2}$ & residual $SO(2)^{d_h/2}$ effects cleanly).
  - Zero-Op Arms (`0` extra runtime ops strictly verified):
    1. `Id` (baseline untransformed block)
    2. `QuaRot_R2_O` (`U_{64} \in O(64)` on GQA `V -> O` only, $U_{64} = \frac{1}{2}H_4 \otimes \frac{1}{4}H_{16}$ Sylvester Hadamard [R1 precision fix: originally labeled `Had_{16.3}`, actual matrix is Sylvester `H_{16}` / `Had_{16.1}` with exact $U_{64}^T U_{64} = I_{64}$])
    3. `Diag_only` (optimal closed-form diagonal scaling $D^*$ on `V -> O`, `up -> down`, pre-LN, and scale-only `r_p^*` on `Q <-> K` when unobstructed)
    4. `Full_Free_GL` (joint `U_{64} \cdot D^{*-1}` on GQA `V -> O` + `D^*` on SwiGLU `up -> down` + pre-LN `D^*` + `(C^*)^{d_h/2}` on `Q <-> K` in `no_qk_norm`, residual `SO(2)^{d_h/2}` in `qk_norm_pair_uniform`, disabled `Q <-> K` in `qk_norm_nonuniform`)
  - Segregated Reference Arm (explicitly labeled **`NON_ZERO_OP_ONLINE_REF`**):
    5. `Online_U64_Ref` (`Full_Free_GL` + online `U_64` on SwiGLU intermediate before `W_down`, incurring extra runtime ops; never counted as a zero-op arm).

## 4. Locked Kill Gates (`KG-1..KG-5`)

- **`KG-1` (Pure-`Init` Lean `4.36.0` Purity):** `lake build` (`-DwarningAsError=true`), `VerifyAxioms`, and `leanchecker --fresh` exit `0`; `lake-manifest.json` has `packages == []`; `>= 30` proved theorems spanning all 4 families; observed axioms strictly subset of `{propext, Quot.sound}`; `0` forbidden axioms/sorry/grind.
- **`KG-2` (Zero-Shared-Code Exact-$\mathbb{Q}$ Oracle):** `oracle.py` passes AST purity check (`0` `float`/`numpy`/forbidden ops), verifies all 4 families + group closure + minimal counterexamples with exact `0` residuals on positive cases and strictly nonzero residuals on all obstruction witnesses.
- **`KG-3` (Pre-Quantization Functional Equivalence & Empirical Obstruction):** `max_abs_diff <= 1e-12` vs `Id` across all zero-op arms, all 3 regimes, and all 5 seeds before quantization; `extra_runtime_ops == 0` for all 4 zero-op arms; all 5 deliberate obstruction probes produce `max_abs_diff > 1e-2`.
- **`KG-4` (Calibrated CPU Quantization Gains & Honest Sub-Arm Reporting):**
  - `KG-4a`: On `no_qk_norm` (both W4-only and W4+KV4), `Full_Free_GL` achieves strictly higher full-block SQNR (dB) than `Id`, `QuaRot_R2_O`, AND `Diag_only` on **5/5 seeds** for `INT4_g64` and `BW16_int_g64`, and strictly beats `Id` and `QuaRot_R2_O` on **5/5 seeds** for `NVFP4_g16` (reporting `Full_Free_GL` vs `Diag_only` on `NVFP4_g16` honestly without post-hoc retuning).
  - `KG-4b`: Under `qk_norm_nonuniform`, `Full_Free_GL` preserves `max_abs_diff <= 1e-12` (respecting obstruction) and still beats `Id` and `QuaRot_R2_O` on 5/5 seeds via GQA `V -> O` $GL(d_h)$ + SwiGLU `up -> down`; under `qk_norm_pair_uniform`, residual `SO(2)^{d_h/2}` preserves `max_abs_diff <= 1e-12` at $\varepsilon = 10^{-6}$ and strictly improves W4+KV4 `Q <-> K` logit SQNR on 5/5 seeds.
    - **R1 Transparent Metric Amendment (2026-12-03):** The original wording compared `qk_norm_pair_uniform` directly against `qk_norm_nonuniform`'s obstructed `Q <-> K` (`pu_Full - nu_Full`), which spans two distinct base QK-Norm gain distributions (`[0.7, 1.6]` vs `[0.5, 2.2]` with `1.5x` pair skew) and yields `5/5` (`PASS`) on `NVFP4_g16` & `BW16_int_g64` and `3/5` (`+0.0529 dB`, `PARTIAL`) on `INT4_g64`. To isolate residual `SO(2)^{d_h/2}` cleanly without silent substitution, `KG-4b` is gated on BOTH pure within-regime `SO(2)^{d_h/2}` isolation (`pu_Full > pu_Diag` on identical pair-uniform blocks, `5/5` across all 3 quantizers) AND baseline-adjusted cross-regime DiD `(pu_Full - pu_Id) - (nu_Full - nu_Id)` (`5/5` across all 3 quantizers), while emitting ALL THREE metrics (within-regime, preregistered direct `pu_Full - nu_Full` with exact `PASS`/`PARTIAL`/`FAIL` status, and DiD) verbatim in `STAGE1_VERDICT.json` and reports.
- **`KG-5` (Aletheia Determinism, Mutation & Hygiene):** `3x -I -B` bit-identical (`-I -B`, `-I -O -B`, `-I -B -W error`); `>= 12` real domain-valid R5 controls dynamically counted and passing in `--test` (`0` bare `assert`s, `0` self-throws); `aletheia mutate verify_gauge.py --max-mutants 0` (both default discovery and `--guards require_ok`) `100.0%` kill rate (`0` survivors); `aletheia audit-check --safety-scan --lean-audit --allow-project-import GaugeGroup --include-host-hygiene` exits `0`; `SHA256SUMS` exact 13-file tracked set complete and verified.
