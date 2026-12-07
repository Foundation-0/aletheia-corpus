# Track S182d (`EXP-Q78`) — Closed 3-Way Functor `(Qwen2.5-1.5B, Gemma-4-E2B-it, Inkling-2-Mini)` & **`SiliQwen 1.0` / `SiliLoop` / `Gemma-4 0 B-KV Loop`**

- **Track / Queue / Scope:** `TRACK-S182D` (`EXP-Q78`, Stage-0 Architectural Synthesis — `SOP-12` + `SOP-22` `CS-31`)
- **Upstream Pinned Anchors:**
  - `Track S182` Forward Functor $\mathcal{T}_{\mathrm{Qwen2.5}\to\mathrm{Gemma4}}$: [`QWEN_TO_GEMMA4_FUNCTOR_FULL.md`]($HOME/Projects/expedition/track-s182-gemma4-siliquant-s1/QWEN_TO_GEMMA4_FUNCTOR_FULL.md) (`6fd70158...`)
  - `Track S182c` Reverse Functor $\mathcal{T}^{-1}_{\mathrm{Gemma4}\to\mathrm{Qwen2.5}}$: [`QWEN_REVERSE_FUNCTOR_SILIQWEN.md`]($HOME/Projects/expedition/track-s182c-siliqwen-revfunctor/QWEN_REVERSE_FUNCTOR_SILIQWEN.md) (`25ad7ee1...`)
  - `Track S183b` `Inkling-2-Mini` Fusion Plan: [`INKLING2_DEEP_FUSION_PLAN.md`]($HOME/Projects/expedition/track-s183b-inkling2-fusion-s1/INKLING2_DEEP_FUSION_PLAN.md) (`db3da49e...`)
  - `Portals P223 & P224` + Unified Synthesis: [`PORTALS_P223_LOOP_TUNE_ZED.md`]($HOME/Projects/expedition/scratch/PORTALS_P223_LOOP_TUNE_ZED.md), [`PORTALS_P224_CHIP_SAT_SGM.md`]($HOME/Projects/expedition/scratch/PORTALS_P224_CHIP_SAT_SGM.md), [`FORWARD_UNLOCKS_P223_P224_INKLING_SILIQWEN.md`]($HOME/Projects/expedition/scratch/FORWARD_UNLOCKS_P223_P224_INKLING_SILIQWEN.md)
- **Compliance & Energy:** CPU-only analytical/header verification (`CUDA_VISIBLE_DEVICES=""`, `0` GPU use, `0` PyTorch weight loads, `NO-CLAUDE-ON-RL-OR-INFERENCE`, `WEIGHTS=0`, `$HOME`-sanitized paths, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`).

---

## 1. Closed 3-Way Commutative Diagram Across `(Qwen2.5-1.5B, Gemma-4-E2B-it, Inkling-2-Mini)`

```text
                      T_{Qwen2.5 -> Gemma4} (S182: 6fd70158)
         +---------------------------------------------------------->+
         |                                                           |
   [Qwen2.5-1.5B]                                             [Gemma-4-E2B-it]
   28L, d=1536, 12Q/2KV                                       35L, d=1536, 8Q/1KV
   L0=18.935, L27=0.960                                       L13/14 shared_KV store
   L12..18 basin (turn=0.041)                                 L25..33 sanctuary (turn=0.0074)
         |                                                           |
         +<----------------------------------------------------------+
         ^            T^{-1}_{Gemma4 -> Qwen2.5} (S182c: 25ad7ee1)   ^
         |            (G1..G4 + s_g* + L10..26 + 87K..143K valves)   |
         |                                                           |
         |  T_{Inkling2 -> Qwen2.5}                                  |  T_{Inkling2 -> Gemma4}
         |  (S182d: SiliQwen 1.0 Drop-In + SiliLoop L12..18)         |  (S182d Form B: L25..33 0B-KV Loop)
         |                                                           |
         +------------------- [Inkling-2-Mini] ----------------------+
                              24L -> 48L ([6,18) x 3), d=2304
                              128 experts (NVFP4 L0..19, MXFP8 L20..23)
                              BF16 rank-64 tanh gates + L17 collapse
```

### 1.1 Exact Baseline Model Specifications (Verified Against Safetensors Headers & Configs)

| Property | `Qwen/Qwen2.5-1.5B` | `google/gemma-4-E2B-it` | `thinkingmachines/Inkling-2-Mini` |
|---|---|---|---|
| **Physical / Effective Depth** | `28L` / `28L` (`SiliLoop`: `35L`–`42L`) | `35L` / `35L` (`Form B Loop`: `44L`–`53L`) | `24L` / `48L` (`[6, 18) x 3`) |
| **Hidden Width / Heads** | `h=1536`, `12Q/2KV`, `d_h=128`, `attention_bias=True` | `h=1536`, `8Q/1KV`, `d_h=256 (slid) / 512 (full)`, `bias=False` | `h=2304`, `24Q/8KV`, `d_h=128`, `sconv` + `attn_res` |
| **FFN / Sparsity Geometry** | Dense `SwiGLU` `d_ff=8960` (`196` live 2D linears) | Dense `GeGLU` `6144` (`L0..14`) / `12288` (`L15..34`) + `PLE` (`2.349B`) (`276` live 2D) | `128` MoE experts (`8` active, `d_ff=1152`) |
| **KV Cache Architecture** | All `28` layers project/store KV (`1,024 B/tok/layer` BF16) | `L0..14` store KV (`L13` slid, `L14` full); **`L15..34` reuse (`0` `k/v_proj`)** | Hybrid sliding (`W=1024`) + full (`L5,11,17,23`); `3` slots per loop pass |
| **Embedding / Exit Tie** | `tie_word_embeddings=True` (`151,936`, `445.13 MiB` BF16) | `tie_word_embeddings=True` (`262,144`, `768.00 MiB` BF16) + `softcap=30` | Untied `lm_head` `[200058, 2304]` + `embed` `[201024, 2304]` |
| **Residual Cliff Locations** | `L0` (`step_norm_rel=18.935` Gen / `15.896` CD), `L27` (`0.960` / `1.027`) | `L0` (`1.334`), `L13..15` (`1.197..2.047`, `90°` KV wall), `L34` (`2.541`) | `L0..5` entry, `L17` loop exit (`cos=0.1737`), `L20..23` exit (`MXFP8`) |
| **Ultra-Laminar Sanctuary** | `L12..18` (`step_norm_rel=0.290..0.358`, `turn=0.0412..0.0574`) | **`L25..33` (`L30 step_norm_rel=0.1189`, `turn=0.0074` — `5.6x–6x` calmer!)** | `[6, 18)` loop core (`BF16` `controllers.*` rank-64 `tanh`) |
| **Total / Text Params** | `1,543,714,304` (`1,310,195,712` quant + `233,373,696` emb + `144,896` norms/biases*) | `5,123,178,979` total / `2,279,759,139` live GPU+PLE-proj (`4.375 GiB` CPU-PLE) | `26.39B` total / `26.07B` text / `3.4B` phys active / `5.4B` eff active |

*\*Exact Qwen2.5-1.5B unquantized continuous parameters:* `28 * (2*1536 RMSNorm + 1536 q_bias + 256 k_bias + 256 v_bias) = 28 * 5,120 = 143,360` (`~143K`) layer valves + `1,536` `model.norm.weight` = `144,896` (`1,310,195,712 + 233,373,696 + 144,896 = 1,543,714,304` exact).

---

## 2. Exact 6-Component Functor Definitions & 3-Way Commutativity Check

Both new arrows map `Inkling-2-Mini`'s structural mechanisms onto the target model via the exact 6-component functor tuple:
$$\mathcal{T} = \bigl(\mathcal{T}_Q,\; \mathcal{T}_{\mathrm{loop}},\; \mathcal{T}_{\mathrm{stab}},\; \mathcal{T}_{\mathrm{MoE\_dual}},\; \mathcal{T}_{\mathrm{hoist}},\; \mathcal{T}_{\mathrm{target}}\bigr).$$

| Component | $\mathcal{T}_{\mathrm{Inkling2} \to \mathrm{Qwen2.5}}$ (`SiliQwen 1.0` + `SiliLoop`) | $\mathcal{T}_{\mathrm{Inkling2} \to \mathrm{Gemma4}}$ (`Gemma-4 Form B` `L25..33` Loop) |
|---|---|---|
| **1. $\mathcal{T}_Q$ (Mixed-Precision Cliff Protection)** | Map `Inkling-2` `MXFP8 L20..23` exit protection onto Qwen2.5's two verified radial cliffs **`L0` (`18.935`) + `L27` (`0.960`)**: keep `L1..26` at `A_16 Block-H4` (`5.2055 bpw`) and upgrade `L0 + L27` (`93,585,408` weights = `7.14%` quant) to `MXFP8` (`8.25 bpw` = `+33.78 MiB`, **`+0.1835 bpw`** across `1.544B` total) or `FP8` (`8.0 bpw` = `+0.1684 bpw`); keep `143,360` (`L10..26`: `87,040`) norms/biases in `BF16`. | `Gemma-4` already suppresses `L0` (`1.334`) via `4` sandwich norms + `QK/V`-Norm (`0` needles) and isolates `PLE` (`4.375 GiB` `BF16` CPU RAM); apply `MXFP8` (`8.25 bpw`) optionally ONLY to `L34` exit cliff (`2.541`) + `L13..14` KV-store (`2.047`) while keeping `276` live linears `A_16-BlockH4` (`4.5 bpw`) & `layer_scalar`/norms `FP32`. |
| **2. $\mathcal{T}_{\mathrm{loop}}$ (Laminar-Basin $K$-Pass Recurrence)** | **(A) Drop-In:** `K=1` (`28L`, `0` controllers). **(B) Opt-In `SiliLoop`:** Wrap Qwen2.5's fixed-point basin **`L12..18` (`7L`, `step_norm_rel=0.290..0.358`, `turn=0.041`)** in $K \in \{1,2,3\}$ passes (`28L -> 35L / 42L` at `+0 B` bulk weights) via zero-init `BF16` rank-16/32 `tanh` loop gates + `message_input` query; KV cache grows `+28.0 MiB` per extra pass (`T=4096`). | **Form B `U-4` Unlock:** Wrap Gemma-4's ultra-laminar **`L25..33` (`9L`, `L30 turn = 0.0074`, `5.6x–6x` calmer than Qwen)** in $K \in \{1,2,3\}$ passes (`35L -> 44L / 53L` at `+0 B` bulk weights). Because `L15..34` reuse frozen `shared_KV_{13,14}` (`0` `k/v_proj`), looping `L25..33` uses **EXACTLY `0 B` EXTRA KV CACHE** and collapses `(q, k, v, mlp)` gates $\to$ **`(q, mlp[, ple])`**! |
| **3. $\mathcal{T}_{\mathrm{stab}}$ (Contraction & Nullspace Guard)** | `P223a` `L17` cure transferred: (i) **`P224c` `RiccatiDecoupling` / `S76` Loop-Schur contraction** $\rho(M_{\mathrm{loop}}) < (\sqrt{5}-1)/2 \approx 0.6180$ so `S96` $G_3(\rho) = 1+\rho+\rho^2 \le 2$; (ii) `S164` step-divergence clamp $\|h^{(p+1)}-h^{(p)}\|_2/\|h^{(p)}\|_2 < 3/2$; (iii) `P223a` `Protected FisherGate` / `S97` `⧅` QR exact nullspace (`I - U_k U_k^\top`) before `+0 B` `FT_PIWL` / controller edit (`<= 1e-6` leak). | Gemma-4's `4` sandwich `RMSNorm`s + `QK/V`-Norm + `layer_scalar` $c_\ell$ already instantiate discrete `RiccatiDecoupling` (`unbounded_P_lyapunov_coercivity`); bound loop residual by $\max_{\ell \in 25..33} |c_\ell| \|I - W_{f,\ell} z\| < 1$ + `S164` `< 3/2` clamp + `0`-ULP canonical reduction trees (`P223c`). |
| **4. $\mathcal{T}_{\mathrm{MoE\_dual}}$ (Spatial MoE $\leftrightarrow$ Temporal Depth Sparsity)** | Maps `8/128` spatial expert selection onto **temporal depth sparsity $K(t) \in \{1, 2, 3\}$** (token-wise early-exit gate on $\|h^{(p)} - h^{(p-1)}\|/\|h^{(p)}\| \le \tau_{\mathrm{exit}}$: easy tokens exit at `K=1` `28L`, hard reasoning takes `K=2,3` `35L–42L`) + `SwiGLU` `8960` channel sparsity. | Maps `8/128` spatial expert selection onto **temporal depth sparsity $K(t) \in \{1, 2, 3\}$** over `L25..33` (`35L -> 44L/53L` at `0 B` KV) + `12,288` `GeGLU` channel sparsity + token-conditioned `PLE` residual modulation. |
| **5. $\mathcal{T}_{\mathrm{hoist}}$ (Static Frame Collapse + Prefix Hoist)** | `P223c` (`zed`) static `loop` window collapse reduces `(H_pre, B_pre)` to **`1` static pre-loop frame** `h_11` (`[B, T, 1536]`) reused across passes `p=1..K`, while ES prefix hoisting caches **`L0..11` (`12/28 = 42.86%` layers)** once per batch (`0.0` drift). | `P223c` (`zed`) static frame collapse holds `(h_{24}, shared_KV_{13,14})` as `1` read-only frame across passes `p=1..K`; ES prefix hoisting caches **`L0..24` (`25/35 = 71.43%` layers + `100%` KV projections + `CPU-PLE`)** once per batch! |
| **6. $\mathcal{T}_{\mathrm{target}}$ (Steerable Manifold + ES Estimator)** | **(A)** `L10..26` `q/o/down_proj` (`+0 B` `FT_PIWL`) + `87,040` (`143,360` full-stack) continuous `BF16` valves + `P223a` `LOO-ROLL` + `Plastic_PhiD_QMC`. **(B)** Add `BF16` rank-16/32 `tanh` loop controllers (`13x` rank-4 concentration protection from `S183b`). | Drop `q/k/v` needles (`0` needles on Gemma-4) and `k/v` gates (`0` `k/v_proj` in `L25..33`); steer `L25..33` (`q, o, down_proj, per_layer_projection`) + `(q, mlp[, ple])` `BF16` loop gates + `layer_scalar` $c_\ell$ under `LOO-ROLL` / `Plastic_PhiD_QMC`. |

### 2.1 Commutativity Verification & Functorial Defect Analysis ($\mathcal{T}_{\mathrm{Qwen} \to \mathrm{Gemma4}} \circ \mathcal{T}_{\mathrm{Inkling2} \to \mathrm{Qwen}} \stackrel{?}{\simeq} \mathcal{T}_{\mathrm{Inkling2} \to \mathrm{Gemma4}}$)

1. **Where the 3-Way Triangle Commutes Exactly (Structural Invariants):**
   - **Cliff-Protection Pullback:** `Inkling-2` `MXFP8` (`L20..23`) $\xrightarrow{\mathcal{T}_{\mathrm{Inkling2}\to\mathrm{Qwen}}}$ `L0/L27` $\xrightarrow{\mathcal{T}_{\mathrm{Qwen}\to\mathrm{Gemma4}}}$ `L13..15/L34` all follow the identical rule: protect $\arg\max_\ell (\mathrm{step\_norm\_rel}(\ell) \cdot \mathrm{fanout}(\ell))$.
   - **Laminar Sanctuary Selection:** Both `L12..18` (`Qwen2.5`) and `L25..33` (`Gemma-4`) satisfy $\mathrm{step\_norm\_rel}(\ell) < 0.45$ & $\mathrm{turn}(\ell) < 0.06$, pulled back strictly downstream of every KV-store / radial cliff (`L0` on Qwen; `L13..15` on Gemma-4).
   - **Contraction & Hoist Functoriality:** `RiccatiDecoupling` / `S76` $\rho(M_{\mathrm{loop}}) < 0.618$ and `P223c` 1-pass `(H_pre, B_pre)` frame collapse commute identically on both target cores.
2. **Where Exact Commutativity Breaks (`Law-5` Architectural Obstructions):**
   - **KV-Cache Obstruction:** $\mathcal{T}_{\mathrm{Inkling2}\to\mathrm{Qwen}}$ inherits per-pass KV growth (`+28.0 MiB/pass` at `T=4096` for `7L`), whereas $\mathcal{T}_{\mathrm{Inkling2}\to\mathrm{Gemma4}}$ annihilates extra KV growth identically to **`0 B`** via `L15..34` `shared_KV` reuse — a *Gemma-4-only* structural property invisible along the Qwen branch.
   - **Needle / Gauge Obstruction:** `Qwen2.5` has `22` `rank<=3` needles (`G1..G4` half-split RoPE + $H_{128}$ gauge required) and `tie_word_embeddings` obstructing global $H_{1536}$ (`+445.13 MiB`), whereas `Gemma-4` has `0` needles (`QK/V`-Norm) and `Inkling-2` has untied `lm_head`.
   - **Controller Dimension Obstruction:** `Inkling-2` uses `4` gates `(q, k, v, mlp)` per loop layer (`h=2304`), `Qwen2.5` preserves all `4` (`h=1536`), while `Gemma-4 L25..33` lacks `k_proj/v_proj`, collapsing `k, v` gates to `0` and replacing them optionally with `ple` (`(q, mlp, ple)`).

---

## 3. Part (A) — `100%` Drop-In Standard `Qwen2ForCausalLM` Transfers into `SiliQwen 1.0` (`Track S182c` Upgrade)

All Part (A) upgrades preserve **`100%` standard `Qwen2ForCausalLM` / `siliquant-hf-v1` drop-in compatibility** (`0` new model classes, `0` new forward ops, `0` sidecar LoRA weights):

1. **(A.i) `Inkling-2` Mixed-Precision Cliff Protection (`L0 + L27` `MXFP8` / `FP8`):**
   - *Exact Telemetry Witness (`cpu_prep_measurements.json`):* On `Qwen2.5-1.5B`, `L0` (`step_norm_rel = 18.9345` Gen / `15.8958` CD, `turn = 0.9608 / 0.9673`) and `L27` (`step_norm_rel = 0.9598 / 1.0269`, `turn = 0.6139 / 0.7380`) carry `93,585,408` quantizable weights (`2 * 46,792,704` = `7.14%` of `1,310,195,712` quantizable weights across `28L`).
   - *Exact Byte & BPW Arithmetic (verified against `siliquant_verification_receipt.json` `852,533,492 B` / `5.2055 bpw`):*
     - Upgrading `L0 + L27` (`30,643,727 + 30,448,157 = 61,091,884 B` at `A_16`) to **`MXFP8` (`8.25 bpw` = 1 `E4M3` byte/weight + 1 `UE8M0` scale/32 weights = `96,509,952 B`)** adds **`+35,418,068 B = +33.78 MiB`**, yielding `5.4218 bpw` across quantizable weights (`+0.2163 bpw`, `887,951,560 B`) and **`+0.1835 bpw` (`+0.18 bpw` total)** across all `1,543,714,304` model parameters (`1,258.5 MiB -> 1,292.3 MiB` `model.safetensors`).
     - Optional lighter variant (`FP8 E4M3` per-row scale `8.0 bpw`): `+30.99 MiB` (`+0.1684 bpw` total).
2. **(A.ii) `P223a` `LOO-ROLL` (`arXiv:2609.10980`) + `Protected FisherGate` (`arXiv:2611.34612` / `S97` `⧅` QR Nullspace):**
   - **`LOO-ROLL` Estimator:** Replaces $2P$ antithetic pairs with $N_{\mathrm{pop}}$ single-evaluation directions $\epsilon_i$ scored against the leave-one-out mean $\bar{r}_{-i} = \frac{1}{N_{\mathrm{pop}}-1}\sum_{j\neq i} r_j$:
     $$\hat{g}_{\mathrm{LOO}} = \frac{1}{\sigma N_{\mathrm{pop}}} \sum_{i=1}^{N_{\mathrm{pop}}} (r_i - \bar{r}_{-i})\, \epsilon_i,$$
     halving estimator MSE on quadratic objectives at equal forward evaluation count (`12` single draws vs `6` antithetic pairs) with finite-rank extra variance $O(1/D) = 1/1536 \approx 0.065\%$ (subject to non-conservative NLL check in `KG-SL3`).
   - **`Protected FisherGate` (`⧅` QR Nullspace):** On `L10..26` `{q_proj, o_proj, mlp.down_proj}` (`d_lora = 1,131,520`) and `143,360` (`87,040` on `L10..26`) continuous valves, project candidate ES step $\Delta W \mapsto \Delta W (I - U_k U_k^\top)$ orthogonal to top-$k$ `WT2-val` right singular directions ($U_k$ from Householder QR on calibration activations, `0` backprop) *before* committing `+0 B` `FT_PIWL` lattice snapping, bounding `WT2` drift without soft penalty leakage (`0` vs `P223a`'s `1350/13309`).
3. **(A.iii) `P223c` (`zed`) Count-Fixed Canonical Binary Float Reduction Trees:**
   - Standardize every `g=128` Hadamard dot product, `RMSNorm` variance sum ($d=1536 = 12 \times 128$), and $8 \times 8$ Cayley-Woodbury contraction in `SiliQuant`/`SiliNative` onto a **fixed-shape balanced binary reduction tree** (`tree_reduce_128`: `7` stages), eliminating CTA/warp reduction-order ULP divergence (`0`-ULP parity between CPU PyTorch Form A and `sm_86`/`AVX-512` Form B).

---

## 4. Part (B) — `SiliQwen 1.0-Loop` (`Moissanite-Labs/siliqwen` Opt-In `SiliLoop` Mode)

### 4.1 Architecture & Exact Loop Equations (`K = 1, 2, 3`)

Given standard `SiliQwen 1.0` layers $f_0, \dots, f_{27}$ ($h = 1536$, `12Q/2KV`, `d_h = 128`), designate the ultra-laminar mid-stack core **$\mathcal{L}_{\mathrm{loop}} = \{12, 13, 14, 15, 16, 17, 18\}$ (`7` physical layers)** where measured `Qwen2.5-1.5B` trajectory metrics attain their global calm minimum (`step_norm_rel = 0.2899..0.3579` Gen / `0.3067..0.3722` CD; `state_turn = 0.0412..0.0574` Gen / `0.0469..0.0610` CD):

1. **Frozen Pre-Loop State & `P223c` (`zed`) 1-Pass Frame Collapse:**
   Execute `embed + L0..11` once (`12/28 = 42.86%` layers). Store **`H_pre = h_{11} \in \mathbb{R}^{B \times T \times 1536}`** (plus `B_pre = [h_3, h_7, h_{11}]` if block residuals are enabled). By `P223c`'s static `loop` liveness rule (`x, x'` collapse to `1` persistent frame + `1` rotating previous-pass frame `prev_h`), total inter-pass residual state across arbitrary $K$ passes stays **`O(1)` in $K$** (`2` frames regardless of $K=2, 3, \dots$).
2. **`K=1` Bit-Exact Standard Equivalence:**
   When `num_passes = 1` (or `sili_loop_enabled=False`), skip `message_input` and `SiliLoopMessageGate`, running `L0..27` straight through: **output matches standard `SiliQwen 1.0` to `0.0` (`0`-ULP exact)**.
3. **Pass $p \in \{2, \dots, K\}$ Recurrent Update with Zero-Init `BF16` Rank-$r$ `tanh` Controllers:**
   Restart residual stream from `(H_pre, B_pre)` while retrieving 4 messages per loop layer $\ell \in \{12..18\}$ via `message_input` (`query [7, 4, 1536]` in `F32`) from pass $(p-1)$ block states, and apply `SiliLoopMessageGate` (rank $r \in \{16, 32\}$, stored in native **`BF16`**):
   $$z = W_{\mathrm{down}}\!\bigl([\mathrm{RMSNorm}(h);\; \mathrm{RMSNorm}(m)]\bigr) \in \mathbb{R}^{r},$$
   $$\tilde{h} = \bigl(1 - \tanh(W_{\mathrm{forget}} z)\bigr) \odot h + \tanh(W_{\mathrm{gain}} z) \odot m,$$
   initialized with $W_{\mathrm{forget}} = 0$, $W_{\mathrm{gain}} = 0$ so $\tilde{h} \equiv h$ at $t=0$ even for $K \ge 2$! (Total effective depth: **`28L` at `K=1`**, **`35L` at `K=2`**, **`42L` at `K=3`** at **`+0 B` bulk weights**).
4. **Explicit Spectral-Radius Contraction Guard $\rho(M_{\mathrm{loop}}) < 1$ (Curing `P223a` `L17` Sign-Flip Collapse):**
   Every pass transition $h^{(p)} = \mathcal{F}_{\mathrm{loop}}(h^{(p-1)}; H_{\mathrm{pre}})$ is guarded by FOUR composable invariants:
   - **(G-1) `S76` + `S96` Contractive Noise Bound:** Enforce loop Jacobian spectral radius proxy $\hat{\rho}(M_{\mathrm{loop}}) \le \rho_* = (\sqrt{5}-1)/2 \approx 0.6180$, guaranteeing per-pass quantization noise amplification $G_3(\rho) = 1 + \rho + \rho^2 \le 2.0$ (`G_3(3/5) = 49/25 = 1.96 <= 2`, vs `G_3(5/8) = 129/64 = 2.0156 > 2`).
   - **(G-2) `P224c` `RiccatiDecoupling` Lyapunov Damping:** Bound controller gain matrices via spectral-norm clamp $\|W_{\mathrm{forget}}\|_2 \|W_{\mathrm{down}}\|_2 \le \kappa_{\max} < 1$ and `tanh` saturation margin, ensuring diagonal layer dissipation dominates off-diagonal cross-pass message coupling (`unbounded_P_lyapunov_coercivity`).
   - **(G-3) `S164` Inter-Pass Divergence & Sign-Flip Guard:** Track per-layer pass cosine $\cos(h_\ell^{(p)}, h_\ell^{(p-1)})$ and step ratio $\eta_p = \|h^{(p)} - h^{(p-1)}\|_2 / \|h^{(p-1)}\|_2$; halt/damp (`beta_min = 11/20` projective carry) if $\eta_p \ge 3/2$ or exit layer `L18` exhibits `P223a`-style rank-1 sign inversion ($\cos < 0.75$).
   - **(G-4) `1.5B` Testbed `L17`/`L18` Repair Loop:** Because `SiliLoop` reproduces `Inkling-2-Mini`'s exact `[start, end)` loop structure + `BF16` `tanh` gates at `1.54B` (`~17x` smaller than `26.39B` `Inkling-2-Mini`, `< 3.5 GiB` VRAM), we can deliberately induce forced `K=4` collapse on `L18` and benchmark `P223a` `FP-Solve + S97 ⧅ QR nullspace` + `(G-1..3)` before touching 26B weights!

### 4.2 Exact Parameter & Memory Budgets (`SiliQwen 1.0` vs `SiliQwen-1.0-Loop` vs `Gemma-4-Loop`)

| Configuration | Effective Depth | Extra Bulk Params | Controller Params (Exact) | Controller `BF16` Bytes | Extra KV @ `T=4096` | Total RTX 3080 Peak VRAM Est. (`T=4096`) |
|---|---:|---:|---:|---:|---:|---|
| **`SiliQwen 1.0` Drop-In (`A_16` + `L0/L27 MXFP8`)** | `28L` (`K=1`) | `+0` | `0` | `0 B` | `0 B` (`112.0 MiB` base) | `~1.85–2.25 GiB` (`1,292.3 MiB` weights + KV + scratch) |
| **`SiliLoop` `L12..18` `1-Gate` Residual (`r=16`)** | `35L` (`K=2`) / `42L` (`K=3`) | `+0` | `698,880` (`7 * 98,304 + 10,752`) | `1.33 MiB` | `+28.0 MiB/pass` (`56.0 MiB` @ `K=3`) | `~2.15–2.65 GiB` (`<< 6.5 GiB` cap) |
| **`SiliLoop` `L12..18` `4-Gate` (`q,k,v,mlp`, `r=16`)** | `35L` / `42L` | `+0` | **`2,795,520`** (`7*4*4*16*1536 + 7*4*1536`) | **`5.33 MiB`** (`+0.18%` of `1.54B`) | `+28.0 MiB/pass` | `~2.20–2.70 GiB` (ES `2P=12` w/ `L0..11` hoist `< 4.8 GiB`) |
| **`SiliLoop` `L12..18` `4-Gate` (`q,k,v,mlp`, `r=32`)** | `35L` / `42L` | `+0` | **`5,548,032`** (`7*4*4*32*1536 + 7*4*1536`) | **`10.58 MiB`** (`+0.36%` of `1.54B`) | `+28.0 MiB/pass` | `~2.25–2.80 GiB` (`< 5.0 GiB` during ES) |
| **`Gemma-4 Form B` `L25..33` `3-Gate` (`q,mlp,ple`, `r=16`)** | **`44L` (`K=2`) / `53L` (`K=3`)** | `+0` (`579.7M` reused) | **`2,695,680`** (`9*3*4*16*1536 + 9*3*1536`) | **`5.14 MiB`** (`2-gate: 3.43 MiB`) | **`0 B` EXACT** (`shared_KV_{13,14}`) | **`~2.48–2.60 GiB` (`0 B` KV growth, CPU-PLE!)** |

*Check `SiliLoop` `4-Gate` math:* Each `Inkling2LoopMessageGate` has `down_proj` `[r, 2h]`, `forget_gate_proj` `[h, r]`, `gain_gate_proj` `[h, r]` = `r*(2h) + 2*(h*r) = 4*r*h` params. Across `7` layers $\times$ `4` gates (`r=16, h=1536`): `7 * 4 * 4 * 16 * 1536 = 2,752,512` + `message_input.query [7, 4, 1536] = 43,008` = **`2,795,520` params** (`5,591,040 B` `BF16` = `5.332 MiB`). At `r=32`: `5,505,024 + 43,008 = 5,548,032` params (`10.582 MiB`). At `Gemma-4 L25..33` (`9` layers, `h=1536`, `3` gates `q, mlp, ple`, `r=16`): `9 * 3 * 4 * 16 * 1536 + 9 * 3 * 1536 = 2,654,208 + 41,472 = 2,695,680` params (`5.142 MiB` `BF16`).

---

## 5. Falsifiable Stage-1 Kill Gates (`KG-SL1..KG-SL3`, `KG-G4L1..2`, `KG-3WAY`)

1. **`KG-SL1` (Drop-In Parity & `L0/L27` Cliff Protection — Part A):**
   - `K=1` `SiliQwen 1.0-Loop` (zero-init gates) achieves **`<= 1e-5` max abs logit diff** (`0.0` when loop bypass enabled) vs `SiliQwen 1.0` (`Qwen2ForCausalLM`), and upgrading `L0 + L27` to `MXFP8` (`+0.1835 bpw`) strictly reduces `Q1` Step-0 `WT2` PPL and `CD/GSM8K` NLL over uniform `Q0_Raw_A16` with `0` SECDED syndromes and `0` OOB groups (`FAIL` $\implies$ `KILL_FALSIFIED`).
2. **`KG-SL2` (`SiliLoop` Contraction, `L18` Cure & Reasoning Lift — Part B):**
   - Under `K=2, 3` (`35L–42L`) with `L0..11` hoisted ES + `Protected FisherGate` `⧅` QR nullspace (`||X_keep dW^T||_F / ||dW||_F <= 1e-6`), empirical return Jacobian proxy satisfies $\hat{\rho}(M_{\mathrm{loop}}) < 0.6180$ ($G_3 \le 2.0$), `L18` forced `K=4` repetition stays `<= 1.3%` (matching `P223a` target vs `95.3%` unguarded crash), peak VRAM `< 5.0 GiB` at `T=4096`, and `K=2` strictly improves `128`-item Countdown GT NLL by **`>= +0.02` nats** over `K=1` across `3/3` seeds (`FAIL` $\implies$ `KILL_FALSIFIED`).
3. **`KG-SL3` (`LOO-ROLL` Variance & `0`-ULP Canonical Reduction Tree):**
   - Equal-eval `LOO-ROLL` cuts ES gradient variance `>= 15%` vs matched antithetic `Plastic_PhiD_QMC` without `WT2 > +0.10` drift, AND `P223c` canonical binary float tree gives **`0` ULP drift** across CTA/warp configurations and Form A vs Form B (`FAIL` $\implies$ `KILL_FALSIFIED`).
4. **`KG-G4L1` & `KG-G4L2` (`T_{Inkling2 -> Gemma4}` `0 B`-KV `L25..33` Loop):**
   - **`KG-G4L1`:** `DynamicCache` / static KV arena allocates **`0 B` extra KV-cache memory** across `K=1, 2, 3` passes of `Gemma-4 L25..33` (`44L/53L`) with `< 3.5 GiB` total RTX 3080 VRAM (CPU-PLE resident).
   - **`KG-G4L2`:** Under `RiccatiDecoupling` + `4` sandwich norms + `c_l`, `K=2` preserves `WT2` drift `<= +0.05` nats and outperforms `K=1` on `128`-item Countdown/OOD reasoning (`>= +0.015` nats) (`FAIL` $\implies$ `KILL_FALSIFIED`).
5. **`KG-3WAY` (Honest Scope Limits & Functorial Obstruction Gate):**
   - Any implementation claiming `SiliLoop` matches `26.39B` `128`-expert `Inkling-2-Mini` parametric knowledge or `Gemma-4` `K=2,3` mutates `shared_KV_{13,14}` keys/values is **automatically rejected (`Law 5`)**; depth-looping strictly multiplies iterative reasoning compute (`+0 B` bulk weights), NOT conditional expert memory.
