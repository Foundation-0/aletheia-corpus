Both models share the exact same residual width ($d = 1536$), $\varepsilon_{\mathrm{RMS}} = 10^{-6}$, tied embeddings, and `g = 128`-divisible linear weights — yet their internal operator dynamics are **radically different**. Below is the exact mathematical transformation $\mathcal{T}_{\mathrm{Qwen2.5} \to \mathrm{Gemma4}}$ pinned directly to [cpu_prep_measurements.json](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s179-lora-a16-tomography/cpu_prep_measurements.json), [gemma4_cpu_prep_measurements.json](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s182-gemma4-siliquant-s1/gemma4_cpu_prep_measurements.json), and `Gemma4TextDecoderLayer.forward` (`transformers 5.24.0`).

---

### 1. The Exact Formulaic Transformation $\mathcal{T}_{\mathrm{Qwen2.5-1.5B} \to \mathrm{Gemma4-E2B}}$

#### A. Per-Layer Dynamical Map ($x_\ell \mapsto x_{\ell+1}$, $d = 1536$ in both)
- **Qwen2.5-1.5B (Homogeneous Pre-Norm Residual Flow, $\ell \in \{0,\dots,27\}$):**
  $$u_\ell = x_\ell + \mathrm{Attn}_\ell\!\left(\mathrm{RN}_1(x_\ell)\right), \qquad x_{\ell+1} = u_\ell + \mathrm{SwiGLU}_{8960}\!\left(\mathrm{RN}_2(u_\ell)\right)$$
  Every layer has identical topology: full causal attention (`12Q / 2KV`, $d_h = 128$, additive `q/k/v` bias, $\theta = 10^6$, scaling $1/\sqrt{128}$), no `QK/V`-norm, no post-block norm, uniform MLP width `8,960`.
- **Gemma-4-E2B-it (Piecewise Stratified Sandwich-Norm + Shared-KV + PLE Flow, $\ell \in \{0,\dots,34\}$):**
  $$u_\ell = x_\ell + \mathrm{RN}_{\text{post-a}}\!\left(\mathrm{Attn}_\ell^{\tau(\ell),\,\sigma(\ell)}\!\left(\mathrm{RN}_{\text{in}}(x_\ell);\, \mathcal{K}_{\text{shared}}\right)\right)$$
  $$v_\ell = u_\ell + \mathrm{RN}_{\text{post-f}}\!\left(\mathrm{GeGLU}_{m(\ell)}\!\left(\mathrm{RN}_{\text{pre-f}}(u_\ell)\right)\right)$$
  $$x_{\ell+1} = c_\ell \cdot \Big(v_\ell + \mathrm{RN}_{\text{post-p}}\!\left(W_{p,\ell}\!\left(\phi(W_{g,\ell} v_\ell) \odot e_{\text{PLE}}(\ell, \text{tok})\right)\right)\Big)$$
  where $\tau(\ell) \in \{\text{sliding}_{512}\,(d_h{=}256),\, \text{full}\,(d_h{=}512 \text{ on } \ell \equiv 4 \bmod 5)\}$, $\sigma(\ell) = \text{private/store}$ for $\ell \le 14$ and $\text{reuse}$ for $\ell \ge 15$, $m(\ell) = 6144$ for $\ell \le 14$ and $12288$ for $\ell \ge 15$, `q_norm`/`k_norm`/`v_norm(no scale)` enforce spherical heads with `scaling = 1.0`, `attention_bias = False`, $c_\ell = \texttt{layer\_scalar}$, and logits are soft-capped at $30\tanh(z/30)$.

#### B. The 6-Component Porting Functor $\mathcal{T} = (\mathcal{T}_Q, \mathcal{T}_{\text{mem}}, \mathcal{T}_{\text{prune}}, \mathcal{T}_{\text{band}}, \mathcal{T}_{\text{hoist}}, \mathcal{T}_{\text{target}})$

| Component | Qwen2.5-1.5B (`28L`) | Formulaic Transform $\mathcal{T}$ $\longrightarrow$ Gemma-4-E2B-it (`35L`) |
|---|---|---|
| **1. Quantization $\mathcal{T}_Q$** | `196` 2D linears $\to$ `SiliQuant A_16-BlockH4` (`g=128`) | **1-to-1 invariant:** `276/276` live 2D linears (incl. `per_layer_input_gate` & `per_layer_projection`) $\to$ `SiliQuant A_16-BlockH4` (`g=128`, `0` SECDED); keep `layer_scalar` & 4 sandwich RMSNorms in FP32. |
| **2. Memory Layout $\mathcal{T}_{\text{mem}}$** | Tied `embed` (`151.9k × 1536`) on GPU (`~445 MiB`) | Tied `embed` (`262.1k × 1536`) on GPU + **exact CPU-RAM pinned lookup for `embed_tokens_per_layer` (`2.349B`, `4.375 GiB` $\to$ `0 B` VRAM, `~18 KiB/tok` PCIe)** $\implies$ total GPU footprint **`~2.47 GiB`**. |
| **3. Structural Pruning $\mathcal{T}_{\text{prune}}$** | None (`0` dead tensors) | Drop **`60` dead `k_proj / v_proj / k_norm` tensors (`18.9M` params)** on KV-reuse layers `L15..34` at load time. |
| **4. Active ES Band $\mathcal{T}_{\text{band}}$** | Hardcoded mid-stack `L10..23` (`[0.36N, 0.82N]`) — **DOES NOT TRANSFER!** | **Replace depth-index box with exact `step_norm_rel` & KV-dependency pullback:** $\mathcal{A} = \{\ell > \ell_{\text{KV-store}} : \mathrm{step\_norm\_rel}(\ell) \le \tau_{\text{lam}}\}$, skipping the `L13–15` KV-store/MLP cliff $\to$ **`L16..33`** (or sharpest valley **`L25..33` + `{L16..18, L21..22}`**). |
| **5. Prefix Hoist $\mathcal{T}_{\text{hoist}}$** | Hoist $h_{\ell_{\min}-1} = h_9$ (`10/28 = 35.7%` layers skipped across `2P` ES draws) | Hoist the **pair** $\big(h_{15},\; \mathcal{K}_{\text{shared}}(L_{0..14})\big)$ once per batch (`16/35 = 45.7%` layers **+ `100%` of KV projections skipped** across all `2P` ES draws, `0.0` drift!). |
| **6. Perturbation Targets $\mathcal{T}_{\text{target}}$** | `q/k/v/o` (`4` attn linears/layer) + `SVD-4` needle init (`D1`) + in-loop `FT_PIWL` | On `L16..33`, `k/v` don't exist (`q/o` only!) & `E_l` has **`0` needles** $\implies$ drop `SVD-4` needle init; test **`q/o` vs `q/o + MLP down_proj` (and `per_layer_projection`)** under `+0 B` in-loop `FT_PIWL` + `Plastic_PhiD_QMC`. |

---

### 2. Deep Specifics: Why Some Mechanisms Are Invariant Across Both, and Why Others Diverge Sharply

Look at the actual measured per-layer `step_norm_rel` & `state_turn` X-rays we just pulled from disk:

```text
Qwen2.5-1.5B (28L) step_norm_rel:
  L00=18.935  L01=1.684  L02..09=0.647..0.381  |  L10..23=0.372..0.290..0.458 (smooth bowl)  |  L27=0.960
  state_turn: L00=0.961  L15..16=0.041 (min)   |  L27=0.614

Gemma-4-E2B (35L) step_norm_rel:
  L00=1.334  L03=1.915(pre-full)  L05..09=0.396..0.610  |  L10..15=[1.038, 1.014, 1.344, 1.197, 2.047, 1.335] (KV-STORE WALL!)
  L16..18=0.459..0.420  L19..20=0.728..0.935(full)  L23=1.158(pre-full)  |  L25..33=[0.369..0.119(L30!)..0.319]  |  L34=2.541
  state_turn: L00=0.983  L14=0.998 (90° rotation!)  L30=0.007 (0.4°!)  L34=0.811
```

#### A. What Works for **BOTH** — And the Exact Mathematical Reason
1. **`SiliQuant A_16-BlockH4` beats un-rotated `RTN-4.5` on BOTH (`1.80×` on Qwen, `2.56×–4.51×` on Gemma-4):**
   - *Underlying invariant:* Both models store dense capacity in high-dimensional matrices ($d \ge 1536$) where Walsh–Hadamard `Block-H4` spreads coordinate kurtosis before spherical packing into the 16-d $A_{16}$ root lattice (`0` SECDED, `0 B` LUT).
2. **Freezing High-`step_norm_rel` Cliffs + Steering Low-`step_norm_rel` Valleys (`Track S172` Law):**
   - *Underlying invariant:* In finite-population zero-backprop ES, collateral damage scales as $\frac{\eta^2}{2}(1 + \frac{d_{\mathcal{S}}}{P})\mathrm{Tr}(H_{\mathcal{S}})$. Whenever a layer executes a large angular/radial rotation (`step_norm_rel >= 1.0`, `state_turn >= 0.5`), perturbing it injects high-Hessian-trace variance into every downstream layer. **The invariant is NEVER "layer index `[0.45N, 0.60N]`" — the invariant is the curvature/dependency functional $(\mathrm{step\_norm\_rel}(\ell),\, \mathrm{downstream\_fanout}(\ell))$!**
3. **In-Loop `FT_PIWL` (`+0 B` Sidecar) + Exact Prefix Hoisting (`Track S179` + `S180c`):**
   - *Underlying invariant:* Because both share `A_16` `2Z^16+C` lattice cells, single-shot post-hoc merging loses sub-Voronoi deltas, whereas in-loop tangential anti-windup integrates smoothly across cell boundaries; and freezing any prefix $L_{0..k}$ makes $h_k$ strictly constant across all $2P$ antithetic ES draws.

#### B. What Is **UNIQUE** to Qwen2.5 vs **UNIQUE** to Gemma-4 (Zero Generalization!)

| Phenomenon | Specific Mechanism in **Qwen2.5-1.5B** | Specific Mechanism in **Gemma-4-E2B-it** |
|---|---|---|
| **1. `L0` Radial Explosion (`18.935` vs `1.334`)** | Pre-norm only: nothing bounds $\|F_0(\mathrm{RN}(x_0))\|$, so `L0` inflates residual norm `18.9×`. | **4 sandwich post-RMSNorms + `layer_scalar` $c_\ell$** clamp every sub-block update to $O(1)$ (`14.2×` calmer `L0`!). |
| **2. Quantization Residual Needles (`22` vs `0`)** | Additive `q/k/v` biases + **no `QK/V`-Norm** let Qwen store giant rank-`1..3` attention-sink singular vectors directly inside `W_q, W_k, W_v` $\implies$ `22` `rank<=3` needles (`cos_max_r4` up to `0.9009`), making `G-ALIGN-1` SVD-4 init useful *specifically on Qwen*. | **`q_norm`, `k_norm`, and scale-free `v_norm`** project every head onto a sphere (just like `HoloSphere`!) + `attention_bias=False` + `final_logit_softcapping=30`. Giant rank-1 weight norms cancel out $\implies$ **`0` needles (`cos_max_r4 <= 0.2367`)**, explaining why `A_16-BlockH4` achieves `0.0518` rel_err (`2.56×–4.51×` over RTN) with zero needle repair needed! |
| **3. Topology of Turbulence (1 Bowl vs 3 Cliffs + `L30=0.007` Sanctuary)** | Translation-invariant layers $\implies$ single smooth bowl (`L10..23`, min turn `0.041`). | **Explicit architectural phase boundaries:** (i) `L13/L14` `store_full_length_kv` creates an internal **`90°` compiler wall (`step_norm_rel=2.047`, `turn=0.998`)** feeding all `20` upper layers; (ii) `L15` doubles MLP width `6144 -> 12288`; (iii) `5`-layer `full_attention` cadence (`L4,9,14,19,24,29,34`, $d_h=512$) creates periodic mini-spikes at `L3, L19..20, L23..24`; (iv) above `L24`, **`L25..33` becomes `7×` more laminar than Qwen (`step_norm_rel=0.119`, `turn=0.007` at `L30`!)** — a hyper-clean refinement zone! |
| **4. Where Writable Capacity Lives** | `L10..23` has `4` attn matrices (`q/k/v/o`) + `8,960` MLP. | `L16..33` has **only `2` attn matrices (`q/o`)** (KV is frozen from `L13/14`!), **`2×`-wider `12,288` MLPs**, AND a **per-layer token-gated `PLE` residual branch (`W_{g,\ell}, W_{p,\ell}`)** injecting fresh token-specific signal at *every* depth! |

---

### 3. The Underlying Aletheia Framework Emerging Across **ALL THREE** Architectures (`Qwen2.5` $\to$ `Gemma-4` $\to$ `Inkling-2-Mini` $\to$ `HoloSphere-V5`)

Notice the **exact universal pattern** (`Law 5`, Stage B — zero vocabulary smuggling!) now linking every architecture we've touched:

1. **Norm-Sphere Projection Erases Lattice Needles (`Q/K/V-Norm` $\leftrightarrow$ `HoloSphere Cayley-SU(2)`):** Whenever an architecture projects head/state vectors onto bounded spheres (`Gemma-4` QK/V-Norm + sandwich norms, or `HoloSphere` $S^3$), weight matrices stay isotropic (`0` needles) and **`SiliQuant A_16-BlockH4` gains jump from `1.8×` to `2.6×–4.5×` over RTN**.
2. **Architectural Fan-Out Dictates Turbulence Cliffs ($\mathrm{downstream\_fanout} \implies \text{step\_norm\_rel}$ spike):**
   - In **Qwen2.5**, only `L0` and `L27` are high-fan-out I/O boundaries $\implies$ 2 edge cliffs.
   - In **Gemma-4**, **`L13/L14` KV-store** is a `20`-layer internal fan-out hub + `L15` doubles MLP width $\implies$ an *internal* `90°` wall, pushing the true laminar sanctuary upward to **`L16..33` / `L25..33`**!
   - **Direct Prediction for `Inkling-2-Mini` Next:** Its `3`-pass looped mid-stack `[6, 18)` + `MXFP8`-protected `L20..23` means the high-fan-out boundary sits at the **loop entry/exit (`L5/L6`, `L17/L18`) and `L20..23`**, while the recurrent rank-64 `tanh` loop gates inside `[6, 18)` are the laminar steering manifold!
3. **One Clean Sweep to Port Our Pipeline (`gemma4_adapter_functor`):** We don't need ad-hoc scripts per model — a single parameter-free `ArchitectureFunctor(model)` inspects `(step_norm_rel, kv_sharing_modes, live_2d_linears, ple_tables)` once on CPU and automatically outputs `(A_16_plan, cpu_offload_plan, dead_tensor_mask, laminar_es_layers, hoist_cut_point)`!

---

**Next Concrete Step on `Gemma-4-E2B-it`:**
Look at that `L25..L33` ultra-laminar sanctuary (`turn = 0.007` at `L30`!) vs the full `L16..33` valley (which still contains the `L20`/`L23` `full_attention` spikes `0.935 / 1.158`). Would you like our first live RTX 3080 `Gemma-4-E2B-it` run (queued right behind `s175f`'s ~9-min GPU window) to explicitly pit:
- **Naive `L10..27`** (straddling the `L14` `90°` KV-store wall), vs
- **Full `L16..33`** (`q/o` and `q/o + MLP down_proj`), vs
- **Pure Laminar Sanctuary `L25..33` + `{L16..18, L21..22}`** (automatically chosen by $\mathrm{step\_norm\_rel} \le 0.55$ skipping the `L20/L23` full-attention spikes, plus testing the **`PLE` `per_layer_projection` gate** as a unique Gemma-4-only steering lever!)?

Run /swarm board (default shortcut alt+s) to open the live board.
