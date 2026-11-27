# Mathematical Transition Functor: Qwen2.5-1.5B -> Gemma-4-E2B-it (`Track S182`)

*Saved pre-compaction checkpoint (2026-11-27 04:18 CST) — exact verified parameters & measured per-layer trajectories from `track-s179-lora-a16-tomography/cpu_prep_measurements.json`, `track-s182-gemma4-siliquant-s1/gemma4_cpu_prep_measurements.json`, and `Gemma4TextDecoderLayer.forward` (`transformers 5.24.0`).*

## 1. Exact Shared Invariants vs Divergent Operator Equations
- **Shared:** `hidden_size = 1536`, `rms_norm_eps = 1e-6`, `tie_word_embeddings = True`, `g = 128`-divisible 2D linears (`196/196` Qwen, `276/276` live Gemma-4).
- **Qwen2.5-1.5B (`28L` homogeneous Pre-Norm):** `12Q/2KV` (`d_h=128`), `attention_bias=True`, no `QK/V`-norm, no post-block norm, uniform SwiGLU `8960`, `rope_theta=1e6`.
  - Measured `step_norm_rel` (`general_8x256`): `[18.935, 1.684, 0.647, 0.551, 0.537, 0.463, 0.477, 0.459, 0.412, 0.381, 0.372, 0.380, 0.332, 0.334, 0.298, 0.293, 0.290, 0.329, 0.358, 0.444, 0.395, 0.493, 0.481, 0.458, 0.427, 0.406, 0.406, 0.960]`.
  - Measured `state_turn`: `L0=0.961`, min `L15..16=0.041`, `L27=0.614`.
  - `E_l = W_BF16 - W_A16`: `22` rank-`<=3` `q/k/v` needles (`cos_max_r4` up to `0.9009`), `rel_err = 0.0651`, `Block-H4` beats `RTN-4.5` by `1.7988x`.
- **Gemma-4-E2B-it (`35L` piecewise stratified Sandwich-Norm + Shared-KV + PLE):** `8Q/1KV`, `sliding_window=512` (`d_h=256`) + `full_attention` every 5th layer (`L4,9,14,19,24,29,34`, `d_h=512`), `num_kv_shared_layers=20` (`L0..14` private/store, `L15..34` reuse `q/o` only — `60` dead `k/v/k_norm` = `18.9M` pruned), `use_double_wide_mlp=True` (`6144` `L0..14` -> `12288` `L15..34`), `attention_bias=False`, `q_norm`/`k_norm`/`v_norm(with_scale=False)` (`scaling=1.0`), 4 sandwich RMSNorms + `layer_scalar` $c_\ell$, `final_logit_softcapping=30.0`, `hidden_size_per_layer_input=256` (`embed_tokens_per_layer` = `2.349B` / `4.375 GiB` -> CPU RAM exact lookup, `0 B` VRAM, `~18 KiB/tok` PCIe).
  - Measured `step_norm_rel` (`general_8x256`): `[1.334, 0.819, 0.873, 1.915, 0.897, 0.396, 0.434, 0.497, 0.548, 0.610, 1.038, 1.014, 1.344, 1.197, 2.047, 1.335, 0.459, 0.391, 0.420, 0.728, 0.935, 0.463, 0.511, 1.158, 0.772, 0.369, 0.349, 0.371, 0.413, 0.250, 0.119, 0.147, 0.196, 0.319, 2.541]`.
  - Measured `state_turn`: `L0=0.983`, `L13=0.941`, **`L14=0.998` (`90°` KV-store wall)**, **`L30=0.007` (`0.4°` ultra-laminar sanctuary)**, `L34=0.811`.
  - `E_l = W_BF16 - W_A16`: **`0` rank-4 needles (`cos_max_r4 <= 0.2367`)**, `rel_err = 0.0518–0.0519`, `Block-H4` beats `RTN-4.5` by **`2.5609x`** (up to `4.513x` `L14.v`) / `3.8248x` (`qmax=9`); est. GPU footprint `~2.47 GiB`.

## 2. Six-Component Functor `T = (T_Q, T_mem, T_prune, T_band, T_hoist, T_target)`
1. `T_Q`: `276/276` live 2D linears -> `SiliQuant A_16-BlockH4` (`g=128`, `0` SECDED); `layer_scalar` & 4 sandwich RMSNorms FP32.
2. `T_mem`: Pinned CPU-RAM lookup for `embed_tokens_per_layer` (`0 B` VRAM -> `~2.47 GiB` GPU; unlocks `Gemma-4-E4B-it` `8B` under `6.5 GiB` too).
3. `T_prune`: Drop `60` dead `k_proj/v_proj/k_norm` (`18.9M`) on `L15..34`.
4. `T_band`: Parameter-free `{l > l_KV_store : step_norm_rel(l) <= tau}` -> skips `L13–15` KV-store/MLP wall (where naive `L10..27` inverts at `0.8746x`) -> targets **`L16..33`** vs pure laminar sanctuary **`L25..33 + {L16..18, L21..22}`** (`step_norm_rel <= 0.55`, skipping `L20/L23` full-attention spikes).
5. `T_hoist`: Hoist `(h_15, shared_KV_0..14)` ONCE per batch across all `2P` ES draws (`45.7%` layers + `100%` KV projections skipped, `0.0` drift).
6. `T_target`: Drop Qwen-only `SVD-4` needle init; compare `q/o` vs `q/o + MLP down_proj` (`12,288` wide!) vs `PLE per_layer_projection` under `+0 B` in-loop `FT_PIWL` + `Plastic_PhiD_QMC` + multi-task OOD-safe fitness.

## 3. Underlying Aletheia Pattern (Predicts Inkling-2-Mini Next)
- **Norm-Sphere Projection Erases Lattice Needles:** Gemma-4 `QK/V`-Norm + sandwich norms (like `HoloSphere` `Cayley-SU(2)`) erase rank-1 weight needles -> `A_16-BlockH4` gain jumps `1.80x -> 2.56x–4.51x`.
- **Downstream Fan-Out Drives Turbulence Cliffs:** High-fan-out interfaces (`L0/L27` in Qwen; `L13/L14` 20-layer KV-store + `L15` 2x-MLP + 5-layer full-attn in Gemma-4; predicted `L5/L6`, `L17/L18` loop boundaries & `MXFP8 L20..23` in `Inkling-2-Mini`) create `step_norm_rel` walls; low-fan-out upper/mid valleys are the steerable zero-backprop ES manifold.

## 4. Active Autonomous Background Lanes (as of Pre-Compaction 04:18 CST)
- `s175f-qwen-finale` (`#4504`, `100%` Gemini + non-Claude `muse`/`mistral-large-4-0` audit -> public HF `ahrazzle/Qwen2.5-1.5B-Siliquant-A16-Wave22-Finale`; notify PI when LIVE on HF).
- `s180c-hoist-gpu-s1` (`#4496`, finishing CPU verification/report after GPU run).
- `s183b-inkling2-stream` (`#4498`, `Path A` deep local `Inkling-2-Mini` download + streaming `SiliQuant A_16 H1` + deep fusion plan; `Path C` dropped).
- `s168-d5-auditor` (`#4500`, external Delta-5 audit of `Track S168`).
- `kaizen-v7` (`#4506`, Cycle #7 rolling-window scan).
- **Hard Standing Rules:** `NO-CLAUDE-ON-RL-OR-INFERENCE`, NO hosted-Claude `429` auto-switch (stay on `gemini-4-hydrogen-xhigh`), `SOP-1..SOP-22` (`CS-01..CS-31`), primary focus now **Gemma-4 -> Inkling-2-Mini**.
