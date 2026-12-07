# Track S182 (`EXP-Q76a/b`) — CPU-Only Prep & Architecture Audit for Google `Gemma-4-E2B-it`

- **Track / Queue / Locked Preregistration:** `TRACK-S182` / `EXP-Q76a/b` / [`PREREG_W22_GEMMA4_SILIQUANT.json`](PREREG_W22_GEMMA4_SILIQUANT.json)
- **Prep Script & Measurements:** [`s182_gemma4_prep.py`](s182_gemma4_prep.py) (`SHA-256: 58f6d0608bfc47880de147f90f964b70d9159eca5957aa21f166e7c2b3c0a7b4`), [`gemma4_cpu_prep_measurements.json`](gemma4_cpu_prep_measurements.json) (`SHA-256: 0a0ee2c596a1793815c1e01568d1961713aa9763edda18fedb62e07007827037`), [`test_s182_prep.py`](test_s182_prep.py) (`6/6 OK`)
- **Governance & Execution Mode:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU allocation while `s180b` ran on RTX 3080; measurement wall `591.454 s = 9.86 min < 10 min`), `WEIGHTS = 0` inside `expedition/` (model cached strictly in the standard HF Hub cache under `HF_HUB_CACHE`), `0` SECDED syndromes, `0` OOB groups, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`.

---

## 1. HF API, Native `transformers` Support, & Exact Parameter Breakdown

1. **Openness & Native Support (`CS-04` Clean, Zero Gated Bypasses):**
   - `google/gemma-4-E2B-it`: `gated = False`, `private = False`, `license = apache-2.0`, `architectures = ["Gemma4ForConditionalGeneration"]`, snapshot `4adf15748de9e1a0097b6274cee9c15836c41c37` (`config.json` `1b28f3d2...`).
   - Total HF repo download: **`10,278,835,678 B` (`9.5729 GiB`)** (`model.safetensors`: `10,246,621,918 B = 9.5429 GiB`, single shard) vs **`830 GiB` free** on `/home` (`13%` used).
   - Environment `aletheia-gpu` venv (`$HOME/.venvs/aletheia-gpu/`) has `torch 2.15.0+cu132`, **`transformers 5.24.0`**, `hf_hub 2.4.0`, `safetensors 0.8.0`: `Gemma4ForConditionalGeneration`, `Gemma4Config`, `Gemma4TextModel`, `Gemma4ForCausalLM`, and `Gemma4Processor` are **natively built in** (`0` adapters or upgrades needed).
2. **Exact `2,011`-Tensor / `5,123,178,979`-Parameter Breakdown (`model.safetensors`):**

| Component | Tensors | Parameters | % Total | BF16 (`GiB`) | Role / Placement for `< 6.5 GiB` GPU |
|---|---:|---:|---:|---:|---|
| `text_ple_embed_table` (`embed_tokens_per_layer`) | `1` | `2,348,810,240` | `45.85%` | `4.3750` | Pure token-ID lookup `[262144, 8960]` -> **CPU RAM exact BF16 lookup** (`0` rounding confound, `0 B` VRAM!) |
| `text_live_mlp_linear` (`35 x 3` live) | `105` | `1,557,135,360` | `30.39%` | `2.9004` | `L0..14`: `6144` wide (`424.7M`); `L15..34`: double-wide `12288` (`1.132B`) -> **`A_16-BlockH4` GPU** |
| `text_token_embed_tied_lm_head` | `1` | `402,653,184` | `7.86%` | `0.7500` | Tied `[262144, 1536]` + `final_logit_softcapping = 30.0` -> **GPU BF16 (`0.75 GiB`)** |
| `audio_tower` + `embed_audio` | `752` | `307,184,384` | `6.00%` | `0.5722` | Skipped for text-only `EXP-Q76` (`Gemma4TextModel` / `Gemma4ForCausalLM`) |
| `text_live_attn_linear` (`100` live) | `100` | `278,396,928` | `5.43%` | `0.5186` | `L0..14`: `q,k,v,o` (`60`); `L15..34`: **`q,o` only** (`40`) -> **`A_16-BlockH4` GPU** |
| `vision_tower` + `embed_vision` | `659` | `168,544,704` | `3.29%` | `0.3139` | Skipped for text-only `EXP-Q76` |
| `text_ple_projections` (`71` live) | `71` | `41,287,680` | `0.81%` | `0.0769` | `per_layer_model_projection [8960,1536]` + `35x2` layer gates/projs -> **`A_16-BlockH4` GPU** |
| `text_dead_kv_shared_ignored` | `60` | `18,880,512` | `0.37%` | `0.0352` | Unused `L15..34` `k_proj, v_proj, k_norm` ignored via `_keys_to_ignore_on_load_unexpected` |
| `text_live_norms_and_scalars` | `262` | `285,987` | `0.01%` | `0.0005` | `RMSNorm` + `layer_scalar` buffers (`with_scale=False` on `v_norm`) |
| **Total (`2,011` BF16 Tensors)** | **`2,011`** | **`5,123,178,979`** | **`100.00%`** | **`9.5427`** | Effective live text params = **`2,279,759,139` (`2.28B`)**; live 2D linears = **`276` (`1.877B`)** |

3. **RTX 3080 (`8,192 MiB`, `< 6,656 MiB` Cap) VRAM Roofline:**
   - Full multimodal BF16: `10,285.13 MiB` (**OOM**); Text-only BF16: `9,377.75 MiB` (**OOM**); `A_16 4.5 bpw` + GPU BF16 PLE: `6,952.47 MiB` (**> `6.5 GiB` cap**).
   - **`A_16-BlockH4 4.5 bpw` + GPU 4-bit PLE:** **`3,659.67 MiB`** (`PASS`); **`A_16-BlockH4 4.5 bpw` + CPU-resident exact BF16 PLE lookup:** **`2,472.47 MiB`** (`PASS`, **`0`** rounding error, immune to `W9-OBS-4` offload confound!).

---

## 2. Full 35-Layer Architecture Map & Surprises Uncovered (`Gemma-4-E2B-it`)

1. **All `276 / 276` Live Text 2D Linears Are `100%` `SiliQuant A_16-BlockH4` Compatible:** Every `in_features` in `{256, 1536, 2048, 4096, 6144, 12288}` satisfies `K % 128 == 0`, `K % 16 == 0`, `K % 4 == 0`, and every `out_features` satisfies `M % 16 == 0`.
2. **Structural Transition at Layer `15` (`num_kv_shared_layers = 20`, `use_double_wide_mlp = True`):**
   - `L00..L14`: `sliding_attention` (`head_dim = 256`, `q/o` `2048`, `k/v` `256`, `r=4` LoRA `d = 43,008`) interleaved `4:1` with `full_attention` at `L04, L09, L14` (`global_head_dim = 512`, `q/o` `4096`, `k/v` `512`, `d = 61,440`), `mlp = 6144`. **`L13` (sliding) and `L14` (full)** are the two KV **`store`** producers.
   - `L15..L34`: `kv_sharing_mode = "reuse"` — `Gemma4TextAttention` instantiates **ONLY `q_proj` and `o_proj`** (`d = 28,672` sliding, `45,056` full at `L19, L24, L29, L34`), while MLP doubles to `intermediate_size = 12288` (`56.623M`/layer). `60` residual `k_proj/v_proj/k_norm` tensors in `model.safetensors` are dead weights ignored at load.
3. **35-Layer CPU BF16 Trajectory Discovery (`220.161 s` — `S172` General `8x256` & `S175d` Countdown-16):**
   - Cross-task Spearman correlation across all `35` layers: **`step_norm_rel` $\rho = +0.9972$**, **`state_turn` $\rho = +0.9980$**.
   - **Critical Obstruction Found Before GPU Run — Naive `L10..27` Mid-Stack Inverts (`0.8746x` Gen / `0.8217x` CD):** Unlike `Qwen2.5-1.5B`'s clean symmetric U-shape, `Gemma-4-E2B-it` has a **sharp mid-network phase-transition cliff right at `L10..L15`** peaking at the KV-store producers `L13` (`step_norm_rel = 1.1969`, `state_turn = 0.9412`), `L14` (`2.0466` Gen / `2.1610` CD, `state_turn = 0.9978`), and `L15` (`1.3355`, `state_turn = 0.8232`)!
   - **True Laminar Valley (`L16..L33`, `18L`, `d = 565,248`):** Downstream of the `L14/L15` KV-store transition and before the `L34` exit cliff (`2.5414` Gen / `1.7701` CD), `L16..L33` drops to `mean step_norm_rel = 0.4649` Gen (`0.4437` CD) vs `1.1082` Gen (`1.0607` CD) on the `17` cliff+transition layers (`L00..15, L34`) — a **`2.3839x` Gen / `2.3903x` CD** cliff ratio (**`3.6462x`** `state_turn`)! Taking the `S172` **`Lowest-17`** layers (`[5,6,7, 16,17,18, 21,22, 25..33]`, `d = 546,816`) widens this to **`3.2662x` Gen / `3.2811x` CD** (`8.7709x` `state_turn`), and `L25..L33` reaches **`3.3741x` / `3.4080x`** (`12.2926x` `state_turn`).

| Band / Layer Group (`35L`) | Count | KV / MLP Regime | Gen `step_norm_rel` | CD `step_norm_rel` | Gen `state_turn` | Cliff / Valley Ratio (`Gen` / `CD`) |
|---|---:|---|---:|---:|---:|---:|
| Entry Edge (`L00..L04`) | `5` | Indep KV / `6144` MLP | `1.1675` | `1.1478` | `0.5210` | `2.51x` / `2.59x` vs `L16..33` |
| Early Calm (`L05..L09`) | `5` | Indep KV / `6144` MLP | `0.4971` | `0.4695` | `0.1289` | `1.07x` / `1.06x` vs `L16..33` |
| **KV-Store Transition (`L10..L15`)** | **`6`** | **`L13/L14` KV Store + `L15` `2x` MLP** | **`1.3292`** | **`1.3458`** | **`0.7867`** | **`2.86x` / `3.03x` vs `L16..33`** |
| **Laminar Valley (`L16..L33`, Primary)** | **`18`** | **KV-Reuse (`q,o`) + `12288` MLP** | **`0.4649`** | **`0.4437`** | **`0.1518`** | **Baseline (`1.00x`)** *(excl. `L19,20,23,24`: `0.3411` -> `3.13x`)* |
| **Deep Valley (`L25..L33`)** | `9` | KV-Reuse (`q,o`) + `12288` MLP | `0.2813` | `0.2666` | `0.0344` | **`3.3741x`** / **`3.4080x`** vs rest |
| Exit Cliff (`L34` + `norm`) | `1` | Final `full_attention` + `norm` | `2.5414` | `1.7701` | `0.8107` | `5.47x` / `3.99x` vs `L16..33` |

---

## 3. CPU-Only `SiliQuant A_16-BlockH4` & `E_l = W_BF16 - W_A16` Residual Check (`5` Layers, `16` Matrices)

Measured on CPU (`365.373 s`) across `L00` (early sliding), `L04` (first full), `L14` (KV-store full), `L19` (mid KV-reuse full), and `L34` (exit full) at `g=128`, `R^2 = 5213` (`4.5 bpw` nominal):

- **`0` SECDED Syndrome Errors & `0` OOB Groups** across all `16` quantized matrices (`rel_err = 0.0518–0.0519` uniformly).
- **`SiliQuant A_16-BlockH4` Beats `RTN-4.5`:** **`2.5609x`** lower mean Frobenius MSE vs matched `RTN qmax=11` (`2.152x` at `L19.o_proj` to **`4.513x`** at `L14.v_proj`) and **`3.8248x`** lower mean MSE vs strict `<= 4.5 bpw` `RTN qmax=9` (`3.213x` to **`6.732x`** at `L14.v_proj`).
- **Crest Compression & Rank-4 Residual Check:** `Block-H4` compresses mean groupwise crest factor (`3.11 -> 2.89`, peaking **`4.162 -> 3.170`** on `L14.v_proj`). Rank-4 residual alignment `cos_max_r4` stays strictly isotropic (`mean = 0.1565`, `max = 0.2367`, `stable_rank = 26.03..371.57`, **`0` low-rank needle spikes $\ge 0.45$**), corroborating `Track S181` that `Qwen2.5-1.5B`'s `22` spikes arose from `SharedNorm/QuadLPT` column scaling whereas uniform `A_16-BlockH4` preserves an isotropic `E_l` spectrum.

| Layer.Proj | Regime | Shape | `rel_err` | `cos_max_r4` | `stable_rank` | `RTN(q=11) / A16` | `RTN(q=9) / A16` | `Crest raw -> H4` |
|---|---|---|---:|---:|---:|---:|---:|---|
| `L00.q_proj` / `o_proj` | `slid`, `indep` | `[2048,1536]` / `[1536,2048]` | `0.0519` / `0.0518` | `0.1748` / `0.1456` | `103.3` / `156.6` | `2.208x` / `2.209x` | `3.304x` / `3.300x` | `2.915->2.851` |
| `L00.k_proj` / `v_proj` | `slid`, `indep` | `[256,1536]` | `0.0519` / `0.0518` | `0.1880` / `0.2126` | `96.0` / `47.9` | `2.200x` / `2.422x` | `3.289x` / `3.616x` | `3.032->2.898` (`v`) |
| `L04.q_proj` / `o_proj` | `full`, `indep` | `[4096,1536]` / `[1536,4096]` | `0.0518` / `0.0518` | `0.1283` / `0.1940` | `193.0` / `43.3` | `2.548x` / `2.205x` | `3.803x` / `3.294x` | `3.096->2.903` (`q`) |
| `L04.k_proj` / `v_proj` | `full`, `indep` | `[512,1536]` | `0.0519` / `0.0518` | `0.1505` / `0.2073` | `157.6` / `34.9` | `3.210x` / `2.662x` | `4.801x` / `3.963x` | `3.380->2.967` (`k`) |
| `L14.q_proj` / `o_proj` | `full`, **`store`** | `[4096,1536]` / `[1536,4096]` | `0.0518` / `0.0518` | `0.1256` / `0.1285` | `232.5` / `115.1` | `2.626x` / `2.165x` | `3.920x` / `3.237x` | `3.177->2.922` (`q`) |
| `L14.k_proj` / `v_proj` | `full`, **`store`** | `[512,1536]` | `0.0518` / `0.0518` | `0.1576` / **`0.2367`** | `125.2` / `26.0` | `2.679x` / **`4.513x`** | `4.011x` / **`6.732x`** | **`4.162->3.170`** (`v`) |
| `L19.q_proj` / `o_proj` | `full`, `reuse` | `[4096,1536]` / `[1536,4096]` | `0.0518` / `0.0518` | `0.1222` / `0.1283` | `247.4` / `212.6` | `2.461x` / `2.152x` | `3.671x` / `3.213x` | `3.046->2.894` (`q`) |
| `L34.q_proj` / `o_proj` | `full`, `reuse` | `[4096,1536]` / `[1536,4096]` | `0.0518` / `0.0518` | `0.1023` / `0.1014` | `371.6` / `240.7` | `2.272x` / `2.444x` | `3.394x` / `3.649x` | `2.979->2.870` (`q`) |

---

## 4. Locked Live RTX 3080 Kill Gates (`EXP-Q76a/b`, Post-`s180b`)

All thresholds, disjoint seeds (`[1751, 1752, 1753]`), CPU-PLE policy, `0 B` backprop, and `0`-SECDED checks are locked in [`PREREG_W22_GEMMA4_SILIQUANT.json`](PREREG_W22_GEMMA4_SILIQUANT.json):

1. **`KG-GM1` (`35L` Laminar Cliff Ratio & Valley Advantage):** Replicate `step_norm_rel` cliff ratio `>= 2.00x` (`L00..15,L34` vs `L16..33`) and `>= 2.80x` (`Lowest-17`) on live `SiliQuant A_16-BlockH4` (`Spearman >= 0.95` vs CPU BF16), and verify `GM_Valley_InLoop_PIWL` outperforms `GM_Uniform_35L` and `GM_Cliff_Control_17L`.
2. **`KG-GM2` (`SiliQuant A_16-BlockH4` Beats `RTN-4.5` `< 6.5 GiB` VRAM `0` SECDED):** `B0_Gemma4_A16_BlockH4` strictly beats `RTN-4.5` (`qmax=11` & `qmax=9`) on WikiText-2 test NLL/KL, Countdown zero-shot GT NLL, and weight MSE (`<= A_16-Axis`), with `0` SECDED syndromes, `0` OOB groups, and live peak VRAM `< 6.5 GiB` (`< 6,656 MiB`).
3. **`KG-GM3` (Mid-Stack `+0 B` In-Loop `FT_PIWL` `LoRA-ES` + `Plastic_PhiD_QMC` Beats Frozen Base):** `GM_Valley_InLoop_PIWL_PhiD` (`L16..33` `q,o`, `d=565,248`, `Block-64` $\phi_{64}$ QMC, `0` continuous inference sidecar; amenable to `S180c` frozen-prefix hoisting of `L00..15` hidden states + `L13/L14` `shared_kv_states` across all `2P` ES perturbations) strictly beats `B0_Gemma4_A16_BlockH4` on `128`-item Countdown verified GT NLL across **`3/3` seeds** (95% bootstrap CI > `0`), Pass@1 $\ge$ base, WT2 drift $\le +0.15$ nats, `0` SECDED syndromes, `0 B` backprop, `< 6.5 GiB` VRAM, and `<= 12 min` (`720 s`) per GPU run.
