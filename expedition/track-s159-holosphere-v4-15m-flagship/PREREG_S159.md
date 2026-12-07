# Preregistration — Track S159 (`EXP-Q41`): Flagship `15M` Zero-HBM-Vocab `HoloSphere-V4` `19.66M`-Token Training Run & `SOP-13` Candidate Export

- **Protocol ID:** `PREREG-S159`
- **Track / Experiment:** `Track S159` / `EXP-Q41`
- **Date Locked (Pre-GPU Execution):** `2026-11-26`
- **Hardware Target:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`GA104M`, `sm_86`, `8 GiB` GDDR6, `nvcc 13.4.92`, serialized via Ring-0 `mlos gpu-lease --mode train`).
- **Telemetry & Energy Policy:** `energy_power_status = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"` — ZERO uncontrolled laptop power or energy claims (`mJ/tok`, `W`, `RAPL`, `NVML`, `nvidia-smi` draw, `tok/J`) are measured, persisted, or claimed anywhere in receipts, reports, or Hugging Face staging cards.
- **Weight-Hygiene Invariant:** `WEIGHTS = 0` inside `expedition/`; all `.pt` and `SOP-13` `model.safetensors` files are staged strictly outside `expedition/` under `<EXTERNAL_HF_RELEASES_DIR>/holosphere-v4-monarch2-sm86-15m/` (and temporary training checkpoint outside `expedition/`). Zero HF uploads occur during `Track S159`.

---

## 1. Scientific Hypothesis & Controlled Protocol

Replacing the dense `260 x 512` (`133,121`-parameter, `A_16`-packed HBM output vocabulary table) LM head of flagship `15M` `Row3_HoloSphereV3_UnifiedCellOp` with the `16,896 B` (`8,448`-parameter FP16) CTA-SMEM-resident **2-Stage Monarch-`16x16` + `512 B` Byte-Unigram Bias + `FWHT_256 x bent4`** head (`HoloSphere-V4`, achieving **`0 B` HBM input vocab table AND `0 B` HBM output vocab table**, `15,110,144` total parameters) trained end-to-end with Step-0 `[16, 11, 4]` `A_16 Block-H4` SECDED QAT on the exact `600`-step (`19,660,800`-token) flagship corpus protocol will:
1. Beat the recorded `Row0_RoPE_nGPT` FlashAttn baseline across all three held-out horizons (`T = 512, 2048, 8192`) by **`>= 0.50 BPB`** while staying within **`<= 0.25 BPB`** of the dense-head `Row3_HoloSphereV3` flagship at `T = 8192`; and
2. Export cleanly to `SOP-13` `model.safetensors` with **`0 / 936,960`** `[16, 11, 4]` `A_16` syndrome errors across all `54` packed linear layers, **`< 1e-4`** export and bare-metal `sm_86` logit parity (`64/64` exact greedy tokens), and live **`16/16` single-bit SEC heal (`0.0` logit drift) + `1/1` mid-generation 2-bit DED `Weft` `16 B` `Pi_{t0}` rollback (`0.0` state drift, `64/64` exact recovered tokens)**.

### Locked Exact Protocol Match (Identical to `holosphere-v3-flagship-corpus` `Row0` / `Row3`)
- **Corpus:** `holosphere-v3-flagship-corpus` (`manifest_sha256 = 280ff5af8bdac00b5db5d9b0dea7e57c05e4c854b576387ddf18c5d1042b7691`, `train.bin` `18,402,047 B` `528c6c792d2a563d82d21ce213b26209441b39fa5e76b8595607bab2ca853b7b`, `eval.bin` `2,927,192 B` `31fd132d888a21ecebe9e907b6c4b82e3e68e42b5a29e2839584447dcca631a0`, `strict_sha256_doc_overlap_count = 0`).
- **Backbone (`15M`):** `D = 512`, `H = 16`, `L = 6`, `d_ff = 800`, `C = 32`, `v_ring_slots = 8`, `byte_conv_kernel = 4`, zero-VRAM `H_256 x bent4` byte injection (`0` lookup params), Step-0 `FusedA16BlockH4STECuda` across all `54` block linear layers (`936,960` `[16, 11, 4]` blocks), `FastHardFMNMXTangentCayleySTE`, persistent `Chunk32` `HMMA.16816` (`cayley_t = 0.25, gamma = 0.90, eta = 0.15, eps = 1e-6`), `CayleyInverseFisherPrecond` (`r_max = 8.0`).
- **Output Head (`HoloSphere-V4`, `0 B` HBM vocab table):** `monarch_b1` `[16, 16, 16]` (`I_16` init, `8,192 B` FP16), `monarch_b2` `[16, 16, 16]` (`I_16` init, `8,192 B` FP16), `byte_bias` `[256]` (`0` init, `512 B` FP16) = `8,448` params (`16,896 B` FP16 CTA-SMEM), `V_out = 256` UTF-8 bytes (`u = x[:256] - x[256:] -> H_256 -> B1 P -> B2 P -> FWHT_256 x bent4 + b`). Held-out evaluation uses exact **FP16** head weights matching bare-metal `sm_86` CUDA.
- **Schedule & Seed:** `seed = 2026`, identical `random.Random(2026 * 1009 + 17)` `600`-step batch schedule (`B = 4`, `T = 8192` -> `19,660,800` tokens), `peak_lr = 1e-3`, `cosine_lr` (`warmup_frac = 0.10`, `min_frac = 0.10`), `clip_grad_norm = 1.0`, `gumbel_temp = 0.05` (train) / `0.0` (eval), `A16Int8ErrorFeedbackAdamW` (`weight_decay = 0.01`, `beta_ef = 0.99`, `hysteresis_frac = 0.10`).
- **Held-Out Evaluation Sets (Exact Match to `Row0` / `Row3`):**
  - `T512`: `48` non-overlapping BOS-prefixed chunks (`seq_len = 513`, full `512` target bytes/chunk)
  - `T2048`: `24` non-overlapping BOS-prefixed chunks (`seq_len = 2049`, `tail_tokens = 512`)
  - `T8192`: `16` non-overlapping BOS-prefixed chunks (`seq_len = 8193`, `tail_tokens = 1024`)
- **Pinned Reference Baselines (`holosphere_v3_flagship_19p66m_results.json`, exact rational values):**
  - `Row0_RoPE_nGPT` (`15,414,273` params, `133,120` input emb): `T512 = 3.736193`, `T2048 = 3.654286`, `T8192 = 3.593334`
  - `Row3_HoloSphereV3` (`15,234,817` params, `0` input emb, `133,121` dense `A_16` out head): `T512 = 2.901102`, `T2048 = 2.942244`, `T8192 = 2.583158`

---

## 2. Preregistered Kill Gates & Exact Verdict Rule

All gate inequalities are evaluated in exact rational arithmetic (`fractions.Fraction`, zero floats) by `verify_s159_holosphere_v4_15m_flagship.py`:

1. **`G1_flagship_quality` (Flagship Multi-Context Quality — Exact FP16 Head Eval):**
   - `Row0_T512 - V4_T512 >= 1/2` (`0.50 BPB`), AND
   - `Row0_T2048 - V4_T2048 >= 1/2` (`0.50 BPB`), AND
   - `Row0_T8192 - V4_T8192 >= 1/2` (`0.50 BPB`), AND
   - `V4_T8192 - Row3_T8192 <= 1/4` (`0.25 BPB`), AND
   - `hbm_input_vocab_bytes == 0` AND `hbm_output_vocab_bytes == 0` AND `head_fp16_bytes == 16896` AND `peak_vram_allocated_mib < 6656` (`6.5 GiB`).

2. **`G2_a16_secded_export_and_rollback` (`A_16` SECDED, Export Parity, & Live Rollback Integrity):**
   - Cold `nvcc 13.4.92 --Werror all-warnings` compile of `s159_monarch2_head_launcher_sm86.cu` produces `0 B` stack/spills and `0` `LDL`/`STL`.
   - Exported `SOP-13` `model.safetensors` under `<EXTERNAL_HF_RELEASES_DIR>/holosphere-v4-monarch2-sm86-15m/` achieves **`0 / 936,960`** `[16, 11, 4]` `A_16` syndrome errors across all `54` packed linear layers.
   - Export round-trip parity (source checkpoint FP16 head vs reloaded `model.safetensors` `HoloSphereV4ForCausalLM`): `export_max_logit_abs_err < 1/10000` (`1e-4`) AND `export_greedy_match_64_of_64 == True`.
   - Bare-metal `sm_86` E2E parity (reloaded `model.safetensors` FP32 ref vs live `sm_86` `54`-layer `A_16` + CTA-SMEM Monarch-2 head): `sm86_max_logit_abs_err < 1/10000` (`1e-4`), `sm86_greedy_match_64_of_64 == True`, `clean_canary_sec == 0`, `clean_canary_ded == 0`.
   - Live `16/16` single-bit SEC injection across all `6` layers: `sec16_logit_max_abs_err == 0`, `sec16_tokens_bit_exact_32_of_32 == True`, `sec16_live_sys_canary_sec == 512`, `sec16_live_sys_canary_ded == 0`, `razor_tier1_action == "TIER1_SEC_INLINE_HEALED_MARGIN_UP"`.
   - Live `1/1` mid-generation 2-bit DED fault (`t = 40`): `ded_detected_step == 40`, `ded_live_sys_canary_ded == 1`, `weft_pi16_bytes == 16`, `razor_tier2_action == "TIER2_DED_ROLLBACK_AND_MARGIN_UP"`, `razor_ded_latch_epochs == 64`, `rollback_state_max_abs_diff == 0`, `recovered_tokens_bit_exact_64_of_64 == True`.

3. **Verdict Rule (Fail-Closed, Non-Negotiable):**
   - `CONFIRMED` iff `G1_flagship_quality == True` AND `G2_a16_secded_export_and_rollback == True`.
   - `PARTIAL` iff exactly one of `G1`, `G2` is `True`.
   - `FALSIFIED` iff both `G1` and `G2` are `False`.
