# Track S193 Stage-1 Report (`EXP-Q90`: Gemma-4-E4B-it + `U-1`)

- **Model:** `google/gemma-4-E4B-it` (`4ecc2ba63bcac23ba4a767fc87025b1450f84c9c`)
- **PREREG SHA-256:** `42cec2b972d57a18305b9deb6a91b7bff676fa1237bdf3c901aefdea93e490a7`
- **Verdict (`U-1`):** `HOLD_KG1_HF_COSINE`
- **Kill Gates:** `KG-E4B-1=FAIL`, `KG-E4B-2=PASS`, `KG-E4B-3=PASS`

## Streaming, Arena, Integrity & Parity (`KG-E4B-1`)
- **Peak Host RSS (Stage A):** `4.020 GiB` (limit `< 6.0 GiB`), **Peak GPU VRAM:** `2.798 GiB` (limit `< 6.5 GiB`)
- **Static 128K Arena (`sm_86`):** `4862.26 MiB` (`device_mem_info=5266.06 MiB`, layout `4862.82 MiB <= 5939.20 MiB`); scope `synthetic_bf16_kv_prefill_plus_pos131068_131071_decode_addressing_and_static_arena_fit`; dynamic alloc `0 B` (`cuda_graph_1000step_zero_dynamic_alloc_and_cudaMemGetInfo_delta_0`)
- **`.slgb v3` Integrity (`--verify` + Payload CRC32 + Persisted ECC72):** `verify=True`, `tamper_rejected=True`, `sec=0`, `ded=0`, `iris_poisoned=0`, `live_ded_rollback=True` (`b1_sec=3/3`, `b16_sec=4/4`, `ecc_sec=1/1`, `ded_rb=3/3`, `iris=1/1`)
- **ECC Scope (Register-Heal Only, No HBM Scrub):** protected `uint4` weight words `2321940480 B` (`persisted_ecc72=290242560 B`, all tiles covered); unprotected `fp16` scales `290242560 B`, norms `2240680 B`, 128K KV `2168455168 B`, scratch `25165824 B`
- **CUDA Logit Parity:** `B=1` vs `.slgb v3` Python `cos=0.999803` (`max_abs=5.3803e-01`), `B=2` vs `.slgb v3` Python `cos=0.999677` (`max_abs=4.5443e-01`), `B=1` vs HF BF16 `cos=0.882394` (`max_abs=8.0043e+00`, `top1 cuda=568 hf=568`, `top5_overlap=3/5`, `top10_overlap=8/10`)

## Matched `4.500 bpw` End-to-End Shipped-`.slgb` Precision Arms (`KG-E4B-2`)
- **Layer-wise Mean Output SQNR (`42` layers):** Arm A (`Block-H4`) = `24.923 dB`, Arm B (`Had.16.3`) = `25.095 dB`, Arm C (`U-1`) = `30.962 dB`
- **`per_layer_model_projection` Eval SQNR:** Arm A `29.752 dB`, Arm B `29.833 dB`, Arm C `32.630 dB`
- **Paired Delta (`C - B`):** `+5.867 dB` (`95% CI [+5.161, +6.590]`, `p=0.0002499`)
- **Paired Delta (`C - A`):** `+6.039 dB` (`95% CI [+5.363, +6.794]`, `p=0.0002499`)
- **Held-out WT2 NLL (`12240` tok, `exact_slgb_quantized`):** Ref BF16 `4.8144`, Arm A `4.9336`, Arm B `5.0680`, Arm C (shipped `.slgb`) `4.8397` (BF16-head ablation `4.8336`)
- **Held-out GSM8K NLL (`11701` tok, `exact_slgb_quantized`):** Ref BF16 `2.3640`, Arm A `2.4125`, Arm B `2.4858`, Arm C (shipped `.slgb`) `2.3798` (BF16-head ablation `2.3774`)

## Bare-Metal `sm_86` SASS, Throughput & Aligned NVML (`KG-E4B-3`)
- **SASS Audit (`bench`/`obj`/`so`):** `bench` `48` entries `max_reg=48`, `obj` `22` entries `max_reg=48`, `so` `22` entries `max_reg=48` (`0 B` stack/local/spill, `0` `LDL/STL`)
- **Provenance:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED` — Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **`B=1, K=1, t=128` (`rot=1` Had.16.3 vs `rot=0` kernel-timing-only):** `77.77 tok/s` (`12.859 ms`), `kernel_timing_only_block_h4_kernels_on_rot1_slgb=78.01 tok/s`, NVML window `77.48 tok/s` @ `80.00 W` = `1.032590 J/tok` (`0.968 tok/J`, `0.033559 Wh`, `peak=65 C`, `151` @ `100.0 Hz`)
- **`B=16, K=1, t=128` (`rot=1`):** `485.99 tok/s` (`32.923 ms`), NVML window `484.13 tok/s` @ `79.78 W` = `0.164795 J/tok` (`6.068 tok/J`)
- **`B=1, K=2, t=128` (`LoopCD-Hidden`):** `65.02 tok/s` (`15.380 ms`), `b1_adaptive=0.00 tok/s` (`mean_k=1.000`, promoted=`False`)
