# `Moissanite-Labs/siligemma` Repository Sync Notes (`SiliGemma-3.0`)

Prepared from verified `Track S233` (`STAGE1_VERDICT.json`, SHA-256 recorded in receipt; **NO live `git push` or `gh pr create` executed**).

## 1. Release Alignment & Issue Closure Checklist

1. **Close `Moissanite-Labs/siligemma#6` (`NOTICE_UPSTREAM_LICENSE.txt` wording):**
   - Replace `"Companion Form A Drop-In Release"` with `"Standard-Stack Release"` across `NOTICE_UPSTREAM_LICENSE.txt` and any release docs.
   - Retain upstream `Apache-2.0` (`LICENSE`) and `https://ai.google.dev/gemma/docs/gemma_4_license` notice verbatim; preserve all copyright/trademark disclaimers (`Gemma` is a trademark of Google LLC; independent community release, not affiliated with or endorsed by Google).
2. **Close `silqing#4`-class root `config.json` parity:**
   - Ensure the Hugging Face companion artifact (`ahrazzle/SiliGemma-3.0`) ships the exact upstream `google/gemma-4-E4B-it` root `config.json` (zero drift on `rope_parameters`, `max_position_embeddings: 131072`, `hidden_size: 2560`, `num_hidden_layers: 42`, `attention_bias: false`), augmented solely with non-conflicting `siligemma_*` metadata keys, and covered by `SHA256SUMS` and `siligemma_verification_receipt.json`.
3. **Sync `Moissanite-Labs/siligemma` tracker `#1`:**
   - Update release tracker issue `#1` with `SiliGemma-3.0` (`gemma4_e4b_s204_farkas.slgb`, `3,042,551,676 B`, SHA-256 `6cab2be2f0a6280e0b693a7edaa65e09a92502bb9ee1f5eb7f19a25a69886dd5`) status, exact verified metrics, and honest partial kill-gate disclosure.

## 2. Bare-Metal `sm_86` Kernel & Runtime Updates to Port

Port the audited, zero-spill Ampere `sm_86` engine from `track-s233-siligemma-v3/`:

- **`siligemma_v3_arena.hpp`:**
  - Pure C++20 `.slgb v4` 2-tier (`4.5 bpw U-1` + `8.5 bpw Farkas`) header/descriptor parser (`116 B` header, CRC32 IEEE on header + full payload, `344` linears = `226` 4-bit + `118` 8-bit, `305,561,600` `SECDED(72,64)` words).
  - Exact `128K` static arena calculators: `4,994.31 MiB` (`BF16-KV`) and `3,322.14 MiB` (`H_16`/`H_32 x Had.16.3` `3bK/3bV`-KV, exact `49/16 = 3.0625 bpw`, `256/49 = 5.2245x`).
  - `IRIS` cumulative state watchdog, `SECDED(72,64)` CPU reference, and mutex-hardened `NvmlSampler100Hz` with `throttle_mask` and `unknown_bits`.
- **`siligemma_v3_kernels_sm86.cu` & `siligemma_v3_bench_sm86.cu`:**
  - Packed `uint32_t d_sc_ecc4` (`(ecc16 << 16) | sc_u16`) for all 226 4-bit linears (`0` extra VRAM bytes vs separate arrays) and `PRMT`+`HADD2` (`0x6400` IEEE-754 FP16 magic-bias) `int8` decode for all 118 8-bit Farkas linears (`i8_b16` max err `6.05e-6`, `i8_b1` max err `1.10e-5`).
  - `B=16` HMMA `SPLIT_K` (`o_proj=4`, `down_proj=4`, `ple_gate=8`, `ple_proj=2`) + fused QKV (`all-4b` QKV and `4b` Q+K fusion) + batched 262K `parallel_argmax_stage1_sm86`/`stage2_sm86` covering all `262,144` vocab IDs (verified on digits `236770..236828` and `262143`).
  - Race-free `tree_reduce_128_sm86` / `tree_reduce_256_sm86` and `qkv_norm_rope_kv_write_v4_sm86` shared-memory barriers (caught and verified by live IRIS replay).
  - Optional/selectable `H_16 x Had.16.3` (`d=256`, `98 B/head`) and `H_32 x Had.16.3` (`d=512`, `196 B/head`) `3bK/3bV` KV kernels (`--kv-mode {bf16, 3b3b}`).
  - Zero-spill `sm_86` SASS audit gate across `bench`/`obj`/`so` (`57/50/50` entries, `max_reg <= 48`, `0 B` stack/local/spill, `0` `LDL`/`STL`).

## 3. Verified Public Benchmark Summary (GitHub `README.md` / PR Tables)

> **Energy / Power Discipline (`CLAIMS-RULING F(c)`):** Do **NOT** add uncontrolled laptop `W`, `J/tok`, `tok/J`, or `Wh` columns or efficiency claims to the public GitHub `README.md` or PR summary tables. Live `100 Hz` NVML laptop telemetry is logged strictly as provisional data in the HF verification receipt and HF model card provisional subsection with the mandatory disclaimer.

| Configuration | `WT2` (`\n`, `12,240` tok) NLL / PPL | `GSM8K` (`11,701` tok) NLL | Passkey (`N=40`, `1K/2K`) | `ARC-Easy` (`N=64`) | `B=1` / `B=16` (`T=128`, RTX 3080 Laptop) | `128K` Static Arena |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `google/gemma-4-E4B-it` BF16 | `4.8152` / `123.37` | `2.3646` | Anchor | `96.88%` (`62/64`) | Reference | N/A |
| `SiliGemma-3.0` (`BF16-KV`) | `4.8166` / `123.54` (`+0.0014`) | `2.3686` (`+0.0039`) | `100.00%` (`40/40`) | `95.31%` (`61/64`) | `72.38` / `458.89 tok/s` | `4,994.31 MiB` |
| `SiliGemma-3.0` (`3bK/3bV`-KV, `3.0625 bpw`, `5.22x`) | `4.8444` / `127.03` (`+0.0293`) | `2.4120` (`+0.0474`) | `100.00%` (`40/40`) | `95.31%` (`61/64`) | `68.31` / `400.10 tok/s` | `3,322.14 MiB` |

- **Runtime Integrity:** `305,561,600` `SECDED(72,64)` words (`0` clean errors; 4b+8b SEC `3/3` & `4/4`, live 4b+8b DED rollback PASS), `27/27` live multi-step IRIS, `1,000`-step `0 B` dynamic VRAM delta, `BOS=2` fail-closed trap, `pos=131072` KV OOB trap.
- **Honest Disclosure Note for PR Description:** Note explicitly that two preregistered internal diagnostic sub-checks (`N=24` short-prompt permutation `p=0.0605` vs `<0.01` despite `+0.00274` mean cosine lift and 18x/4x lower WT2/GSM8K drift vs `SiliGemma-2.0`; and FP32/dp4a22 CUDA vs BF16 PyTorch min cosine `0.999427`/`0.998625` vs `0.9995` despite `6/6` and `48/48` `100%` top-1 agreement) are recorded transparently in `STAGE1_VERDICT.json`.
- **Rejected Ideas (Not Shipped):** `0-bpw k_bias` separation (`attention_bias: false` in Gemma-4-E4B-it), `V120` 600-cell KV, dense `Paley` rotations, `Delta=6` softmax pruning, `ZO-BOLT`, and uncalibrated adaptive `K=2` loops.
- **CI Gates to Add to `Moissanite-Labs/siligemma`:** `make all` (`ZERO_SPILL_SASS_AUDIT_PASS=1`), ASan/UBSan arena check, `verify_s233_siligemma_v3.py --cpu-selftest` (`53/53` R5 negative controls), and `test_s233_cpu.py` (`6/6`).
