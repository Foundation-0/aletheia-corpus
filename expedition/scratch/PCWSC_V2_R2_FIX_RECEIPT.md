# EXP-PC-WSC-V2.1-CLOUD R2 Audit Fix Receipt (`P0-1`, `P1-1..3`)

- **Worker:** `pcwsc-v2-fixer-r2` (assignment `#7157`)
- **Timestamp (UTC):** `2026-12-06T14:30:00Z`
- **Triggering Audit:** `AUDIT-PCWSC-V2-CLOUD-R2-DEC06` (`$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V2_CLOUD_R2_DEC06.md`)
- **Target Workspace:** `$HOME/Projects/expedition/studies/pc-wsc-v2-cloud/`
- **Live Cloud Spend & Deployments:** `$0.00` USD, `0` Modal deployments (`modal --profile ahraz-arifuddin app list --json` -> `[]`).
- **Scope Disclosure (Law-4):** CPU-only local verification + live Pure-Init Lean `4.36.0` (`leanchecker --fresh RC=0`) + guarded CPU PyTorch / `Qwen3_5ForCausalLM` / `Gemma4ForConditionalGeneration` SafeTensors selftests. Live H200 `KG-CLOUD-4` / `KG-CLOUD-5` remain `PENDING_LIVE_H200` pending blinded H4 R3 pre-spend audit (`CLEAR_FOR_LIVE_SPEND 0|0`).

---

## 1. Closed R2 Findings (ONLY `1 P0 + 3 P1`)

| Finding | Summary of Fix | Modified Files |
|---|---|---|
| **`P0-1`** | **Vectorized ActGram-EF + `comp_b/s` Budget + Modal `memory=131072` & `< 24 GiB` CPU RAM Streaming:** Replaced the unbatched `scale_mults` x `k`-col Python loop (`27.78M` iterations, `>180K` `.cpu().tolist()` syncs) in `quantize_matrix_actgram_ef_torch` with batched `(S * m, k)` two-level block-Schur-complement quantization (`block_size=128`, `sub_block_size=32` / `16` fallback when `k % 32 != 0`) using pre-inverted diagonal blocks (`prepare_actgram_ef_factor_torch`, `float64` Cholesky + `float32` in-place `addmm_` GEMMs, exact `float64` `(code + 0.5) * scale` reconstruction, `0` inner-loop syncs). Host dispatch benchmark (`m=16, k=2048, bits=2`, 4 mults): pure loop `3.53 ms` (`0.43 us/col_mult`, **110x** faster than R2's `47.26 us/col`), full call `13.68 ms` (`1.67 us/col_mult`, **28.3x** faster). Updated `estimate_h200_wall_clock_budget` to account explicitly for `comp_b`/`comp_s` forwards (`comp_fwd_s`, `comp_fwd_tokens=407,040`/model), realistic 40% H200 BF16 MFU (`395.6 TFLOPS`), early-stop `StopForwardCapture`, `C2` factor sharing across `bits in {2, 3}`, and analytical peak CPU RAM (`18.83 GiB < 24 GiB`), yielding **`581.84s`** (`< 600s`, `0.3232` of `1800s` timeout, `$0.8081` conservative). Added explicit `cpu=16, memory=131072` on `@app.function`; eliminated `32.21 GiB` CPU `hoisted_grams`, compressed `base_b/t/s` to native `bfloat16` (minimal keys), stored FP16 weights + precomputed hashes in `static_arm_cache` / `c2_arm_cache`, streamed single-layer GPU `cur` buffers for `C3` (reusing `base` on layer 0), and streamed scalar `comp_b` RMS & `comp_s` cone projections (`0 B` CPU buffer). | `pcwsc/compiler.py`, `modal_pcwsc_v2_cloud.py`, `test_pcwsc_v2_cloud.py` |
| **`P1-1`** | **Consistent Post-Layer / Pre-Norm Safety-Cone Basis:** Aligned `safe_basis` (cal), `cone_bound_scaled` (cal), and `worst_8dir_cone_drift` (eval) strictly in the exact same post-layer / pre-final-norm `block_out[last_li]` space via `capture_block_output_masked(..., last_valid_only=True)` + left/right-pad-safe `last_valid_token_indices` (also fixed `last_pos_t` on `tgt_h` for left-padding). Verified invariance (`0.0` diff) under `50x` final-norm scaling in `test_18`. | `pcwsc/compiler.py`, `modal_pcwsc_v2_cloud.py`, `test_pcwsc_v2_cloud.py` |
| **`P1-2`** | **Clean Padding Mask in `eval_per_layer_rms`:** Applied `eval_cur_mask[0] = attn_m.reshape(-1).bool()` inside `_mk_ev_hook` before storing `eval_layer_buf` (eliminating left-pad dilution in held-out `eval_per_layer_rms`) and tightened `shift_mask = (attn_m[:, :-1].bool() & attn_m[:, 1:].bool()).reshape(-1)`. Verified `< 1e-6` parity vs unpadded `batch_size=1` in `test_18`. | `modal_pcwsc_v2_cloud.py`, `test_pcwsc_v2_cloud.py` |
| **`P1-3`** | **Complete `KG-CLOUD-4` & `KG-CLOUD-5` Gate Enforcement:** Added `c3_cd < c2_cd` (`C2` cone dominance) in `evaluate_kg_cloud_4` and enforced `dur >= nvml_secondary_min_window_s` (`2.0s` default) on all non-primary arms in `evaluate_kg_cloud_5` (with `nvml_secondary_min_window_s` exposed in `thresholds_bound`). Added both negative controls to `test_15`. | `modal_pcwsc_v2_cloud.py`, `test_pcwsc_v2_cloud.py` |

---

## 2. Host Verification Matrix (`$0.00` Spend, Serialized 1-Proc Lean)

| Check | Command / Mode | Result |
|---|---|---|
| **Modal `$0.00` & `--dry-run`** | `modal --profile ahraz-arifuddin app list --json`; `modal_pcwsc_v2_cloud.py --profile ahraz-arifuddin --dry-run` | `[]`; `RC=0`, `plan_sha256=ee9e4fd003ed10a2e66cbc4561587eccc5eb8edf68db8606bd52a77f0defd442`, `estimated_total_s=581.84`, `estimated_peak_cpu_ram_gib=18.83`, `container_memory_mib=131072`. |
| **`--cpu-selftest`** | `python3 -I -B modal_pcwsc_v2_cloud.py --cpu-selftest` | **`RC=0`** (`1m42.1s`), `20/20 []` `leanchecker --fresh RC=0`, `payload_sha256=1ebedb1e2ff5d1a35f289d49854dabb5f718d1100bcb232c801054b236048ead`. |
| **Guarded `--torch-selftest`** | `host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 360 -- python3 -I -B modal_pcwsc_v2_cloud.py --torch-selftest` | **`RC=0`** (`3m29.1s`), `4/4` live `leanchecker --fresh RC=0` (`torch-mock` safe/overfit + `Qwen3_5ForCausalLM` + `Gemma4ForConditionalGeneration` SafeTensors), `blocked_torch_ef_verified=true`, `payload_sha256=b2b6f003f2c8f53a7211b4229c0b8d6368675d2cae13c8e022addae267f33737`. |
| **`3x -I` Exact-Q Oracle** | `pcwsc/oracle.py --selftest` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`3/3 RC=0`**, bit-exact stdout SHA-256 `658ebaf9a5d4cfd3ef35a00e3c933f6a0c2e16991dc1044f9a7a09cfa9776f7f`. |
| **`3x -I` UT & R5 Suite** | `test_pcwsc_v2_cloud.py` (`-I -B`, `-I -O -B`, `-I -B -W error`, serialized) | **`3/3 RC=0`**, `Ran 18 tests OK` x3 (`4m51s` combined, incl. new `P1-3` controls in `test_15` + `test_18`). |
| **`3x -I` `verify --check` (Live Lean)** | `verify_pcwsc_v2_cloud.py --check` (`-I -B`, `-I -O -B`, `-I -B -W error`, sequential 4/4 `leanchecker --fresh RC=0`) + `--static-lean --check` | **`3/3 RC=0`** bit-exact stdout SHA-256 `2fe687794f593258dca8a379b1198213af121c0bad8ecde58e16c582c73ad44c` (`2m55.0s`, `2m53.9s`, `2m53.5s`), `parity_exact=true`, `overall_verdict=STAGED_V2_1_PRE_SPEND_READY`, `payload_sha256=e1c67fdb7af5e97639bae237881697b26ecdfbf003880e0564484e5fbde5ebca`. `--static-lean --check`: **`RC=1`** (`STATIC_ONLY_CHECK`). |
| **`SHA256SUMS` & Hygiene** | `sha256sum -c SHA256SUMS` | **`47/47 OK`**, `SHA256SUMS` SHA-256 `bb49fc94d656624c79b83e6fff5e5bb03303e71990887bb3da6b95a8e767e53a`; `PYCACHE=0`, `LAKE=0`, `SYMLINKS=0`, `CRLF=0`, `BARE_ASSERT=0`. |
| **`aletheia audit-check`** | `python3 -B -m aletheia audit-check studies/pc-wsc-v2-cloud --lean-audit --allow-project-import CompiledModelCert --safety-scan --strict-ancestors --scripts pcwsc/oracle.py` | **`PASS`** (`48` files, `10` py, `17` json, `8` Lean, `1/1` R4, `0` findings). |

---

## 3. File Digests (Untouched Immutable V2 Anchors + Updated Targets)

- **Immutable V2 Anchors (Untouched):**
  - `PREREG_PCWSC_V2_CLOUD.md`: `067cb7c00cb9db3991c01cc885b1fd09b0ba88ee5f18d8c6d6252011d05cd863`
  - `prereg_pcwsc_v2_cloud.json`: `c0624c0f31e389b8ea5f9e06aedd80bc7c3a255ba0759a17f84b46e3c6cbcdea`
- **Updated Core & Staged Outputs:**
  - `pcwsc/compiler.py`: `e38b4bfd4907fd6baaa9515edb3bb7a67ba528fac9c831eb2c57f09e6ae1e1a0`
  - `modal_pcwsc_v2_cloud.py`: `8233a4c931bc40f4133750ad648cbbdccb6012144709c2143d8cb425b42579d2`
  - `test_pcwsc_v2_cloud.py`: `0c619843c4d8b5e055d10247a16fb40146221d339e561c31329103ac7e0edf08`
  - `STAGE1_VERDICT.json`: `99a7a89523ce64872a0c9d0e3c0fdcc885c7bfeca4a989e290f92c515344d197` (`payload_sha256: e1c67fdb7af5e97639bae237881697b26ecdfbf003880e0564484e5fbde5ebca`)
  - `STAGE1_REPORT.md`: `7acc75fe2043852e433417d1d93650b767952afe9f8538a865b161064e08edeb`
  - `artifacts/torch_selftest_summary.json`: `c7a05b21e6bf95d11e2355000adbb02d9de8550dbe987ecb5bc2ad8f8c914e3e`
  - `artifacts/cpu_selftest_summary.json`: `a7e1f6241253dd9229dacaf04dd4814ee4510d826e98a9878b61002df8416011`
  - `SHA256SUMS`: `bb49fc94d656624c79b83e6fff5e5bb03303e71990887bb3da6b95a8e767e53a`
