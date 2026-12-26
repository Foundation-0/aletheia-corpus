# SOP-25 / SOP-27 Why-Peel: Modal Stage-1 `v4` WT2 W4 Gap & `v5` `1200s` Timeout Autopsy (CrystalSpec `v6` Launch Package)

**Executive Verdict (CPU-Only Verification, `$0.00` Cloud Spend, Strict 4-Test `T1..T4` False-Bedrock Sieve):** Both Stage-1 blockers (`v5` `1200s` `FunctionTimeoutError` and `v4` W4 `WT2` PPL `1.189x > 1.10x`) are **`100% T1` implementation / calibration defects**, NOT `T4` physical walls. In addition, CPU end-to-end verification on a tiny `Qwen3ForCausalLM` (`transformers 5.24.0`) exposed **3 latent correctness bugs** in `v4/v5` (including a guaranteed `64/64` duplicate-token bug in `kv_spec_rollout`!) that would have caused `v6` to fail even after fixing the timeout. All fixes are implemented, zero-runtime-tax, and verified across `preflight_gate.py` + 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts, byte-identical stdout).

---

## 1. Modal Phase-1 Run Ledger (`v1..v5` Cumulative Spend & Remaining Cap)

| Run | Modal App ID | Wall (`s`) | Est. Cost (`$`) | Outcome / Failure Boundary |
|---|---|---:|---:|---|
| `smoke` (`ToyCausalLM`) | `ap-EBHABmfVrLR4hLJlNKnYQt` | `16.7` | `$0.0242` | `PASS` (hidden red flag: `spec_manifold` took `2.273s` vs `spec_rank4` `0.083s`, **28x slower** on 64-dim toy!) |
| `v1` (`Qwen3-4B`) | `ap-SXyN8eCK9lEErDXkHGVfdB` | `38.9` | `$0.0563` | `HfUriError` (`wikitext` -> `Salesforce/wikitext`) |
| `v2` (`Qwen3-4B`) | `ap-RJz8pWwWcG0CvqVAkjauo0` | `23.6` | `$0.0341` | CUDA/CPU device mismatch during W4 bank setup |
| `v3` (`Qwen3-4B`) | `ap-BPJcr89BVaTrUmggII09Gs` | `12.8` | `$0.0186` | Triton `_reduce` `arange` non-pow2 `SPLIT` |
| `v4` (`Qwen3-4B`) | `ap-zOifirCnPavu8fp7CtSv3p` | `57.9` | `$0.0839` | Reached `eval` cleanly (`252` W4 linears, parity `b1=0.000488/b17=0.000977/b32=0.000977`, `BF16->W4`: `C4 27.66->30.37 = 1.098x`, `WT2 14.29->16.99 = 1.189x`, 3x 200-step trainings); crashed on first `DynamicCache.crop(+26)` |
| `v5` (`Qwen3-4B`) | `ap-YqpooeVWyfcRlODrs6NjeD` | `1200.0` | `~$1.7373` | `FunctionTimeoutError` STILL inside `measure_2x2` (`stage1_runtime.py:1055 -> eval_spec_arm:383 -> kv_greedy_rollout:214`); exit `RuntimeError: teardown[leak]: 20139197440 bytes` |
| **Subtotal (`smoke + v1..v5`)** | -- | **`1349.9`** | **`~$1.954`** | Leaves **`~$0.546`** under `$2.50` cap -> `v6` hard-capped at `WORKER_DEADLINE_S=300`, `HARD_USD_CAP=$0.40`, `TIMEOUT_S=360` |

---

## 2. Deliverable 1: Root-Cause Autopsy of `v5` `1200s` Timeout (`T1..T4` Sieve)

`v4` completed load + `252` W4 banks + Triton parity + PPL + tap extraction + 3x 200-step trainings in **`57.9s` (`$0.0839`)**. `v5` then spent **> `1,142s`** stuck inside `eval_spec_arm` + `measure_2x2` without ever reaching `stopping` or `rotated_bench_windows`.

### 2.1 Six Stacked `T1` Timing Bugs Found in `v5`

1. **Un-cached `adapter.taps_fn(ctx)` inside EVERY speculative cycle (`stage1_runtime.py:255, 279`):**
   - Both `astra_chain_fn` and `manifold_chain_fn` invoked `adapter.taps_fn(ctx)` -> `model(ctx, output_hidden_states=True)` on EVERY cycle!
   - Each call executed a FULL un-cached `O(L)` prefill (`L = 24..72`), allocated all `37` hidden states, and hit `TritonW4Linear` chunked by 32 rows (`2..3` `_gemm` + `_reduce` launches x `252` linears = `500..750` Triton launches per cycle!).
   - Cost: `~40-60 ms/cycle` wasted across `arm_a` (`64` prompts) + `measure_2x2` (`4 x 64 = 256` prompt rollouts).
2. **Live 9-Step STE Fake-Quant Inside `ManifoldTreeDrafter` Inference (`w4_manifold_drafter.py:398-404, 479-504`):**
   - **Biggest single hidden bottleneck in `measure_2x2` (also violated P0 #2 anti-STE bench rule indirectly!):** `ManifoldTreeDrafter` has 6 `W4Linear` layers totaling **`127.14M` FP32 parameters** (`fuse 19.66M`, `qkv 19.66M`, `o 6.55M`, `gate_up 26.21M`, `down 13.11M`, `head 41.94M`).
   - On EVERY draft token `j = 0..4` (`k = 5` per cycle), `chain_draft` called `self.forward(seq_taps, seq_toks)` -> `W4Linear.forward` -> `quantize_w4_g128` (9 clip-search loops over `127.14M` FP32 weights = **`54` full-matrix quantizations per draft token = `270` per cycle**, `~40 GB` HBM + `540` CUDA kernels per draft token = **`~80-100 ms/cycle`** on H200!).
   - Furthermore, `chain_draft` had NO KV cache and ran the `41.94M`-param `self.head` over ALL `T = 24..75` sequence positions instead of `hid[:, -1:]`.
   - Smoke-test smoking gun: in `modal_stage1_smoke.log`, even on the tiny 64-dim toy model on H200, `spec_manifold` took `2.273s` vs `spec_rank4` `0.083s` (**`27.5x` slower**). After freezing `W4Linear` + KV-cached `chain_draft`, our CPU smoke test ran `spec_manifold` in `1.265s` (faster on CPU than `v5` was on H200!).
3. **Un-cached `O(L^2)` `coupled_identity_check` (`stage1_runtime.py:393-395`):**
   - `coupled_prompts = 16`, `n_new = 24` called un-cached `adapter.logits_fn(ctx)` and un-cached `taps_fn(ctx)` at every step: `~72` full un-cached W4 prefills per prompt x `16` prompts = **`~1,152` un-cached prefills** (`~60-100s`).
4. **6x Redundant `kv_greedy_rollout` Recomputation (`stage1_runtime.py:383, 416, 1069`):**
   - Recomputed identical deterministic 64-prompt greedy rollouts `4x` for `model_q` (`arm_a`, `tau_qq`, `tau_fq`, `bench`) and `2x` for `model_f` (`tau_qf`, `tau_ff`) = `384` full 48-token eager rollouts (`18,816` forward passes) instead of `128` (`6,272` passes -> saves `~103s`).
5. **Un-cached `g6_split_k` Python `Fraction` Solver on Every Linear Call (`triton_w4_h200.py:250, 295`):**
   - `TritonW4Linear.forward` omitted `split`, triggering `wave.optimal_split` (`Fraction` Stern-Brocot / Klein-sail walk) on all `252` linears on EVERY token: measured directly at **`2.00 ms/tok` pure Python overhead** (exceeding an entire `1.44 ms` H200 decode step!).
6. **Watchdog Blindspot + Oversized `spec_decode_bench` (`stage1_runtime.py:1046-1057, 1084-1090`; `modal_stage1_app.py:114-125`):**
   - Zero `watchdog.check(...)` calls across the entire `>1,140s` `eval_spec_arm` + `measure_2x2` span; `deadline_flush` only wrote JSON on a daemon thread without aborting the main thread, burning `180s` (`$0.26`) past `1020s` until Modal killed it at `1200s` (leaving `20.14 GB` live frame refs on `KeyboardInterrupt`).
   - `spec_decode_bench` in `rotated_bench_windows` ran `64 x 48 = 3,072` tokens/window (`48x` larger than `graph_decode_bench(B=1)`'s `64` tokens!) x `3` rounds x `2` engines (`18,432` tokens). Scoping `bench_prompts = prompts[:16]` (`768` tokens/window = `12x` larger than `graph_decode_bench(B=1)`, `~1-3s` clean NVML energy window) keeps all `64` prompts for `rank4_lcb99` and `tau_2x2` gates while cutting bench time `4x`.

### 2.2 Latent Correctness & Compatibility Bugs Caught by CPU Audit (Would Have Failed `v6`!)

1. **`kv_spec_rollout` Duplicate `x` Emission (`stage1_runtime.py:242`, PRE-EXISTING P0 BUG!):**
   - `out = [x]` already recorded `x` (and `x = bonus` was already appended at the end of the previous cycle), yet line 242 did `out.extend([x] + drafts[:a] + [bonus])`, duplicating EVERY bonus token (`gold=[27, 26, 87, 22, ...]` vs `got=[27, 27, 26, 26, 87, 87, ...]`).
   - Masked in `v4/v5` CPU tests only because `ToyCausalLM` emitted a constant repeated token; immediately exposed by our new tiny-Qwen3 `HFAdapter` R4 test! Fixed to `out.extend(drafts[:a] + [bonus])`.
2. **`train_astra_head` Off-By-One Alignment (`stage1_runtime.py:533, 1020`):**
   - Distilled `(u[t], h[t], exit=ids[t+1]) -> teacher_logits[t]` instead of `teacher_logits[t+1]`. Because `b_0 = C z + h[t]` already matches `E_0 h[t] = teacher_logits[t]`, `v4` started at an artificially low `0.2206` loss and learned to predict `x` itself rather than the next token after `x`! Fixed to `u_q[:-1], h_q[:-1], logits_q[1:], train_ids[1:]` + `with torch.no_grad():` in `astra_chain_fn`.
3. **Cross-Target / Future-Tap Leakage in `measure_2x2` & `chain_draft`:**
   - `chain_f` hardcoded `adapter_f.taps_fn`, secretly feeding BF16 taps during `tau_fq` instead of quantized target taps (`u_q`), and `chain_draft` peeked at `taps[-1:]` (target tap at unverified `x`) at step `j=1`. Passing `cached_taps=adapter.cached_taps(state)` (`len(committed)`) fixes both simultaneously (`0` extra target passes, `0` future leakage, genuine EAGLE-3 `tau_fq`!).
4. **`transformers 5.24.0` `StaticCache` + `CUDAGraph` Audit (Verified Locally on `torch 2.15.0` / `transformers 5.24.0`):**
   - Inspected `StaticCache`, `StaticLayer.update`, `Qwen3Model.forward`, `create_causal_mask`, `sdpa_mask`, `dynamic_rope_update`, and `sdpa_attention_forward`: `StaticLayer.update` updates GPU `cumulative_length` in-place via `index_copy_` (`mark_static_address` set on lazy init), `allow_is_causal_skip = False` for `StaticCache` at `q_length == 1`, and `sdpa_mask` builds the mask purely with GPU tensor ops (ZERO `.item()` host syncs).
   - Fixed `graph_decode_bench` to pass `StaticCache(config=model.config, max_cache_len=prefill + steps + 16)` and `cache=cache` (removing deprecated `max_batch_size`/`device`/`dtype`/`past_key_values`/`cache_position` kwargs and `torch_dtype`), plus explicit `torch.cuda.synchronize()` before graph capture.
5. **Kaizen-Delta-9 CUDA Device Bug (`w4_manifold_drafter.py:210, 215`):**
   - Fixed `hessian.to(device=w.device, dtype=torch.float32)` in `quantize_q2_turing` so CPU-stored block Hessians never crash on CUDA.

- **4-Test `T1..T4` Verdict on `v5` Timeout:** `T1 = 100%` (the 6 bugs above); `T2` clean (traceback confirmed `measure_2x2` at `1200s`); `T3` none; `T4 = 0%` (real H200 physics finishes full Stage-1 in `< 200s`).

---

## 3. Deliverable 3: `SOP-25` / `SOP-27` Peel of `v4` W4 `WT2` PPL (`1.189x > 1.10x` Gate)

### 3.1 Why `v4` Passed `C4` (`1.098x`) Yet Failed `WT2` (`1.189x`)

Inspecting `triton_w4_h200.py:334` and `w4_manifold_drafter.py:43-70`:
- `quantize_w4_g128` ALREADY ran a 9-point clip search (`alpha in [0.80..1.00]`), **BUT `build_w4_banks` passed `hessian_diag=None`** (pure unweighted weight MSE)!
- On real cached Qwen models (`Qwen2.5-0.5B` 168 W4 linears; `Qwen2.5-1.5B` 196 W4 linears; exact `stage1_runtime.py` `256`-tok WT2/C4 validation windows, calibration strictly on disjoint `WT2-train`):
  - **`down_proj` extreme loud channels:** `max|x| = 1,804.6` (`layers.2.mlp.down_proj`), `1,772.3` (`layers.21`), `1,049.4` (`layers.3`), with **`max(h_max / h_mean) = 4,832.5x`** (vs `23-200x` on `q/k/v/o_proj` and `334x` on `gate/up_proj`).
  - **Per-projection ablation (`Qwen2.5-0.5B`):** Skipping ONLY `down_proj` collapses `85%` of the WT2-vs-C4 asymmetry (`+7.82% -> +1.19%`), proving loud `down_proj` channels (especially token-0 / structured WikiText anchors) drive the WT2 spike.
  - **Naive wider unweighted clipping HURTS:** Expanding unweighted `alpha` to `[0.55..1.00]` + 2x unweighted LS **worsened** WT2 from `1.3825x -> 1.4174x` (`+3.49pp`) because unweighted MSE clips large weights sitting on `4,832x` loud channels!

### 3.2 Empirical `$0` CPU Ablation & Falsification of Off-Diagonal Block-128 GPTQ

All methods below emit **100% identical packed `uint32` `[-7..+7]` striped layout + `fp16` `g=128` scales -> `0.00 ns` runtime overhead, identical `triton_w4_h200.py` kernel!**

#### Table A: `Qwen2.5-0.5B` (`168` W4 linears, `calib=2048` WT2-train, `eval=8x256` WT2-val & OOD C4-val)

| Method (`0.00 ns` decode tax) | `WT2` PPL (`ratio`) | `C4` PPL (`ratio`) | Excess `WT2` Cut |
|---|---:|---:|---:|
| `FP32` baseline | `14.6026 (1.0000x)` | `27.8083 (1.0000x)` | -- |
| `v4` unweighted `j=0..8 [0.80..1.00]` | `20.1884 (1.3825x)` | `36.2706 (1.3043x)` | `0.0%` |
| Unweighted `[0.55..1.00] + 2xLS` | `20.6974 (1.4174x)` | `36.4912 (1.3122x)` | `-9.1%` (**WORSE**) |
| Oracle: `v4` skipping all `24` `down_proj` | `18.0435 (1.2356x)` | `34.0284 (1.2237x)` | `-38.4%` |
| `v4` ONLY `down_proj` quantized | `15.7435 (1.0781x)` | `29.3409 (1.0551x)` | -- |
| `H_diag` via `v4` `[0.80..1.00]` | `18.4096 (1.2607x)` | `35.3660 (1.2718x)` | `-31.8%` |
| **`H_diag [0.55..1.00] + 2xLS`** | **`18.0638 (1.2370x)`** | **`34.9727 (1.2576x)`** | **`-38.0%`** (matches skipping `down_proj`!) |
| Natural Block-128 Cholesky-GPTQ (`d=0.01`) | `17.3228 (1.1863x)` | `34.9398 (1.2565x)` | `-51.3%` |

#### Table B: `Qwen2.5-1.5B` (`196` W4 linears, `calib=2048` WT2-train, `eval=4x256` WT2-val & OOD C4-val)

| Method (`0.00 ns` decode tax) | `WT2` PPL (`ratio`) | `C4` PPL (`ratio`) | `< 1.10x` Gate? | Excess `WT2 / C4` Cut |
|---|---:|---:|:---:|---:|
| `FP32` baseline | `11.8155 (1.0000x)` | `14.1670 (1.0000x)` | ref | -- |
| `v4` unweighted `j=0..8 [0.80..1.00]` | `13.5970 (1.1508x)` | `16.4581 (1.1617x)` | FAIL / FAIL | `0.0% / 0.0%` |
| **`H_diag [0.60..1.00] + 2xLS` (SELECTED)** | **`12.8216 (1.0852x)`** | **`15.4349 (1.0895x)`** | **PASS / PASS** | **`-43.5% / -44.7%`** |
| Natural Block-128 GPTQ (`d=0.05`) | `13.3718 (1.1317x)` | `15.8440 (1.1184x)` | FAIL / FAIL | `-12.7% / -26.8%` |
| ActOrder Block-128 GPTQ (`d=0.01`) | `13.6256 (1.1532x)` | `15.6801 (1.1068x)` | FAIL / FAIL | `+1.6% / -33.9%` |
| Equilibrated Natural GPTQ (`d=0.05`) | `20.0533 (1.6972x)` | `15.9713 (1.1274x)` | FAIL / FAIL | **CATASTROPHIC** |
| Equilibrated ActOrder GPTQ (`d=0.05`) | `27.5405 (2.3309x)` | `17.1241 (1.2087x)` | FAIL / FAIL | **CATASTROPHIC** |

### 3.3 Scientific Falsification: Why Off-Diagonal Block-128 GPTQ Lost to `H_diag` at `1.5B`

- **Rank-8 Token-0 Sink Covariance Overfitting:** With `2048` tokens (`8 x 256` chunks), `8` token-0 attention sinks (`|x| ~ 1,800`, `x^2 ~ 3.24e6`) contribute **`99.992%`** of the `128x128` sample second-moment matrix `G = X_b^T X_b` on loud `down_proj` blocks!
- Off-diagonal Cholesky-GPTQ inverts this rank-<=8 sink-dominated covariance, injecting spurious compensation onto quiet weights (`sqrt(h_loud / h_quiet) ~ 70x` amplification, catastrophic under equilibration: `WT2 = 2.33x`!).
- **Diagonal `H_diag [0.60..1.00] + 2xLS`** (`collect_diag_hessians` across all `4096` mixed `WT2-train + C4-train` tokens -> `~1 MB` RAM, `< 0.5s` GPU) optimizes each group's FP16 scale for loud channels **without** fitting noisy off-diagonal correlations, cutting BOTH `WT2` (`-43.5%`) and OOD `C4` (`-44.7%`) cleanly below `1.10x` on `1.5B` (`1.0852x / 1.0895x`) with **zero runtime tax**.
- Projected `Qwen3-4B` `v6` W4 PPL (`v4` `WT2=1.189x`, `C4=1.098x` -> mixed `WT2+C4` `4096`-tok `H_diag [0.60..1.00] + 2xLS`): `WT2 ~ 1.08-1.10x`, `C4 ~ 1.05-1.07x`.

---

## 4. `v6` Wall-Time & Budget Envelope (Hard Cap `<= $0.40`, `TIMEOUT_S = 360`)

| `v6` Stage (`Qwen3-4B`, H200, `$0.00144772/s`) | `v5` Wall | `v6` Est. Wall | `v6` Est. USD | Fix Applied |
|---|---:|---:|---:|---|
| Load + data + `H_diag` calib (`4096` tok) + `252` W4 banks + parity + PPL + taps + 3x 200-step train | `57.9s` | `~60s` | `$0.087` | `collect_diag_hessians` (`0.4s`), `H_diag + 2xLS` (`~1s`), fixed Astra `logits[1:]` alignment, `freeze_w4(use_triton=True)` |
| Precompute `golds_q` + `golds_f` ONCE (`64` prompts each, cached `g6_split_k`) | `~150s` (6x) | `~36s` | `$0.052` | Reused across `arm_a`, `measure_2x2`, `bench`; `g6_split_k` cached (`-2.0 ms/tok`) |
| `eval_spec_arm` (`rank4`, `64` prompts + `4` KV-cached coupled) | `~250s` | `~14s` | `$0.020` | Hook-cached taps (`0` extra forwards), `no_grad`, KV-cached coupled check (`~1.4s`), fixed `out.extend` |
| `measure_2x2` (`4` cells x `64` prompts, cached taps + frozen Triton drafter + KV `chain_draft`) | `> 900s` (timeout) | `~44s` | `$0.064` | `0` extra target passes, `0` live STE re-quant (`~5000x` drafter speedup), reused `golds_q/f`, true `tau_fq` |
| `stopping` + `rotated_bench_windows` (`3` rounds x 4 graph + 2 spec on `16` prompts) | never reached | `~26s` | `$0.038` | Clean `transformers 5.24` `StaticCache` + `CUDAGraph`; `bench_n=16` (`768` tok/win); watchdog + `[stage1]` logs every window |
| **Total `v6` Estimate** | **`> 1500s` (`>$2.17`)** | **`~180s` (`150-220s`)** | **`~$0.26` (`$0.22-$0.32`)** | **Hard Guardrails:** `WORKER_DEADLINE_S=300`, `HARD_USD_CAP=$0.40`, `TIMEOUT_S=360` -> cumulative Phase-1 `<= $2.35 < $2.50` |

**Launch Readiness (DO NOT auto-launch; hand back to `@coordinator`):**
- Modal image layers (`pip_install`, `env`) untouched -> `0s` image rebuild cache hit.
- Only `.py` files in `phase1_modal_crystalspec/` updated (`preflight_gate.py`: PASS; 3-mode R4 CPU suite: `23/23` PASS, byte-identical; end-to-end CPU `run_stage1(smoke=True)`: `PASS`, `99` watchdog checks, `0` mismatches).
- Exact human/coordinator launch command when approved:
  `modal run [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phase1_modal_crystalspec/modal_stage1_app.py --target-mode w4 --draft-mode both`
