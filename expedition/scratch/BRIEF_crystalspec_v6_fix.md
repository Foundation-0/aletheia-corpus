# Brief: `crystalspec-v6-fixer` — Fix Cached Taps + Timeout Root Cause + `SOP-25` WT2 W4 Gap (DO NOT LAUNCH MODAL!)

## Context & Hard Spend Discipline
- Modal H200 Stage-1 `v4` (`$0.0837`, `57.9s`) succeeded cleanly through `build_w4_banks` (252 layers), `verify_triton_parity` (`b1=0.000488, b17=0.000977, b32=0.000977`), `BF16` vs `W4` PPL (`C4`: `27.66 -> 30.37` = `1.098x`, `WT2`: `14.29 -> 16.99` = `1.189x`), `train_astra_head` (`0.2206 -> 0.1563`), and `train_manifold_drafter` (`11.17 -> 2.16`).
- Modal `v5` hit `FunctionTimeoutError` at `1200s` (`~$1.51-$1.74`), leaving ONLY **`~$0.54-$0.77`** inside our `$2.50` Phase-1 Modal cap.
- **DO NOT run `modal run` yourself!** Fix all code/timing/accuracy issues, prove them on CPU (`preflight_gate.py` + `test_phase1_r4_cpu.py` + 3-mode R4 parity), write a clean `SOP-25` / `SOP-27` peel report, and hand back a verified `< 240s` (`< $0.35`) `v6` launch package to `@coordinator`.

## Mission (4 Surgical Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phase1_modal_crystalspec/`)

### 1. Root-Cause Autopsy of `v5` `1200s` Timeout (Read `stage1_runtime.py` + `modal_stage1_full_qwen3_4b_v5.log`)
- Inspect `HFAdapter.taps_fn`, `eval_spec_arm`, `measure_2x2`, `kv_spec_rollout`, `spec_decode_bench`, `graph_decode_bench`, and `rotated_bench_windows`.
- **Suspected Primary Bug:** `astra_chain_fn` and `manifold_chain_fn` call `adapter.taps_fn(ctx)` inside EVERY speculative cycle, executing a FULL UN-CACHED `model(ctx)` prefill forward pass on every step instead of reusing the target hidden states `(u, h)` ALREADY computed during `adapter.prefill` / `adapter.extend`!
- **Verify EVERY other possible bottleneck:**
  - `coupled_identity_check` / `eval_spec_arm` (`coupled_prompts=16`, un-cached `logits_fn(ctx)` loops!).
  - `graph_decode_bench` (`StaticCache` / `CUDAGraph` compatibility with `transformers 5.x` and `TritonW4Linear` — does CUDA graph capture hang or crash on `transformers 5.x` `StaticCache`?! Verify carefully!).
  - Missing `watchdog.check(...)` + timestamped `print(..., flush=True)` progress markers inside `eval_spec_arm`, `measure_2x2`, `rotated_bench_windows`, and `run_q2_arm` so we ALWAYS see exact per-stage wall times in the log!

### 2. Fix Cached Target Taps (`0` Extra Target Forward Passes During Speculative Rollout!)
- Upgrade `HFAdapter` (and `ToyAdapter` for CPU parity!) so `prefill(ids)` and `extend(ids, state)` return/cache the 3-tap hidden features `(u, h)` **from the exact same target forward pass** (`output_hidden_states=True` or lightweight forward hooks on `tap_layers` so we don't even allocate all 36 layers' hidden states — hooks on just the 3 `tap_layers` + final norm = ZERO extra memory overhead and ZERO extra target forward passes!!).
- On `crop(state, n)`, slice the cached tap buffer `u, h` to length `n` cleanly so the drafter ALWAYS sees the exact accepted prefix's `(u, h)` (100% zero leakage, 100% mathematically identical to recomputing `taps_fn(committed + (x,))`, verified bit-for-bit on `ToyAdapter` AND in R4 CPU tests!).
- For `coupled_identity_check`: keep strict zero-mismatch verification (e.g. `coupled_prompts=4` with KV-cached incremental logits instead of un-cached O(L^2) `logits_fn`, OR exact cached target comparison — ZERO weakening of `zero_target_mismatch == 0`!).
- Add explicit `print(f"[stage1] {phase} elapsed={...:.1f}s spent=${...:.4f}", flush=True)` + `watchdog.check(phase)` at EVERY sub-phase AND inside prompt loops.

### 3. `SOP-25` / `SOP-27` Peel of `v4` W4 `WT2` PPL (`16.99 / 14.29 = 1.189x > 1.10x` Gate!)
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SOP27_WHY_PEEL_V4_V5_STAGE1.md` (mandatory per auto-SOP27 hook!).
- Diagnose WHY raw RTN symmetric `W4_g128` (`build_w4_op` in `triton_w4_h200.py` / `w4_manifold_drafter.py`) got `C4 = 1.098x` (PASS) while `WT2 = 1.189x` (FAIL > `1.10x`):
  - Check `quantize_w4_group` (`w4_manifold_drafter.py`): currently uses naive `amax / 7.0` with ZERO MSE clip-search (`alpha in [0.75..1.00]`) and ZERO `SiliQuant` `H_a` / `ffn_down` loud-column clipping!
  - Note: **pure offline MSE-optimal clip-search on group scales (`alpha` grid search minimizing `||W - Q(W)||_2^2` per `(row, group)` — zero runtime overhead, IDENTICAL packed `uint32` striped layout, IDENTICAL `triton_w4_h200.py` kernel, `~1.5s` GPU build time!)** AND/OR optional `LPI-332b` `2x2 Block-Cayley` / `ffn_down` loud-column check — test on a small local CPU model (`Qwen2.5-1.5B` or synthetic heavy-tailed weights — ZERO GPU needed if local GPU unavailable, or exact analytical/CPU test on cached `Qwen2.5-0.5B`/`1.5B` weights!) how much pure offline MSE clip-search (`alpha` grid) cuts symmetric `W4_g128` quantization error & WT2 PPL ratio at **ZERO runtime cost**!
  - Implement the cleanest **zero-runtime-tax** W4 scale improvement in `quantize_w4_group` (keeping exact pack/unpack parity and `verify_triton_parity`!).

### 4. Tighten `modal_stage1_app.py` Guardrails for `v6` (`<= $0.40` Hard Cap!)
- Set default `modal_stage1_app.py` hard timeout to `360s` (6 min, max `~$0.45` hard ceiling so total Modal Phase-1 spend stays strictly `<= $2.40 < $2.50`!) and watchdog hard cap `max_wall_s=300`, `max_usd=0.40`.
- Re-run `preflight_gate.py` + `test_phase1_r4_cpu.py` across ALL 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and verify `0` bare asserts, `100%` byte-identical deterministic digest, and exact cached-tap parity vs un-cached `taps_fn`!

## Completion Protocol
Post a compact (`<= 8` lines, `<= 1500 B`) `[done]` receipt on the board with: (1) exact root cause of `v5` `1200s` timeout, (2) exact cached-tap & W4 scale fixes + R4 3-mode verification, (3) estimated `v6` wall time & USD cost, and (4) path + SHA-256 of `SOP27_WHY_PEEL_V4_V5_STAGE1.md`, then park on `swarm_wait`.
