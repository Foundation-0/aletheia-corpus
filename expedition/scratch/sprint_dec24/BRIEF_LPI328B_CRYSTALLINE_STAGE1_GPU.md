# Stage-1 RTX 3080 Dispatch Brief: `LPI-328b` Track B (`Crystalline-Context-1.5B`, Run 2)

**Status:** CPU foundation 100% verified and sealed (`PASS LPI-328B CPU PREP`, 3-mode R4 stdout SHA-256 `b30bda192edf...`, `15/15` planted faults, `0` bare asserts). Ready for immediate single-worker RTX 3080 dispatch the instant Track A (`SchurDiff-0.5B-Coder`) exits cleanly and GPU cools `<= 60 C`.

---

## 1. Pre-Verified Offline Inputs & Reusable CPU Modules (Zero Re-Build Needed)
All files live in `~/Projects/expedition/scratch/sprint_dec24/crystalline_context_s1/`:
- **`manifest_b.json`** (`sha256=afad53febf8e...`, `980 KB`): Pins `Qwen/Qwen2.5-1.5B` (`8faed761d45a...`, weight blob `8bff19ad30d8...`), WT2 train (`2,049` V5 cal matching V3/V4/V5 bit-for-bit + `32,768` fit in `256 x 128` windows), WT2 test (`1,025` IDs), and `600` unique-hostname C4 docs (`[0, 600)` of `13,371`, `257` IDs = `256` targets each, `0` overlap with WT2 or Track C `[2048, 2648)`). Verify `sha256sum -c manifest_b.sha256` at startup.
- **`partition_and_nulls.py`** (`sha256=e6693dbed0b8...`): Import directly for `PROTECTED = (0, 26, 27)`, `partition_channels()`, `permute_and_slice_ffn_torch()`, `make_swapped_window_pairs(256, seed=328)`, `paired_arm_order()` (Thue-Morse), `binom_upper_tail_exact()`, and `holm_adjust_exact()`.
- **`verify_crystalline_cpu_prep.py`** (`sha256=55174adc2caa...`) & `replay_cpu_prep.sh`: Re-verify anytime offline (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 bash replay_cpu_prep.sh`).

---

## 2. Exact Architecture & V5 Peel Upgrades Baked Into Run 2
1. **Protected Boundary/Jacobian Islands (`{L0, L26, L27}`):** Full width (`8,960` FFN), V5 `W4A16_g128` weights, **FP32 accumulation AND FP32 residual addition + projection outputs** (curing V4/V5's `L26` `55x` Jacobian cliff and token-0 KL spike!).
2. **Compact Context-Branch Layers (`L1..L25`, `25` layers, exact `25/35` fixed union even at `B = 32`):**
   - Calibrate scores `E_train[h_j^2] * ||W_{down}[:, j]||_2^2` on the `2,048` WT2 cal inputs; partition via `partition_channels()` into `core = 24 x 256 = 6,144` (`48` groups of `128`), `ctx = 1 x 256 = 256` (`2` groups of `128`), `pruned = 10 x 256 = 2,560` (**`294,912,000`** projection params deleted, `0` padding!).
   - Call `permute_and_slice_ffn_torch(w_gate, w_up, w_down, part["kept"])` **BEFORE** refitting V5 `W4A16_g128` scales (train-weighted 9-clip symmetric RTN, `1.00..0.80`).
   - Context branch (`c_0 = 0`, reset per document, ZERO cross-request sharing): `y_ctx_t = g_ctx (*) (z_t (*) (1 + tanh(P (Q c_{t-1}))))`, `c_t = 0.875 * c_{t-1} + 0.125 * z_t`, `Q in R^{32 x 256}`, `P in R^{256 x 32}` (zero-init `P`), gains `g_core in R^{6144}, g_ctx in R^{256}` (init `1`). Fuse gain + EMA state update directly inside the SwiGLU kernel.
3. **Mandatory V5 Why-Peel Kernel & Timing Fixes (`SOP27_WHY_PEEL_GPU_ASYNC_MCP_V5.md`):**
   - **Fix 1 (`BK = 128`, `4`-warp `uint32` W4 kernel):** Replace V5 `_gemv` `BK = 16` (`8x` redundant scale reloads + `2`-warp register pressure -> `179.9 GB/s`) with `BK = 128` outer loop loading each group-128 scale ONCE per group, `num_warps = 4`, and atomic/warp epilogue eliminating separate `_reduce` where possible (targeting `240+ GB/s`).
   - **Fix 2 (Thue-Morse Parity + Continuous Timing):** Replace `len(rows) % 2` with `paired_arm_order(pair_idx, names)` (`Thue-Morse`) AND drop V5's `20 ms` per-epoch idle sleep (`bench_v5.py:131`, which created the `4 % 2 == 0` `100 ms` PMU phase-lock `+3.22%` artifact!); run continuous back-to-back pairs and discard straddling pairs without sleeping.
   - **Fix 3 (Both `free` AND `frozen`-state Fidelity Reporting):** Report `KL(FP32_ref || packed)` for both independently evolved (`free`) AND `frozen`-state trajectories alongside `L26` worst-token rel-L2 (`<= 0.02` including pos 0) and explicit `L26` FP16 ablation (`>= 2x` error cut).

---

## 3. Guarded Run-2 Execution Protocol & Locked Kill-Gates (`2,700 s` Cap, Kill on Quality Before Timing)
- **Host Guard & Safety (V5 pattern):** Offline (`HF_HUB_OFFLINE=1`), idle GPU `0`, `>= 12 GiB` host RAM, start `<= 60 C`, `20 Hz` `SEIG-5` telemetry (pause `78 C -> <= 75 C`, hard stop on `0xc8` or Xid), peak VRAM `<= 7.5 GiB`, `allocated_exit = 0 B`, `post_exit < 50 MiB`, `seed = 328`.
- **Step 1 (Layerwise Fit, Stream 1 Layer at a Time):** Cache the `32,768` WT2 fit positions (`256 x 128`) on host. Fit gains + `P, Q` per layer to frozen Full W4 FFN outputs (`128` AdamW steps/layer x `256` positions, relative squared error, `LR = 0.003`) for all 3 matched-param arms:
  - **Candidate `B`:** true causal EMA `c_{t-1}`.
  - **Control (i) `null_memoryless`:** identical params, `z_t` replaces `c_{t-1}`.
  - **Control (ii) `null_swapped_fit`:** pair `256` windows via `make_swapped_window_pairs(256, seed=328)` during fit ONLY; evaluate on true `c_{t-1}` at test!
- **Step 2 (Quality & 600-Doc Paired Holm Gate: KILL HERE BEFORE TIMING IF FAILED):**
  - Score packed weights on all `600` C4 docs (`256` targets each) + V5's `4` WT2 test windows (`1,024` targets).
  - **Pass:** Lower mean NLL per C4 doc against BOTH Control (i) and Control (ii) with exact `Binomial(n, 1/2)` Holm-adjusted `p < 0.01` across the global 6-test family (`>= 337/600` strict wins if `0` ties -> `holm6 = 0.00855 < 0.01`!), `>= 1%` aggregate C4 PPL gain over EACH control, `<= 1.12x` contemporaneous Full W4 C4 PPL, AND `<= 20.1` PPL on V5's 4 WT2 windows.
- **Step 3 (Numerical Fidelity & `L26` Ablation Gate):**
  - First `32` C4 docs, first `16` positions, `B in {1, 2, 8, 32}`, packed vs same-weight FP32 shadow (both `free` and `frozen` states recorded).
  - **Pass:** Mean `KL(ref || packed) <= 0.001` at every `B`, worst token rel-L2 after `L26 <= 0.02` (incl. pos `0`), AND `>= 2x` reduction in worst `L26` error vs `L26`-only FP16 ablation.
- **Step 4 (End-to-End Decode Timing & Read-Tax Gate):**
  - At `B in {1, 2, 8, 32}`: warm `2 s` per arm, then `64` Thue-Morse-alternated paired blocks of `16` forced decode tokens after `128`-token prefill on cycling C4 streams (including state, KV, head, dispatch, sync).
  - **Pass:** Median paired wall ratio (`baseline / candidate`) `>= 0.95x` vs V5 sparse Normal at `B = 1, 2` AND `>= 1.10x` vs dense W4 at **BOTH** `B = 8` and `B = 32`; paired `fixed` vs `read-on` overhead `<= +1.5%` at every `B` (`read_tax <= 0.1%`).
- **Step 5 (R4 Deterministic Replay):** Save `replay_crystalline_s1.json` + `.sha256` and ship 3-mode offline CPU verifier (`-I -B`, `-I -O -B`, `-I -B -W error`, `Assert = 0`, `>= 20` planted faults). Zero cloud H200 spend (`$40`) until ALL 5 steps PASS!
