# ASTRA-40-GPU · Breaking the 64K–128K Graph-Memory Eviction Cliff via Min-Margin Priority Eviction inside the Fused CUDA Reader

## 1. Scientific Mandate & Exact Starting Anomaly
`ASTRA-38-GPU` (archived in `../astra38_gpu_precast_pareto_64k/`, READ-ONLY — NEVER modify anything inside `../astra38_gpu_precast_pareto_64k/`!) exposed a razor-sharp **Expectation-Mismatch Inversion**:
- Frozen `C+G-NL5` with pre-cast BF16 operands (`2.24M` ComplexSpinor backbone + `19,689p` learned graph reader, `1` fused 256-thread CUDA block per sequence) wins **15/15** strict serving comparisons (`B=1: 5,188.7 tok/s`, `B=128: 386,998.5 tok/s`, `64.55x` tok/s & `83.41x` tok/J vs `A-precast`), holds flat **`64.96 MiB` VRAM** across `4K -> 64K`, AND extracts **`17,990 / 18,432` (`97.60%`) exact facts and `1,152 / 1,152` (`100.00%`) exact questions at `64K`**.
- Yet at `64K`, exact retrieval collapsed from `95.31%` (`16K`) and `93.06%` (`32K`) down to **`16.75%`** (`193/1,152`), with **`906 / 959` (`94.5%`) of all misses caused solely by 32-entry FIFO eviction** triggered by `26,462` spurious off-gold WikiText prose writes (`6,302` evictions). Unlimited replay of the exact same accepted events recovered **`1,099 / 1,152` (`95.40%`)**!
- Meanwhile, retraining the write head with negative prose penalty (`cal2`) killed evictions (`0`) but damaged true fact recall (`17,990 -> 14,426`, `63.63%` flat, `0/10` on archived `2K/4K` and `4K/8K` grids).

**Core Hypothesis (Bare-Operator Surgery — ZERO Backbone or Head Retraining!):**
The frozen `NL5` write head ALREADY separates true facts from spurious WikiText prose by write-confidence margin `z_write`. The `64K` collapse is caused by **blind FIFO eviction**, which evicts high-confidence early facts whenever low-margin prose false positives fill the `M=32` table.

Replace blind FIFO inside the single fused 256-thread CUDA kernel (`nl5_priority.cu`) with **Min-Margin Priority Admission + Eviction** (`MINMARG`):
1. When a write triggers for key `k = (src, rel)` with value `dst` and continuous write-confidence score `s = z_write` (exact pre-threshold margin computed by the existing write head before discretization — inspect `../astra38_gpu_precast_pareto_64k/nl5.cu` and `memory.py` to use the exact native write confidence signal!):
   - **Case 1 (Key Hit — Exact Overwrite Preservation):** If key `k` is ALREADY in the table, update its value `dst`, score `s`, and timestamp `t` in place! (Never reject an overwrite of an existing key even if its margin is slightly lower than the previous write!)
   - **Case 2 (Key Miss, `count < M`):** Insert `(k, dst, s, t)` in the next free slot.
   - **Case 3 (Key Miss, `count == M`):** Find the slot `j*` with **minimum score `s[j]`** (tie-break by **oldest timestamp `t[j]`**, so equal scores reduce strictly to FIFO).
     - **Strict Admission Gate:** Admit the new key (replacing slot `j*`) **IF AND ONLY IF** `s > s[j*]` (or `s == s[j*]` and newer — check exact tie-break cleanly in preregistration!). If `s < s[j*]`, **REJECT** the incoming low-margin write, preserving all `M` higher-margin entries!
2. Notice TWO exact structural properties:
   - On clean streams with `<= M` distinct keys, `MINMARG-M` is **100% bit-identical** to `FIFO-M`!
   - On long noisy streams (`64K`, `128K`), at **fixed `M=32` slots** (`+128 bytes` per sequence for `float score[32]`), low-margin prose false positives CANNOT evict high-margin true facts!

## 2. Preregistered Experimental Matrix (Write & Hash `PREREGISTRATION.json` BEFORE Any Test Run!)
Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra40_gpu_priority_eviction_128k/` (create cleanly; read frozen weights/inputs read-only from `../astra38_gpu_precast_pareto_64k/` — NEVER modify the parent archive!).

Test **five** clean, frozen-head deterministic graph-table operators on the exact same frozen `NL5` weights (3 seeds `24017, 24043, 24089`, matched pre-cast BF16 backbone):
1. **`FIFO-32` (Baseline):** Exact reproduction of `ASTRA-38-GPU` `NL5-precast` (`M=32`, FIFO eviction).
2. **`MINMARG-32` (Primary Zero-Capacity-Bloat Test):** `M=32` slots, strict Min-Margin Priority Admission + Eviction (`+128 B`/seq, zero retraining!).
3. **`FIFO-128` (Capacity-Only Control):** `M=128` slots, blind FIFO eviction (isolates pure table size vs priority eviction, especially at `128K`!).
4. **`MINMARG-128` (Priority + Modest Capacity):** `M=128` slots, Min-Margin Priority Admission + Eviction (`~3 KiB`/seq).
5. **`TAU-MINMARG-32` (1-Scalar Validation-Locked Write Threshold + `MINMARG-32`):** Fit ONLY ONE scalar additive write-logit offset `delta_tau` on the validation split (strictly locked in `LOCK.json` + SHA-256 BEFORE opening test/long splits!) to test whether mild scalar precision calibration eliminates extreme-value (Gumbel) prose spikes at `128K` without hurting `2K/4K` or `4K/8K` archive grids!

### Mandatory Benchmarks & Adversarial Falsifiers (Laws 2, 3, 4 — Zero Softballs!)
1. **Uninterrupted Continuous Streaming Ladder (`16K`, `32K`, `64K`, AND `128K`!):**
   - Exact same 6 suites (`1-hop`, `2-hop`, `3-hop`, `4-hop`, `Overwrite`, `Passive`), 3 paired seeds (`24017, 24043, 24089`), uninterrupted `4,096`-byte slabs with ZERO state reset!
   - Also run dense `C-precast` control (confirm `0.00%`) and `A-precast` at `16K/32K/64K` (re-use or measure `128K` prefill latency/memory cleanly ONLY if it fits safely under the `73%` allocator cap on 8 GB VRAM — if `A-precast` OOMs or exceeds the safe VRAM ceiling at `128K`, record the exact deterministic KV-cache memory formula + largest safe `T` cleanly without crashing the GPU!).
   - Measure **End-to-End Prefill + 7-byte decode latency (`ms`, `tok/s`) AND Peak VRAM (`MiB`)** across `16K, 32K, 64K, 128K` for `C-precast`, `FIFO-32`, `MINMARG-32`, `FIFO-128`, `MINMARG-128`, `TAU-MINMARG-32`!
   - Full attribution table at `16K/32K/64K/128K`: exact facts detected, off-gold writes emitted, off-gold writes **rejected by min-margin admission gate**, true facts evicted, misses rescued by unlimited replay, and exact accuracy per suite!
2. **Extreme-Value Margin Distribution Diagnostic (Why-Peel the Tail!):**
   - Extract exact distributions (quantiles `p01, p05, p10, p25, p50, p75, p90, p95, p99, max`, mean, std) of `z_write` for:
     - True gold fact writes vs spurious off-gold WikiText prose writes at `16K, 32K, 64K, 128K`!
   - Compute empirical per-prompt tail crossover rate: fraction of prompts where `max(prose z_write) > min(true_fact z_write)`! Explain honestly whether any remaining `64K/128K` errors come from (a) missed fact detections, (b) extreme-value prose spikes exceeding a true fact's margin, or (c) `M` capacity exhaustion!
3. **Adversarial Stress Tests (Explicit Falsifiers for Min-Margin!):**
   - **Adversary A — Exact Overwrite Under Lower Margin:** Verify on synthetic + real overwrite pairs that updating an existing key ALWAYS succeeds in-place even when the new write has lower margin than the old write (and test whether storing `s_new` vs `max(s_old, s_new)` matters!).
   - **Adversary B — True-Fact Overflow (`40` and `48` distinct genuine facts in an `M=32` table!):** Measure HONESTLY what happens when genuine gold facts exceed table capacity `M=32` (comparing `FIFO-32`, `MINMARG-32`, `FIFO-128`, `MINMARG-128`) — exposing the exact boundary where `MINMARG-32` loses older/lower-margin true facts while `M=128` retains `100%`!
   - **Adversary C — Archive Regression & Zero-Drift Gate:** Verify `2K/4K` and `4K/8K` archived grids (`10/10` cells + `G5` `22/22` ablations) for `MINMARG-32`, `FIFO-128`, `MINMARG-128`, and `TAU-MINMARG-32`!
4. **Full Symmetric Pre-Cast BF16 CUDA-Graph Serving (`B = 1, 8, 32, 64, 128`, 3 seeds):**
   - Measure `tok/s`, `us/step`, `Delta us` vs `C-precast` AND vs `FIFO-32`, Peak MiB, NVML board `W`, `tok/J`, `J/tok`, and CUPTI device ops for `A-precast`, `C-precast`, `FIFO-32`, `MINMARG-32`, `FIFO-128`, `MINMARG-128`, `TAU-MINMARG-32`!
   - Verify **zero parity diffs** across all `67,104` serving bytes (fused CUDA kernel vs independent pure-Python/PyTorch reference online replay of the exact same eviction/admission rule!) AND independent online replay check across `16K/32K/64K/128K`!

## 3. Strict Host Guard, Verification, & Publication Discipline
- **Host Resource Guard (MANDATORY for EVERY GPU worker!):**
  - Run GPU workers serially through `$HOME/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds <N> -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ...` with `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, and `torch.cuda.set_per_process_memory_fraction(0.73, 0)`!
  - Verify `torch.cuda.memory_allocated() == 0` before exit AND fresh post-exit `nvidia-smi` `<= 5 MiB` after EVERY GPU worker; record exact worker resource & NVML energy receipts in `WORKERS.csv` and `WORKER_ENERGY.csv`!
- **Exact Audit & Reproducibility (Pure Stdlib CPU Verifier):**
  - Write `verify_astra40_gpu.py` and `mutate_astra40_gpu.py` (pure stdlib, `CUDA_VISIBLE_DEVICES=""`, **ZERO bare `assert`s** verified by AST, `100%` mutation kill rate with `0` survivors across all serving, parity, attribution, adversary, and `SHA256SUMS` families!).
  - Run `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, byte-identical stdout) on BOTH scripts and store digests in `R4.json`!
  - Generate publication SVG chart `PRIORITY_EVICTION_128K.svg` (showing `16K/32K/64K/128K` accuracy curves, extreme-value margin distributions, and `B=1..128` serving Pareto) and seal `SHA256SUMS`!
- **Final Report (`ASTRA40_GPU_REPORT.md`):**
  - Write a clear, concise, radically honest report at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra40_gpu_priority_eviction_128k/ASTRA40_GPU_REPORT.md` covering every preregistered gate, exact numbers, honest adversary boundaries (including where `M=32` breaks under `>32` true facts and extreme-value prose tails), NVML energy, `3x R4`, mutation kill count, and `SHA256SUMS` verification!
