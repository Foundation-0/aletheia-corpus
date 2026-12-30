# ASTRA-61-GPU-KERNELS103 — Exclusive RTX 3080 Stage-1 Benchmark for `Moissanite-Labs/kernels#103` (`LPI-431`)

Working directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence`

Harness directory (already sealed & verified by `ASTRA-59`):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/stage1_harness`

Primary deliverables:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/ASTRA61_GPU_KERNELS103_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/KERNELS_103_RESPONSE_WITH_GPU.md`
3. Full run artifacts in `../stage1_gpu_run/` (NO weight checkpoints saved; `WEIGHTS=0`) + `SHA256SUMS`

## Mandatory Execution Rules (Strict K-06 GPU Discipline & SOP-25 Honesty)
1. **Verify Sealed Harness First (CPU, `CUDA_VISIBLE_DEVICES=""`):**
   - Inside `stage1_harness/`, run:
     ```bash
     export CUDA_VISIBLE_DEVICES="" WEIGHTS=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
     sha256sum --check --strict --quiet SHA256SUMS
     python3 -I -B verify_stage1_harness.py tokenizer hygiene ledger stimuli factorial parity promotion evidence
     ```
   - Confirm 100% pass before touching the GPU. Do NOT modify `stage1_harness/` files unless a genuine runtime bug prevents execution (if a bug occurs, document the exact diff and re-verify `verify_stage1_harness.py` + `mutate_stage1_harness.py` 100% kills + 3x R4 parity!).
2. **Exclusive RTX 3080 Execution via `host_resource_guard.py`:**
   - Read `stage1_harness/PROTOCOL.md` completely first.
   - Run `run_gpu_stage1.py --gpu` wrapped in `host_resource_guard.py`:
     ```bash
     cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/stage1_harness
     OUT_DIR="../stage1_gpu_run_$(date -u +%Y%m%dT%H%M%SZ)"
     time env CUDA_VISIBLE_DEVICES=0 WEIGHTS=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
       python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
       --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 1500 -- \
       "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B -u run_gpu_stage1.py --gpu --out "$OUT_DIR"
     ```
   - Note: Do NOT fabricate a whole-system energy counter if none exists on this laptop. Record board NVML power/energy accurately (`nvml_avg_power_w`, `energy_j_per_correct`, `energy_wh_run`, plus explicit board-only vs whole-system disclaimer per SOP-13 & `PROTOCOL.md`).
   - Verify immediately after completion:
     - `teardown.json` confirms `allocated == 0` and `reserved == 0`,
     - `nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader` shows `< 50 MiB` / `0%`,
     - Zero weight files (`.pt`, `.pth`, `.safetensors`, `.bin`, `.ckpt`) exist anywhere under the working directory (`WEIGHTS=0`).
3. **Deep Quantitative & SOP-25 Analysis (`ASTRA61_GPU_KERNELS103_REPORT.md`):**
   - Report ALL 8 arms (`Arm 0` byte pointer, `Arm 1` typed spans + shallow pointer, `Arm 2` bytes + local clause attention, `Arm 3a` typed spans + local clause attention, `Arm 3b` typed spans + local clause attention + cross-clause `G_{t-1}` feedback, `Arm A` full-attention graph control, `Arm B` pure-recurrence no-graph control, and `whole-word pooling` control) across all 3 seeds (`24017`, `24043`, `24089`), all fresh lengths (`4 KiB`, `8 KiB`, `16 KiB`), and historical `16K` `#102` subword streams.
   - Report every predeclared gate from `PROTOCOL.md` honestly (`PASS` / `FAIL` per seed & per length-bank, exact numbers, ZERO cherry-picking or moving goalposts!):
     - Correct answers & strict intact chains vs `Arm 0`
     - Exact write recall, live corrections/attempt, live deletions/attempt (`>= 80%`)
     - False updates explicitly rejected (`>= 90%`)
     - Non-facts predicted `WRITE`/`RETRACT` and current facts predicted `RETRACT` (`<= 3%`)
     - Ambiguous abstention on fresh bank (`>= 80%`)
     - `Arm 3b` vs `Arm 3a` strict delayed-reference hits
     - Serving latency (`<= 110%` of `Arm 0`), peak GPU memory (`<= 1 GiB`), board NVML joules/correct-answer vs `Arm 0`
     - 2x2 binding-vs-authorisation replay deltas across arms
   - **Mandatory SOP-25 Expectation-Mismatch Inversion:** For EVERY arm or branch that surprises or fails a predeclared gate, isolate the exact mathematical/architectural failure mechanism from the saved per-case `.jsonl.gz` logs (no guessing — inspect actual errors: binding misses vs polarity flips vs delayed-reference copy errors vs capacity/priority evictions vs feedback distribution shift between teacher-forcing and online rollout!).
   - State an honest Stage-1 verdict (`PROMOTE_TO_STAGE2` / `PARTIAL_DIAGNOSTIC_WIN` / `FALSIFIED`) and exact minimal Stage-2 architectural fix if any gate failed.
4. **Peer-Ready Response Draft (`KERNELS_103_RESPONSE_WITH_GPU.md`):**
   - Write a crisp, direct, honest peer comment ready to post on `Moissanite-Labs/kernels#103` summarizing BOTH the `#102` 2x2 replay AND the live RTX 3080 Stage-1 benchmark numbers (all 8 arms, exact pass/fail gates, honest energy disclaimer, and next architectural implication).
   - Strict public hygiene: ZERO internal IDs (`ASTRA-*`, `LPI-*`, `SOP-*`, `EXP-*`), ZERO host paths, ZERO em/en dashes, ZERO `@`-mentions, ZERO model/vendor names, British or clean direct technical prose.
5. **Checksums:**
   - Generate `SHA256SUMS_GPU.txt` covering `ASTRA61_GPU_KERNELS103_REPORT.md`, `KERNELS_103_RESPONSE_WITH_GPU.md`, and `$OUT_DIR/{config.json,results.json,teardown.json}`, and verify `sha256sum -c SHA256SUMS_GPU.txt`.
