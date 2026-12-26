# Brief: Live RTX 3080 Stage-1 Execution of `Inkling-2-Mini` (`S-01` Functional Active-Loop Slice + Hybrid Offload, `LPI-352`/`LPI-353`)

STRICT `H4`: ZERO Claude anywhere. ZERO downloads (`HF_HUB_OFFLINE=1`). ZERO paid cloud spend. ZERO HF uploads (staging ONLY under `[REDACTED_SECRET:unix_home_path]/hf-releases/inkling2-mini-s01-stage1/`, `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!). ZERO `git push`.

## Hardware & Admission Guard (`K-06` — MANDATORY!)
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for ALL PyTorch/CUDA execution.
- Wrap EVERY GPU execution in:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- <cmd>`
- Set `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `HF_HUB_OFFLINE=1`.
- Init `cuda:0` before `reset_peak_memory_stats()`, flush `INKLING2_LIVE_VERDICT.json` BEFORE teardown, verify `torch.cuda.memory_allocated()==0` and `nvidia-smi < 50 MiB` on exit!

## Primary Local Inputs (ALREADY CACHED — ZERO Downloads!)
1. Dry-run verified builder & exact-Q oracle already on disk:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/inkling2_s01/build_inkling2_s01_rtx3080.py`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/inkling2_s01/verify_s01_functional_slice_q.py` (already passed exact-Q!)
2. Full cached `thinkingmachines/Inkling-2-Mini` (`18.805 GiB`, Apache-2.0, `3,138,028,032` unique stored params per 8-expert active slice, `5,377,804,800` looped applications across 12x3 middle layers, `sconv_kernel_size=4`, `log_scaling_n_floor=8192`, `log_scaling_alpha=0.1`).
3. Prior local staging `[REDACTED_SECRET:unix_home_path]/hf-releases/Inkling-2-Mini-Siliquant-A16-H1/` (`993M`) & `[REDACTED_SECRET:unix_home_path]/hf-releases/staging-siliinkling-2-mini-forma-v2/` (`14G` — inspect `siliquant_h1_receipt.json` & `config.json` first so we reuse any existing fast loader/dequant kernel cleanly!).

## Engineering Mission (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/inkling2_s01/`)
1. **Run & Harden `build_inkling2_s01_rtx3080.py --live` under `host_resource_guard.py`:**
   - First check `--dry-run --check-meta` on CPU (fast!), inspect any custom modeling/dequant requirements of `thinkingmachines/Inkling-2-Mini` (mixed NVFP4/MXFP8), and fix any schema/loader friction cleanly.
   - Execute a REAL guarded RTX 3080 live benchmark of **Text-Only `Inkling-2-Mini` (`vision` + `mtp` stripped!)** on our 8 GiB GPU comparing:
     - **(a) Full Hybrid Offload Control:** shared looped trunk + attention + `sconv` + routers + hot experts resident in `<= 6.5 GiB` VRAM, streaming cold experts from pinned CPU RAM (exact lossless output parity!).
     - **(b) `S-01` Functional-Slice Active-Expert Pruning (domain-sliced vs matched random/magnitude expert null!):** profile real router activation frequencies on a disjoint calibration slice (e.g. code/math vs prose/general, strictly disjoint from held-out eval prompts!), prune/retain top-$k$ functional experts per layer so the **entire text model fits 100% resident inside `<= 6.5 GiB` VRAM (ZERO CPU expert streaming!)**, and measure:
       - held-out **in-domain NLL / PPL** vs **out-of-domain NLL / PPL** vs **matched random-expert & magnitude-expert nulls** (testing whether `S-01` functional specialization beats matched nulls on real 18.8 GiB `Inkling-2-Mini` weights!),
       - real **RTX 3080 `tok/s`** (prefill + decode), **peak VRAM GiB** (`<= 7.2 GiB`), and **real NVML** (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + temperature + thermal disclaimer!).
   - Also verify **`A3` per-row causal activation quantization (`0` prefix logit leakage!)** on `Inkling-2-Mini`'s `sconv_kernel_size=4` causal convolutions + **`LogPower-Pos`** exact match to native `log_scaling_n_floor=8192, alpha=0.1`!
2. **Honest Law-4 Kill Gate:**
   - **PASS / STAGE:** ONLY if `S-01` active-expert slice fits `<= 7.2 GiB` VRAM, runs `>= 10 tok/s` decode on RTX 3080, beats BOTH matched random-expert AND magnitude-expert nulls on held-out in-domain NLL/PPL, and clears `A3` `0` prefix leakage -> stage cleanly in `[REDACTED_SECRET:unix_home_path]/hf-releases/inkling2-mini-s01-stage1/` with `SHA256SUMS` + Apache-2.0 `LICENSE` (ZERO HF upload!).
   - **PARTIAL/HOLD or KILL:** If router entropy is too flat to retain quality in 8 GiB (or hybrid streaming is required for lossless NLL), record the EXACT numbers, router entropy/concentration profile, and honest `PARTIAL/HOLD` or `KILL` verdict (ZERO fake passes, ZERO staging of broken weights!).

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/inkling2_s01/`)
1. `INKLING2_S01_ARCHITECTURE_AND_BUDGET.md` (complete exact byte/VRAM breakdown + live RTX 3080 findings + `LPI-333b` gauge-obstruction connection).
2. `INKLING2_LIVE_VERDICT.json` (all exact tok/s, NLL/PPL vs matched nulls, router concentration stats, peak VRAM, NVML telemetry, SHA-256s).
3. Verify `verify_s01_functional_slice_q.py` passes 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error` byte-identical) and `WEIGHTS=0` inside `expedition/`.
4. Concise receipt (`<=30 lines`) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/INKLING2_S01_LIVE_RECEIPT.md`.
