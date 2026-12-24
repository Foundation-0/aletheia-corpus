# Mission: Track C (`LPI-328c`, `ahrazzle/Hermitian-Weft-151M`, `37.9M` Pilot) Stage-1 on HF Jobs `l40sx1`

## Strict Budget & Safety Constraints (PI Approved — `$7.50` Total HF Account Balance)
- **ONE single paid job launch max (`--flavor l40sx1 --timeout 40m` -> hard worst-case cap `$1.20`, expected `~$0.35-$0.65`).**
- **ZERO retries on paid GPU if the job errors** — pull logs, diagnose root cause, and stop so coordinator reviews first.
- **ZERO Claude usage (`H4` permanent).**
- **NO secrets printed/logged.** Track C is 100% self-contained (`manifest_c.json` + `wiki.train.raw` uploaded into the private bucket; zero external HF model downloads needed!).
- **DO NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` or `cartography/`** (0-LLM corpus compile is running concurrently).

## Step 1: Read Required Specs & Pre-Verified Modules
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md` (`hf jobs run`, `hf buckets`).
2. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/HF_HALO_TAKEDOWN_AND_IMAGE_RECEIPT.md`.
3. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/BRIEF_LPI328C_HERMITIAN_WEFT_STAGE1_GPU.md` in full.
4. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/hermitian_weft_s1/` (`hermitian_weft_model.py`, `build_manifest_c.py`, `verify_hermitian_weft_cpu_prep.py`, `manifest_c.sha256`).

## Step 2: Build Complete Stage-1 Runner + 0-Shared-Code Offline R4 Verifier
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/hermitian_weft_s1/`:
1. Create `train_eval_hermitian_weft_s1.py` implementing ALL 4 steps of `BRIEF_LPI328C_HERMITIAN_WEFT_STAGE1_GPU.md` with ZERO shortcuts and ZERO bare `assert`s:
   - Startup `sha256` verification of `manifest_c.json` (`4f56cc266227...`) and `wiki.train.raw` (`9e9fa1ad55b1...`) passed via CLI paths (no hardcoded `[REDACTED_SECRET:unix_home_path]/...` paths!).
   - **Step 1 (Pre-Train GPU Causality & Parity Gate — FAIL-CLOSED):**
     - FP32 forward suffix-mutation check on `candidate` at all 4 within-frame offsets (`cut in {508, 509, 510, 511}` and `{8, 9, 10, 11}`): require identical past argmax AND max FP32 logit diff `<= 1e-5`.
     - Verify `delta_memory_chunked` vs `delta_memory_sequential` max diff `<= 1e-5` in FP32 on GPU.
   - **Step 2 (Sequential 4-Arm Equal-FLOP Training, `seed = 328`):**
     - Arms: `candidate`, `static_haar`, `additive_memory`, `flat_sliding8` (`d=512`, `37.89M` / `25.31M` flat, `use_chunked=True`).
     - BF16 weights/acts (FP32 master/RMSNorm/delta-state), AdamW `(0.9, 0.95)`, weight decay `0.1`, grad clip `1.0`, `5%` linear warmup (`51` steps) -> cosine decay to `10%` of peak LR `5e-4`.
     - `1,024` updates x `4,096` bytes (`8` seqs x `512` bytes/update = `4,194,304` bytes/arm): `6` random `512`-byte slices from `wiki.train.raw` (`75%`) + `2` fresh `generate_binding_draw(rng, length=512)` (`25%`, strictly disjoint from `seed=329` eval). Hold `C4` 100% out of training!
     - Loss: mean next-byte CE across all `511` targets + `1.0 * CE(final answer digit)` on the 2 binding sequences.
     - Log exact analytical & measured training FLOPs (`candidate / flat_sliding8 <= 1.10x`), peak VRAM, wall time per arm, and continuous `20 Hz` NVML telemetry (hard stop on `0xc8` throttle / Xid / NaN / Inf / OOM).
     - Save each arm's checkpoint & per-arm metrics to `--out-dir` immediately after finishing that arm so partial progress is never lost!
     - Include `--smoke-cpu` flag (`d=64`, `4` updates, `8` C4 docs, `8` binding draws) for fast offline CPU preflight!
   - **Step 3 (Held-Out C4 BPB, Length-2048 Binding, Holm-6 & Post-Train Causality):**
     - Evaluate ALL 4 trained checkpoints on all `600` C4 docs (`2,049` bytes -> `2,048` next-byte targets, BPB = `NLL / ln(2)`) and all `600` `manifest_c.json` binding draws (`length = 2,048`, `seed = 329`, exact final-digit argmax accuracy).
     - Exact `Binomial(n, 1/2)` sign test on strict non-ties with Holm-6 (`m=6` global family: A's 2 `p=1` slots + B's 2 conservative `p=1` slots + C's 2 tests; also log exact wins/losses/ties and raw `p`!).
     - Gates:
       1. C4 BPB vs `static_haar`: Holm-6 `p < 0.01`, mean BPB gain `>= 0.02`, AND mean C4 BPB within `+0.01` of `flat_sliding8`.
       2. Length-2048 Binding vs `additive_memory`: Holm-6 `p < 0.01`, absolute accuracy `>= 90%` (`>= 540/600`), AND `>= +10 pp` over `additive_memory`.
       3. Post-train FP32 4-offset suffix-mutation causality re-check on trained `candidate` checkpoint (`identical past argmax`, `max_diff <= 1e-5`).
   - **Step 4 (Replay & Clean Exit):**
     - Write `HERMITIAN_WEFT_STAGE1_REPORT.md`, `replay_hermitian_weft_s1.json` (containing full 600-element per-doc BPB arrays & 600-element per-draw binary accuracy arrays for all 4 arms, exact hashes, FLOPs, VRAM, wall, causality diffs, NVML summary), and `replay_hermitian_weft_s1.sha256` to `--out-dir` BEFORE exit.
     - Free CUDA tensors, run `gc.collect()` + `torch.cuda.empty_cache()`, verify `torch.cuda.memory_allocated() == 0`.
2. Create `verify_hermitian_weft_s1.py` (0-shared-code offline CPU verifier, `0` bare `assert`s, `>= 14` planted semantic faults: tampered hash, acausal pre/post diff > 1e-5, chunk-seq diff > 1e-5, FLOP ratio > 1.10, Holm-6 p >= 0.01, BPB gain < 0.02, flat_sliding8 gap > +0.01, binding < 90%, binding margin < +10 pp, NVML 0xc8/Xid fault, nonzero exit VRAM, NaN/Inf, wrong doc/draw count, swapped winner).
3. Create `cloud_run_c.sh` targeting image `pytorch/pytorch:2.6.0-cuda12.4-cudnn9-runtime` (installs ONLY `nvidia-ml-py` if missing; invokes `python3 -I -B /mnt/lpi328c_s1/in/train_eval_hermitian_weft_s1.py ... --out-dir /mnt/lpi328c_s1/out`).

## Step 3: Zero-Cost Local Preflight (MANDATORY Before Launching Paid Job)
1. Run `train_eval_hermitian_weft_s1.py --smoke-cpu` on local CPU (`CUDA_VISIBLE_DEVICES=""`) using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` and verify clean end-to-end execution + replay output!
2. Run `verify_hermitian_weft_s1.py` in 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) on the smoke replay (with `--allow-smoke` or self-test faults) and confirm identical stdout SHA-256 + `>= 14` faults caught + `0` bare `assert`s!
3. Upload ONLY clean input files (`hermitian_weft_model.py`, `build_manifest_c.py`, `train_eval_hermitian_weft_s1.py`, `cloud_run_c.sh`, `manifest_c.json`, `manifest_c.sha256`, and `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/wiki.train.raw`) to `hf://buckets/ahrazzle/jobs-artifacts/lpi328c_s1/in/`.
4. Run `hf jobs run --dry-run ...` with the exact command and verify exit `0`.

## Step 4: Launch Single L40S Job & Wait for Completion
1. Launch ONE detached job:
   `hf jobs run -d --name lpi328c-hermitian-weft-s1 --flavor l40sx1 --timeout 40m -v hf://buckets/ahrazzle/jobs-artifacts:/mnt pytorch/pytorch:2.6.0-cuda12.4-cudnn9-runtime bash -lc 'bash /mnt/lpi328c_s1/in/cloud_run_c.sh'`
   (adjust flags strictly per verified `hf jobs run --dry-run` output!).
2. Poll `hf jobs inspect <job_id>` every `30s` until terminal state (`COMPLETED` / `ERROR` / `TIMEOUT`). Save `hf jobs logs <job_id>` to `hermitian_weft_s1/cloud_out/hf_job.log`.

## Step 5: Pull Artifacts, Run 3-Mode Offline R4 Verifier, Write Receipt
1. Pull `/mnt/lpi328c_s1/out/*` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/hermitian_weft_s1/cloud_out/`.
2. Run `verify_hermitian_weft_s1.py` across 3 identical CPU R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `Assert = 0`, `>= 14` faults caught!) on `cloud_out/replay_hermitian_weft_s1.json`.
3. Write a concise `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_LPI328C_CLOUD_S1.md` containing:
   - Exact HF Job ID, flavor (`l40sx1`), elapsed duration, estimated USD cost (`hours * 1.80`)
   - Verdict (`STAGE1_PASS` / `STAGE1_FAIL` / `ERROR`)
   - All 4 arms' C4 BPB, length-2048 binding accuracy, exact wins/losses/ties + raw `p` + Holm-6 `p`, pre/post causality max diff, FLOP ratio, peak VRAM, NVML faults/Xids, R4 verifier status (`3/3` identical SHA-256 + fault count)
   - Paths & SHA-256s of `cloud_out/HERMITIAN_WEFT_STAGE1_REPORT.md` and `cloud_out/replay_hermitian_weft_s1.json`.
