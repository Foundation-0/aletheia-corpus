# Mission: Track B (`LPI-328b`, `ahrazzle/Crystalline-Context-1.5B`) Stage-1 on HF Jobs `l40sx1`

## Strict Budget & Safety Constraints (PI Approved — `$7.50` Total HF Account Balance)
- **ONE single paid job launch max (`--flavor l40sx1 --timeout 30m` -> hard worst-case cap `$0.90`, expected `~$0.30-$0.50`).**
- **ZERO retries on paid GPU if the job errors** — pull logs, diagnose root cause, and stop so coordinator reviews first.
- **ZERO Claude usage (`H4` permanent).**
- **NO secrets printed/logged.** If `--secrets HF_TOKEN` is needed, load quietly from `~/.cache/huggingface/token` without echoing; note `Qwen/Qwen2.5-1.5B` is public and `-v hf://buckets/ahrazzle/jobs-artifacts:/mnt` authenticates via your `hf` CLI OAuth session.
- **DO NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` or `cartography/`** (0-LLM corpus compile is running concurrently).

## Step 1: Read Required Specs & Existing Code
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md` (`hf jobs run`, `hf buckets`).
2. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/HF_HALO_TAKEDOWN_AND_IMAGE_RECEIPT.md`.
3. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalline_context_s1/` (`PROTOCOL.md`, `worker.py`, `decode.py`, `packed.py`, `gates.py`, `monitor.py`, `sensors.py`, `verify_crystalline_s1.py`, `manifest_b.sha256`).

## Step 2: Prepare Cloud-Ready Package (Preserve 100% of Preregistered Math & Kill Gates)
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalline_context_s1/`:
1. Keep ALL preregistered gates from `PROTOCOL.md` & `LPI328_MASTER_SYNTHESIS_ASTRA.md` strictly intact:
   - Seed `328`, `manifest_b.json` verified via `sha256sum -c manifest_b.sha256` at container startup.
   - `25/35` fixed FFN block footprint outside protected `{L0, L26, L27}`; teacher and Full-W4 share protected precision; `256` shuffled windows (`seed=328`), AdamW `lr=0.003`.
   - `600` C4 + `4` WT2 mean NLLs, exact `Binomial(n, 1/2)` Holm-6 (`m=6`, combining A's 2 primary `p=1` slots + B's 2 + C's 2 placeholder `p=1` slots; also log exact raw `p` and wins/losses/ties for both B controls!).
   - All 6 mandatory quality/fidelity/timing checks (`KL <= 0.001`, `>= 1.10x` full decode over Full W4 at BOTH `B=8` and `B=32`, regime-straddler discard, continuous NVML sampling).
   - **V5 SOP-27 diagnostic addition (non-replacing):** also record `frozen`-mask KL alongside free KL in `replay_crystalline_s1.json` and the report (primary `KL <= 0.001` gate stays unchanged!).
   - **Per-layer checkpointing:** flush per-layer fit checkpoints to `/mnt/lpi328b_s1/out/ckpt/` so zero fitting work is lost if interrupted.
2. Cloud container adaptations (in a clean `cloud_worker.py` / `cloud_run_b.sh` so local files remain auditable):
   - Image: `pytorch/pytorch:2.6.0-cuda12.4-cudnn9-devel` (already proven on HF Jobs with CUDA 12.4 + Triton + PyTorch 2.6!).
   - Install ONLY missing lightweight runtime packages (`transformers`, `accelerate`, `safetensors`, `nvidia-ml-py`, `scipy`; check before reinstalling `torch`/`triton`!).
   - Download `Qwen/Qwen2.5-1.5B` cleanly into `/tmp/hf_cache` (`HF_HOME=/tmp/hf_cache`, NO `HF_HUB_OFFLINE=1`, NO hardcoded `[REDACTED_SECRET:unix_home_path]/...` paths!).
   - Keep strict `0xc8` NVML thermal/Xid interlock, peak VRAM logging, `torch.cuda.memory_allocated() == 0` exit verification, and flush `CRYSTALLINE_STAGE1_REPORT.md`, `replay_crystalline_s1.json`, `replay_crystalline_s1.sha256`, `results.json`, and `run.log` directly into `/mnt/lpi328b_s1/out/` BEFORE exit!
   - Print a compact final JSON/markdown verdict banner to stdout at the end.

## Step 3: Zero-Cost Local Preflight (MANDATORY Before Launching Paid Job)
1. Run syntax + import + R4 checks (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) on all modified/new Python files using `$HOME/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES=""`).
2. Run `verify_crystalline_cpu_prep.py` offline to confirm zero regressions.
3. Upload ONLY clean input files (`cloud_run_b.sh`, Python scripts, `manifest_b.json`, `manifest_b.sha256`, `PROTOCOL.md` — NO `__pycache__`, NO old abort logs!) to `hf://buckets/ahrazzle/jobs-artifacts/lpi328b_s1/in/` using `hf buckets cp` / `hf buckets sync`.
4. Run `hf jobs run --dry-run ...` with the exact command and verify exit `0`.

## Step 4: Launch Single L40S Job & Wait for Completion
1. Launch ONE detached job:
   `hf jobs run -d --name lpi328b-crystalline-s1 --flavor l40sx1 --timeout 30m -v hf://buckets/ahrazzle/jobs-artifacts:/mnt pytorch/pytorch:2.6.0-cuda12.4-cudnn9-devel bash -lc 'bash /mnt/lpi328b_s1/in/cloud_run_b.sh'`
   (adjust flags strictly per verified `hf jobs run --dry-run` output!).
2. Poll `hf jobs inspect <job_id>` every `30s` (never busy-loop!) until terminal state (`COMPLETED` / `ERROR` / `TIMEOUT`). Capture final `hf jobs logs <job_id>` to `crystalline_context_s1/cloud_out/hf_job.log`.

## Step 5: Pull Artifacts, Run 3-Mode Offline R4 Verifier, Write Receipt
1. Pull `/mnt/lpi328b_s1/out/*` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalline_context_s1/cloud_out/`.
2. Run `verify_crystalline_s1.py` (update only if needed to accept the cloud replay path/metadata cleanly while keeping `0` bare `assert`s and all `>= 34` planted faults intact!) across 3 identical CPU R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) on `cloud_out/replay_crystalline_s1.json`.
3. Write a concise `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_LPI328B_CLOUD_S1.md` containing:
   - Exact HF Job ID, flavor (`l40sx1`), elapsed duration, estimated USD cost (`hours * 1.80`)
   - Verdict (`STAGE1_PASS` / `STAGE1_FAIL` / `ERROR`)
   - All primary metrics: C4/WT2 NLLs, exact wins/losses/ties + raw `p` + Holm-6 `p` vs both controls, free KL & frozen-mask KL, full decode speedup vs Full W4 at `B=8` and `B=32`, peak VRAM, NVML faults/Xids, R4 verifier status (`3/3` identical SHA-256 + fault count)
   - Paths & SHA-256s of `cloud_out/CRYSTALLINE_STAGE1_REPORT.md` and `cloud_out/replay_crystalline_s1.json`.
