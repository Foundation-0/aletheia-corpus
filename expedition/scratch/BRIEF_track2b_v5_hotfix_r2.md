# Assignment: Track 2B v5 R2 Hotfix — Close ALL 5 P0s + 8 P1s + 7 P2s (`$0.00`)

## Inputs (Read in <=120L slices)
- Full R1 Audit Report: `$HOME/Projects/expedition/verification/reports/AUDIT_TRACK2B_V5_R1_DEC05.md` (`sha256: 9cef3f52...`)
- Raw R1 Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_TRACK2B_V5_R1_CRITIQUES.md` (`sha256: a4df3f4a...`)
- **Proven `$0.61` Live HF Jobs Reference Pattern:** `$HOME/Projects/expedition/scratch/SILIGOEDEL_HF_RELEASE_RECEIPT.md` (look at how `siligoedel-hf-ship` successfully packed a real 7.92 GiB `.slqw` + LoRA on `rtx-pro-6000` in `11m46s` for `~$0.61` with zero timeouts and clean Hub staging/teardown!)
- **Git Repo & Branch:** `$HOME/Projects/expedition/repos/sili-vertical` branch `feat/track2b-v5-adapters @ a1b6bcbc...` — **MUST use isolated git worktree** `$HOME/.cache/aletheia-wt/sili-v5-r2` (DO NOT switch `repos/sili-vertical` off `main`!).
- **Packer Suite:** `$HOME/Projects/expedition/scratch/track2b_v2/`

## Mandatory Closures (`5/5 P0 + 8/8 P1 + 7/7 P2` — ZERO live spend!)
1. **Close ALL 5 P0s in HF Jobs Runner & Packer:**
   - **P0-1:** Self-contained job payload (embed/upload/pull the exact verified packer script + pinned deps into the HF Job container cleanly) AND fix `hf jobs run ... -- <cmd>` separator so `--namespace` / script flags are NEVER swallowed!
   - **P0-2:** Real Hub staging/output upload (Stage 1 uploads verified `.slqw` + receipts to a private staging/target HF repo using HF token secret; Stage 2 pulls from that exact revision; clean up temp staging repo on completion/abort!).
   - **P0-3:** Replace broken `512/64 MiB` per-file cap with streaming shard-by-shard reader supporting real `3.6–46.5 GiB` safetensors shards & `.slqw` archives while bounding RAM strictly (`< 32 GiB` peak RSS via shard streaming + `del`/`gc.collect()`!).
   - **P0-4:** Replace slow `20.7k w/s` Pure-Python quant loop with **vectorized PyTorch/CUDA GPU quantization** inside the HF Job (streaming shard-by-shard on RTX Pro 6000 / H200 — benchmark/verify parity on synthetic tensor in local CPU/venv so wall time is `<15 min/model` instead of `401.7h`!).
   - **P0-5:** Fix `hf jobs run --detach` submission, parse actual `hf jobs` job ID format (verify exact output format from `hf jobs --help` / `siligoedel-hf-ship` pattern!), remove `60s` blocking subprocess timeout, poll job status cleanly, and verify real `hf jobs cancel <job_id>` on timeout/budget breach in mocked tests!
2. **Close ALL 8 P1s:**
   - Handle ALL real HF safetensors dtypes (`I64`, `U8`, `F8_E4M3`, `BF16`, `F16`, `F32`), handle 3-D MoE expert tensors cleanly (quantize per-expert 2-D slices instead of `FP32_RAW` 15x blowup!), skip duplicate `consolidated*.safetensors` when `model.safetensors.index.json` exists, handle `list[int]` `eos_token_id`, and pin exact upstream HF commit SHAs (not floating `main`)!
   - Price FULL job timeout (including overhead/padding) strictly inside hard caps (`Core-8F <= $36`, `Full-10 <= $46`), wire real Stage-2 LoRA eval (not 0-eval stub!), add clean live batch CLI (`--live-pack --family <name>` & `--live-batch core8`), fix `A2` partial state mutation on error, fix `A3` ctypes bounds checks, close `v5` runtime loader gap, and fix linear vs `uE5M3` oracle parity!
3. **Close ALL 7 P2s** from `BLIND_AUDIT_TRACK2B_V5_R1_CRITIQUES.md` cleanly!

## Full Verification (`$0.00` Host Verification Only!)
- `ASan+UBSan` (`stderr == ""`), `make sass-audit` (`26/26 <= 48` regs, `0` spill, `LDL/STL = 0`), guarded short CUDA parity (`host_resource_guard.py --min-mem-gib 4 --require-gpu-idle --timeout-seconds 60`, `nvidia-smi < 50 MiB` post-exit).
- `3x -I` bit-exact determinism on bare Python + venv, explicit R5 tests proving EVERY ONE of `P0-1..5` and `P1-1..8` fails before / passes after (including `--detach` + job-ID regex + cancel mock, `F8_E4M3` + 3-D MoE + `eos_token_id=[1,2]` + `consolidated` dedup, A2 atomic rollback on error, A3 bounds check, vectorized packer parity vs scalar oracle!).
- `audit-check --strict-ancestors --safety-scan` PASS (`WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `0` leaks, `apros` model-card template verified).
- Push updated `feat/track2b-v5-adapters` to `origin`, remove temp worktree cleanly (`repos/sili-vertical` `main` untouched!).
- Write receipt to `$HOME/Projects/expedition/scratch/TRACK2B_V5_HOTFIX_R2_RECEIPT.md` (`sha256sum`).
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, new commit SHA, `5/5 P0 + 8/8 P1 + 7/7 P2` closure summary, `26/26` SASS + `3x -I` + `R5` verdicts, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
