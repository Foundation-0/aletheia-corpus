# Worker Brief: `s194-r2-fix-gpu` — Close ALL R1 Audit Findings (`4H / 6M / 6L`) in Track S194 (`SiliQwen 2.0`)

## Mission & Strict Resource Constraints (`K-06` + Kaizen #39–#41!)
- **SOLE GPU WORKER ON RTX 3080 (`8 GiB` VRAM, `31 GiB` RAM).** Launch ONLY when GPU is idle (`nvidia-smi < 300 MiB`).
- **HARD `NO-CLAUDE-ON-RL-OR-INFERENCE` RULE:** NEVER invoke Claude anywhere!
- **Wrap ALL GPU/multi-GB runs with `host_resource_guard.py`:**
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script> <args>`
- **1-Pass Live-GPU Discipline (`profiles/probe.md`):** Pass ALL CPU/AST/SASS/`--torch-selftest`/mock-verdict preflights BEFORE running ONE clean live GPU pass; flush `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` BEFORE isolated helper-frame teardown (`memory_allocated() == 0`, post-exit `nvidia-smi < 50 MiB`).
- **Zero `unix_home_path` leaks & `WEIGHTS=0` in `expedition/`** (keep `.slqw` strictly in `$HOME/hf-releases/siliqwen-2.0-stage1/`).

## Mandatory Source to Read First
- Read `$HOME/Projects/expedition/verification/reports/AUDIT-S194-SILIQWEN-V2-R1.md` (`sha256: f0b735ec...`) in bounded slices (`<= 120L`) and close **ALL `16/16` findings (`4H / 6M / 6L`)**!

## Exact 16-Item Closure Checklist (`$HOME/Projects/expedition/track-s194-siliqwen-v2/`)
1. **4 HIGH Blockers (`H1`–`H4`):**
   - **`H1` (`s194_qwen2_bench_sm86.cu` overflow/pre-CRC alloc/quant_fmt):** Enforce checked overflow-safe `uint64_t` arithmetic (`__builtin_add_overflow` / explicit bounds vs `st_size`) for `128 + total_payload_bytes`, `group_offset + n_grp`, and all `off_*` offsets; stream-verify the FULL payload IEEE CRC-32 BEFORE allocating/trusting `h_u1_u4`/`h_mx_e4m3`; strictly validate every linear's `quant_fmt` and dimensions against `is_mxfp8`!
   - **`H2` (`run_siliqwen2_inference.py`):** Use strict `is True` (never truthy `bool`) on `KG-SQ2-1`/`KG-SQ2-2` verdict checks AND validate `.slqw` dims/groups/rot/all linear descriptors inside `--verify`!
   - **`H3` (Truthful Full-Coverage Device IRIS):** Compute full-payload device `Murmur3-fmix32` IRIS across ALL shipped weight/scale/ECC payloads (zero `0.145%` sampling shortcut!), distinguish `iris_full_device_fmix32` vs `iris_step_device_fmix32` honestly, verify `expected_base_iris_fmix32 == hdr.iris_step_device_fmix32` strictly against the `.slqw` header (never deriving `exp_iris` from mutable post-step `d_hid`!), and prove live trap injection catches tampering!
   - **`H4` (`s194_qwen2_arena.hpp` `batch_cap` KV Accounting):** Properly multiply `sz_p5_kv_cache` by `batch_cap` (`B=1 @ 128K` = `4,988 MiB` vs `B=16 @ 8K` = `4,988 MiB` — NEVER conflate `B=1 128K` with `B=16 128K`!), fail-closed if requested `batch_cap * kv_seq_cap` exceeds arena budget, and align all JSON/prose labels honestly!
2. **6 MED Findings (`M1`–`M6`):**
   - **`M1`:** Generalize pre-commit DED rollback across arbitrary `B` and `t` (plus explicitly distinguish live decode DED vs selftest injection count).
   - **`M2`:** Explicitly document Stage-A dequantized-weight PyTorch eval scope AND extend CUDA-vs-PyTorch parity verification beyond 21 tokens cleanly.
   - **`M3`:** Fix MXFP8 `u_sc` syndrome tracking and honestly document SECDED weight-word protection scope vs fp16 scales/norms/KV (zero over-claiming DRAM scrubbing).
   - **`M4`:** Eliminate hardcoded fault-counter literals (`secded_sec_cnt=0`) in bench JSON — read live device counters!
   - **`M5`:** Add explicit `pos < T_cap` bounds check inside `validate_tokens_bos_sm86` (never silently wrap `pos % T_cap`!).
   - **`M6`:** Close `--check` / `PREREG` / `nv16` / `--verify` gaps (full `rederived == verdict` and full rendered `STAGE1_REPORT.md` diff!).
3. **6 LOW Findings (`L1`–`L6`):** Close all 6 hygiene, BPW accounting, NVML alignment, and hardening items cleanly.
4. **Full Re-Verification & Hygiene:**
   - Rebuild & verify `nvcc sm_86` SASS (`<= 48` reg, `0 B` spill, `0 LDL/STL` across ALL `.o`/`.so`/bench targets!) + `compute-sanitizer --tool memcheck` clean (`0` errors).
   - Run 1-pass live RTX 3080 verification (`STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `verification_receipt.json`, `nvidia-smi < 50 MiB`).
   - Pass `3x -I` `test_s194_cpu.py`, `3x -I` `--check STAGE1_VERDICT.json`, `3x -I` `run_siliqwen2_inference.py --verify`, and `aletheia audit-check --scripts --safety-scan --include-host-hygiene --strict-ancestors PASS (0 leaks, WEIGHTS=0, ELF=0, PYCACHE=0)`.
   - Append R2 remediation receipt to `verification/AUDIT_LOG.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 350K` tokens.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (confirming `16/16` R1 findings closed, updated metrics & `B=1 128K` / `B=16 8K` arena, full IRIS + SASS `<=48/0`-spill, `nvidia-smi < 50 MiB`, new `STAGE1_VERDICT.json` SHA-256) AND call `swarm_wait` in the **same final turn**!
