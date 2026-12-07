# Worker Brief: `flagship-1-silqing-r2gpu` — 1-Pass Solo Live GPU Rerun & HF Dry-Run Re-Sync for Flagship `#1: Silqing-2.0` (`Track S232`)

## 0. Mandatory Profile, `K-06` Solo GPU0 & Scope Boundaries
- First read `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (`L1..120`).
- **STRICTLY NO CLAUDE, NO UPLOAD/PUSH YET** (dry-run staging only; publication happens ONLY after R2 external council clears `0H/0M`).
- **You own solo GPU0 (`K-06`).** Wrap EVERY GPU/bench/PyTorch execution inside:
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1200 -- ...`
- Keep context minimal (`rg -n`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO `.pyc`, ZERO host-path leaks).

## 1. Context (R1 CPU Fixes ALREADY Complete!)
- `Track S232` (`$HOME/Projects/expedition/track-s232-silqing-v2/`) ALREADY had ALL `0H / 4M / 8L` findings from `verification/reports/AUDIT-S232-SILQING-V2-R1.md` closed on CPU (`M1` matched NVML `t_max_per_b=64`, `M2` split-KV `dist>=1024` 0-mask + `pos=1030` parity, `M3` `--check` omissions, `M4` AST allowlist gaps, `L1..L8`, `40/141/141` zero-spill `sm_86` SASS, `98` R5 blocked, `audit-check PASS`, `make clean`).
- Your mission is strictly the **clean 1-pass solo live RTX 3080 GPU rerun** and **re-sync of `$HOME/hf-releases/staging-silqing-2.0/`** so `council-s232-r2` can verify R2 `0H/0M` and unblock Flagship `#1` publication!

## 2. Exact Execution Checklist
1. Inspect `$HOME/Projects/expedition/track-s232-silqing-v2/` (`Makefile`, `verify_s232_silqing_v2.py` CLI flags) in bounded slices (`<=120L`). Confirm `nvidia-smi < 300 MiB` and `MemAvailable >= 12 GiB`.
2. Build CUDA targets (`make clean && make all`) and confirm `sm_86` SASS register/spill budget (`<=48` regs, `0 B` spill/stack).
3. Run the 1-pass solo live RTX 3080 GPU verification via `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1200 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B verify_s232_silqing_v2.py --run-live-gpu` (verify exact flag name first!).
   - Confirm matched NVML `t_max_per_b=64` across arms (`100 Hz` NVML, `unk=0`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`), `pos=1030` split-KV parity, Passkey `40/40`, `T=32K` VRAM, SECDED + IRIS + DED rollback, and clean teardown (`memory_allocated()==0`, `nvidia-smi < 50 MiB`).
4. Run `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_s232_silqing_v2.py --check` AND unit tests (`test_*.py` if present).
5. Run `make clean` (zero compiled binaries / ELF / `.pyc` left in `track-s232-silqing-v2/`!) and verify `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s232-silqing-v2" --safety-scan --include-host-hygiene --strict-ancestors` `PASS` (`0` weights, `0` `.pyc`, `0` ELF, `0` leaks).
6. Re-sync `$HOME/hf-releases/staging-silqing-2.0/` with the fresh R1-closed metrics, receipts, `README.md` (ZERO internal IDs: no `Track S*`/`S232`/`KG-*`/`SOP-*`/`AUDIT-*`/`#5xxx`; include `silqing#4` root `config.json`, inherited Apache-2.0 `LICENSE` + `NOTICE_UPSTREAM_LICENSE.txt`, real NVML + uncontrolled-laptop disclaimer, synced metrics matching `STAGE1_VERDICT.json` bit-for-bit!), regenerate `SHA256SUMS` (`sha256sum -c SHA256SUMS` `100%` OK), and run:
   `bash "$HOME/.gemini/config/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" --repo-id ahrazzle/Silqing-2.0 --staging-dir "$HOME/hf-releases/staging-silqing-2.0" --repo-type model --dry-run` (`PASS`! Check exact script flags via `--help` first; NEVER pass `--upload`/`--push`!).
7. Confirm `nvidia-smi` shows `< 50 MiB` (GPU0 FREE!).

## 3. Handoff
Close with `post_message` (`<=8L / <=1,500 B` `[done]` with live GPU metrics, matched NVML `t_max_per_b=64` + `pos=1030` parity, `3x -I --check`, `audit-check PASS`, `publish_hf_artifact.sh --dry-run PASS`, GPU0 MiB, and SHA-256s of `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `staging-silqing-2.0/SHA256SUMS`, `README.md`, `config.json`) + `swarm_wait` in the same final turn.
