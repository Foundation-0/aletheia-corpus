# Assignment: Track 2B v5 R3 Hotfix — Close Final 2 P0 + 5 P1 + 8 P2 (`$0.00`)

## Inputs (Read in <=120L slices)
- Full R2 Audit Report: `$HOME/Projects/expedition/verification/reports/AUDIT_TRACK2B_V5_R2_DEC05.md` (`sha256: aec1d3ae...`)
- Raw R2 Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_TRACK2B_V5_R2_CRITIQUES.md`
- Repo & Branch: `$HOME/Projects/expedition/repos/sili-vertical` branch `feat/track2b-v5-adapters @ 9772c2666c15...` — **MUST use isolated git worktree** `$HOME/.cache/aletheia-wt/sili-v5-r3` (DO NOT switch `repos/sili-vertical` off `main`!).
- Packer Suite: `$HOME/Projects/expedition/scratch/track2b_v2/`

## Mandatory Closures (`2/2 P0 + 5/5 P1 + 8/8 P2` — ZERO live spend!)
1. **`P0-1` (`hf_hub_download` Symlinks vs `O_NOFOLLOW`):**
   - `hf_hub_download` returns snapshot symlinks pointing into `$HF_HOME/hub/.../blobs/<sha>`! Fix shard opening so it resolves snapshot symlinks safely via `os.path.realpath` AND verifies the resolved target is a regular file strictly contained inside the expected HF cache root (`HF_HOME` / `HF_HUB_CACHE`) before opening with `O_RDONLY | O_NOFOLLOW | O_NONBLOCK` + `S_ISREG`! Keep strict symlink rejection for user-supplied local manifest/config/archive paths! Add explicit `R5` test with a real HF-style `snapshots/rev/shard.safetensors -> ../../blobs/<hash>` symlink asserting PASS AND an escaping symlink `-> /etc/passwd` asserting REJECT!
2. **`P0-2` (Stage-2 `finally:` Deletes Paid Stage-1 Staging Repo on Abort):**
   - NEVER delete a completed Stage-1 staging repo inside Stage-2's `finally:` on Stage-2 failure/abort! Only clean up ephemeral staging repos explicitly AFTER final promotion/verification succeeds (or via an explicit `--cleanup-staging` flag), preserving paid Stage-1 outputs on S2 error so we never lose paid work! Add explicit `R5` test simulating S2 failure and asserting S1 staging repo is NOT deleted!
3. **`P1-1` (UNANIMOUS — Stage-2 Real Held-Out Text NLL/PPL, ZERO Synthetic Noise Proxy!):**
   - Completely replace the `256x256` synthetic noise proxy in Stage-2 H200 LoRA/eval with REAL held-out tokenized text evaluation (deterministic real calibration/eval tokens via Hugging Face tokenizer + real `lm_head` logits + cross-entropy NLL/PPL + KL vs BF16, failing closed if real model/tokenizer cannot load!). Never label synthetic noise as held-out NLL/PPL!
4. **`P1-2` (`Inkling-2-Mini` Pre-Quantized Scales):**
   - Preserve `Inkling-2-Mini` NVFP4 `w*_amax` (`L0-19`) and MXFP8 `U8` `*_scale` (`L20-23`) tensors faithfully (exact dtype/metadata handling, zero silent drops!). Add explicit `R5` unit test verifying `w*_amax` & `*_scale` survive packing/loading intact!
5. **`P1-3` (`_STRIP_PREFIXES` Vision/MM Towers Across ALL 10/10 Families):**
   - Audit actual tensor prefixes for ALL 10 families (`Gemma-4-31B`, `Gemma-4-26B-A4B`, `Muse-Glimmer-30B`, `Qwen4`, `SiliGoedel-V3`, etc.) and strip ALL vision/audio/multimodal projector prefixes cleanly so VRAM stays strictly within `<= 7.7 GiB` on 8 GB RTX 3080! Add explicit `R5` test covering all `5/10` missed vision/MM prefixes!
6. **`P1-4` (`Qwen4` PLE Routing & Disk Cache Bound):**
   - Route `Qwen4` PLE tables cleanly to `E8_PLE_OFFLINE` (NOT `E8_H64`, eliminating the `+4.73 GiB -> 19.38 GiB` blowup!) AND delete each HF shard from container disk immediately after streaming it so container cache stays bounded (`<< 106 GiB`)!
7. **`P1-5` (CUDA Guard & FP32 E8):**
   - Add explicit CUDA OOM/device guard and keep E8 quantization math in fast FP32 (not slow FP64) with verified bit-exact/tolerance parity!
8. **`P2-1..8`:** Close ALL 8 P2 items cleanly (`rel plan path`, `A3 atomicCAS`, `S2 list dequant`, `stage regex`, `A3/A4 partial out`, `-0.0`/`1e-12` tie, `moe_inter=0`, `solo stub`).

## Full Verification (`$0.00` Host Verification Only!)
- `ASan+UBSan` (`stderr == ""`), `make sass-audit` (`26/26 <= 48` regs, `0` spill, `LDL/STL = 0`), guarded short CUDA parity (`host_resource_guard.py --min-mem-gib 4 --require-gpu-idle --timeout-seconds 60`, `nvidia-smi < 50 MiB` post-exit).
- `3x -I` bit-exact determinism on bare Python + venv, explicit `R5` tests for ALL `2 P0 + 5 P1 + 8 P2` closures, `hf jobs uv run --dry-run RC=0`, `audit-check --strict-ancestors --safety-scan PASS` (`WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `0` leaks, `apros` cards verified).
- Push updated `feat/track2b-v5-adapters` to `origin`, remove temp worktree cleanly (`repos/sili-vertical main` untouched!).
- Write receipt to `$HOME/Projects/expedition/scratch/TRACK2B_V5_HOTFIX_R3_RECEIPT.md` (`sha256sum`).
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, new commit SHA, `2/2 P0 + 5/5 P1 + 8/8 P2` closure proof, `26/26` SASS + `3x -I` + `R5` verdicts, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
