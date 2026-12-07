# Worker Brief: `s194-siliqwen-v2-gpu` — Track S194 (`EXP-Q90b`: `SiliQwen 2.0` — `Qwen2.5-1.5B-Instruct` with `U-1` `Sloane Had.16.3 + Zero-Perm ActGram-EF` + `L0/L27 MXFP8` + `Hamming(72,64)` SECDED + `sm_86` CUDA Graph)

## Mission & Strict Resource Constraints (`K-06` + Kaizen #39–#40!)
- **SOLE GPU WORKER ON RTX 3080 (`8 GiB` VRAM, `31 GiB` RAM).**
- **HARD `NO-CLAUDE-ON-RL-OR-INFERENCE` RULE:** NEVER invoke Claude anywhere!
- **Reuse Certified Stack:** Inspect `$HOME/Projects/siliqwen` (or `$HOME/Projects/expedition/publish/siliqwen*`) and `$HOME/Projects/expedition/track-s193-gemma4-e4b/` (`rg -n`, `<= 120L` slices) to upgrade our `pos 0` flagship `SiliQwen-1.0` (`79.84 tok/s`, `0.978 J/tok`, `4.5 bpw`) to **`SiliQwen 2.0`** incorporating ALL verified breakthroughs:
  1. **`SOP-22` `U-1` Breakthrough (`Sloane Had.16.3 + Zero-Perm ActGram-EF`):** Just delivered `+5.867 dB` over `Had.16.3` / `+6.039 dB` over `Block-H4` (`42/42` layers, near-BF16 lossless `4.5 bpw`) on `Gemma-4-E4B-it`! Test `Arm A` (`SiliQwen-1.0 Block-H4`), `Arm B` (`Had.16.3` only), and `Arm C` (`U-1`: `Had.16.3 + Zero-Perm ActGram-EF`) + `L0/L27` MXFP8 outlier protection on `Qwen/Qwen2.5-1.5B-Instruct` at matched `4.500 bpw`!
  2. **Bare-Metal `sm_86` Engine + Fault Tolerance:** `<=48`-reg / `0 B`-spill / `0 LDL/STL` across ALL `.o`/`.so`/bench targets, CUDA Graph `B=1` & `B=16`, full 64-bit `Hamming(72,64)` SECDED across all tiles, truthful on-device `Murmur3-fmix32` IRIS + pre-commit DED rollback, and fail-closed pre-load `--verify` (`O_RDONLY|O_NOFOLLOW|O_NONBLOCK` + `fstat` + CRC-32)!
  3. **Live `100 Hz` NVML Energy & Thermal Profile:** Call `nvml.summary()` strictly AFTER exiting the context manager; record `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `peak_temp_c` + exact uncontrollable-variables disclaimer!
- **Host Single-Loader Serialization & 1-Pass Live-GPU Discipline (`profiles/probe.md` + Kaizen #39–#40):**
  - Wrap ALL GPU/model commands with:
    `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script> <args>`
  - Pass ALL preflights BEFORE running `--run-live-gpu` ONCE: tokenizer check, full-scope AST (`0` bare asserts, `0` `AST_DUP_DEF`), mock verdict/report dry-run, `--torch-selftest` (real `Qwen2DecoderLayer` parity + isolated helper-frame teardown `memory_allocated() == 0`!), and `< 30s` `*_bench` clearing (`--timeout-seconds 60`).
  - Flush `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` BEFORE teardown; confirm post-exit `nvidia-smi < 50 MiB`.
  - **ZERO weights inside `expedition/` (`WEIGHTS=0`)!** Stage packed `.slqw` weights strictly in `$HOME/hf-releases/siliqwen-2.0-stage1/`.

## Preregistered Kill Gates (`$HOME/Projects/expedition/track-s194-siliqwen-v2/`)
Lock `PREREG_W22_S194_SILIQWEN_V2.json` BEFORE live GPU execution (strictly disjoint equal-length `cal` vs `held_out_eval` splits for `WT2`, `GSM8K`, and `Countdown`, uniform token-weighted NLL):
1. **`KG-SQ2-1` (Quality Dominance via `U-1` `Had.16.3 + Zero-Perm ActGram-EF`):**
   - `Arm C` (`U-1`) beats BOTH `Arm A` (`Block-H4` / `SiliQwen-1.0`) and `Arm B` (`Had.16.3`) by **`>= +2.0 dB` mean Output SQNR** across `28/28` layers AND strictly slashes held-out `WT2`, `GSM8K`, and `Countdown` NLL toward Dense BF16!
2. **`KG-SQ2-2` (Bare-Metal `sm_86` Throughput & Energy Dominance over `SiliQwen-1.0`):**
   - Beat `SiliQwen-1.0`'s verified baseline (`79.84 tok/s` `B=1`, `0.978 J/tok`) with CUDA Graph `B=1 >= 100 tok/s` and `B=16 >= 600 tok/s`, CUDA-vs-PyTorch logit `cos >= 0.999`, `0 B` dyn VRAM, `<= 48`-reg / `0 B`-spill SASS across ALL `.o`/`.so`/bench targets, and `SEC`/`DED`/`IRIS` all PASS!
3. **Verification & Hygiene (`3x -I` + `audit-check`):**
   - `test_s194_cpu.py` (`3x -I` PASS) + `--check STAGE1_VERDICT.json` (`3x -I` bit-identical PASS).
   - `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s194-siliqwen-v2" --scripts --safety-scan --include-host-hygiene --strict-ancestors` -> **`PASS (0 leaks, WEIGHTS=0, ELF=0, PYCACHE=0)`**.
   - Append verdict row to `verification/AUDIT_LOG.md` & update `EXP-Q90b` in `cartography/EXPERIMENTATION_QUEUE.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 350K` tokens.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (verdict path + SHA-256, `KG-SQ2-1/2` table vs `SiliQwen-1.0` & Dense BF16, NVML power/energy, SASS audit, `nvidia-smi < 50 MiB`, `3x -I` + `audit-check` PASS) AND call `swarm_wait` in the **same final turn**!
