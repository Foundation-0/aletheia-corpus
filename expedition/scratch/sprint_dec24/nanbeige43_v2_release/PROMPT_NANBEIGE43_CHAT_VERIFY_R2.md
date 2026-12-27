# Nanbeige4.3-3B Tier 2 IH-4 — Complete-Answer Chat Evaluation (R2) on RTX 3080

## Context
In R1 (`FINDINGS_CHAT_EVAL.md`), `Nanbeige/Nanbeige4.3-3B` Tier 2 IH-4 achieved:
- Chat PPL `119.68` vs BF16 `136.84` (`-12.54%` lower), Top-1 `79.24%`, KL `0.2777`, `NaN=0, Inf=0`, zero triple repeats, `13.16 J/tok` vs `17.81 J/tok` BF16 (`-26.1%`), `3,291 MiB` peak VRAM vs `7,233 MiB`.
- However, the 5-prompt check used `max_new_tokens=96` with default reasoning/thinking ON, so BOTH BF16 and Tier 2 IH-4 were truncated inside `<think>...</think>` on P2–P5 (only P1 finished within 96 tokens, where BOTH returned `42`). R1 therefore issued a conservative `HOLD` solely because 96 tokens was too short for a thinking model to reach its final answer.

## Goal
Resolve that truncation definitively on the local RTX 3080 Laptop GPU (8 GiB VRAM) without modifying any staged checkpoint weights in `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/`, and produce an honest, reproducible `READY_FOR_AUDIT` or `HOLD` verdict in `FINDINGS_CHAT_EVAL_R2.md`.

## Mandatory Constraints
1. **Strict Host Guard & GPU Hygiene:**
   - Wrap ALL GPU execution with `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- ...`
   - Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
   - Zero weight files added/changed inside `$HOME/Projects/expedition/`.
   - Confirm `POST_EXIT_VRAM_MIB < 50` after exit.
   - Verify the staged Tier 2 IH-4 checkpoint SHA-256 is unchanged.
2. **Exact Evaluation Design (Inspect `chat_eval.py` & `tokenizer_config.json` first!):**
   - Check whether `Nanbeige/Nanbeige4.3-3B`'s official Jinja `chat_template` supports `enable_thinking=False` (or non-thinking mode), OR whether it always emits `<think>...</think>`.
   - Run the EXACT same 5 prompts (`P1` arithmetic, `P2` algebra, `P3` Python, `P4` logic, `P5` prose) on BOTH **BF16 streaming** and **Tier 2 IH-4** with greedy decoding:
     - **If `enable_thinking=False` is supported by the official chat template:** run with `enable_thinking=False` and `max_new_tokens=192` (fast, direct answers!) AND ALSO run at least P1–P3 with default thinking ON and `max_new_tokens=768` (or all 5 with `max_new_tokens=768` if wall time fits comfortably under 300s).
     - **If `enable_thinking=False` is NOT supported:** run all 5 prompts (`P1`–`P5`) with official default template and `max_new_tokens=1024` (or `768` if `1024` would exceed timeout — check tok/s: Tier 2 runs ~6 tok/s so 5×768 worst-case is ~640s, but simple prompts finish well before 768 tokens with EOS! Set `max_new_tokens=768` and verify EOS stops early!). Actually, check BF16 streaming tok/s first (~2.4 tok/s -> 5×512 could take ~4-6 min if all hit max!). Therefore:
       - If `enable_thinking=False` works: run ALL 5 prompts (`P1`–`P5`) with `enable_thinking=False`, `max_new_tokens=192` on BOTH BF16 and Tier 2 IH-4, PLUS run `P1` and `P2` with thinking ON (`max_new_tokens=512`) so both modes are verified cleanly in <3 minutes total!
       - If `enable_thinking=False` is NOT supported: add concise-reasoning instruction OR check how many tokens BF16 took on P1–P5 in R1 (`metrics/nanbeige43_v2_chat_eval_receipt.json`) and set `max_new_tokens=512` (or `640`) with `stop_on_eos=True` so total runtime stays well under 360s, recording exact generated token counts, EOS hit flags, raw + stripped final answers, and NVML board energy (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`)!
3. **Zero Fabrication / Honest Gate:**
   - Record full verbatim outputs (in `metrics/nanbeige43_v2_chat_eval_r2_receipt.json`) for both BF16 and Tier 2 IH-4 on every prompt.
   - Compare final-answer parity (PASS/FAIL for each prompt on BF16 vs IH-4), zero repetition loops, zero NaN/Inf.
   - Issue `READY_FOR_AUDIT` ONLY if Tier 2 IH-4 matches BF16 on final answers (or passes >=4/5 with zero quantization-induced failures relative to BF16 and zero repetition collapse); otherwise issue `HOLD` with exact root cause!
4. **Update `FINDINGS_CHAT_EVAL_R2.md` (`<=35` lines)** with exact metrics table, per-prompt PASS/FAIL, EOS status, NVML telemetry, `POST_EXIT_VRAM_MIB`, and final `READY_FOR_AUDIT` or `HOLD` verdict.
