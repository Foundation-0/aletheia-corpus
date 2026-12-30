# Fast 2-Min Guarded GPU Diagnostic: `apply_chat_template` Coherence Curve (`28L` vs `25L` vs `24L` vs `22L` `model_rsi_det_22l`)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/why_peel_d_v1_0/why_peel_gpu.py` (which already implements the 6 diagnostic prompts and model loading cleanly).

## Strict Rules
1. **IMMUTABLE v1.0:** NEVER modify ANY file in `blueprint_d/` (except creating your tiny script under `blueprint_d/why_peel_d_v1_0/chat_diag.py` and report `blueprint_d/why_peel_d_v1_0/CHAT_COHERENCE_DIAG.md`) or `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/`.
2. **NO HELD-OUT TOUCHING:** Strictly diagnostic generation on the 6 non-benchmark prompts ONLY (plus `D_cal` ONLY for `25L` `[13,14,15]` if helpful). ZERO held-out partitions touched!
3. **WEIGHTS=0 in `expedition/`**, `HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, wrapped in:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 240 -- ...`
   Ensure `torch.cuda.memory_allocated() == 0` and GPU `< 50 MiB` on exit!

## Task
Evaluate the exact 6 clean prompts from `why_peel_gpu.py` using **`tokenizer.apply_chat_template([{"role": "user", "content": prompt}], tokenize=False, add_generation_prompt=True)`**, `do_sample=False`, `max_new_tokens=160`, BF16, `trust_remote_code=False` across these 6 arms:
1. `teacher_28l` (intact `Qwen2.5-1.5B-Instruct`, 28 layers)
2. `diag25_drop_13_14_15` (`25L`, -3 layers = -9.1% params, -10.7% KV)
3. `diag24_drop_12_13_14_15` (`24L`, -4 layers = -12.1% params, -14.3% KV)
4. `model_rsi_det_22l` (freshly loaded from `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/model_rsi_det_22l`, `22L`, -6 layers = -18.2% params, -21.4% KV)
5. `l2_norm_22l` (`22L`, drop `[12,13,14,15,16,17]`)
6. `shortgpt_22l` (`22L`, drop `[12,14,15,16,17,26]`)

Also check whether `model_rsi_det_22l` vs `diag24` vs `diag25` passes executable Python check on `count_vowels`, gets `$4` on arithmetic, Rayleigh scattering on factual, "Sam is not a librarian" on logic, non-hallucinated summary, and exact 3-item numbered list on formatting!

Write a crisp, brutally honest report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/why_peel_d_v1_0/CHAT_COHERENCE_DIAG.md` with:
- Score table (`0-2` per prompt, `0-12` total per arm)
- Short verbatim excerpts of each arm's key outputs
- Exact recommendation: **`TARGET_22L`** vs **`TARGET_24L`** vs **`TARGET_25L`** for **Blueprint D v2** (weighing BOTH chat usability for real Hugging Face users AND parameter/speedup reduction!).
