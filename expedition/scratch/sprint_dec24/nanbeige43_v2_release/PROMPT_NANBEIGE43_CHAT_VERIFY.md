# Targeted Live RTX 3080 Verification: `Nanbeige/Nanbeige4.3-3B` Tier 2 `IH-4` vs BF16 Under Official Chat Template

In the initial run (`FINDINGS.md`), `Nanbeige/Nanbeige4.3-3B` Tier 2 `IH-4` (`2.539 GiB`, `22.64 dB` mean SQNR, min `22.34 dB`, `PPL 162.51` vs BF16 `176.45`, `2.56x` faster decode, `18.8%` lower J/tok) tripped `HOLD` ONLY because raw non-chat prompts caused three consecutive newline tokens `\n\n\n` (`13, 13, 13`) after `x * x` and chat-reflex commentary after `42.`.

Execute a fast, rigorous, **zero-retouch-of-weights** live RTX 3080 verification comparing **BF16 streaming reference** vs **existing `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/`** using the model's **official `tokenizer.apply_chat_template(...)`**!

## Protocol (`K-06`, `WEIGHTS=0` in `expedition/`, `POST_EXIT_VRAM_MIB < 50`)
1. Wrap the GPU run with `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420`.
2. Run **5 diverse chat-formatted prompts** (`add_generation_prompt=True`, greedy decoding, `max_new_tokens=96` so thinking/answer completes cleanly!) on BOTH **BF16 streaming** and **Tier 2 `IH-4`**:
   - **P1 (Arithmetic):** `"Compute 17 + 25 and state only the final integer."`
   - **P2 (Multi-step algebra):** `"Solve 3x + 7 = 28 for x. Give a brief derivation and the final value."`
   - **P3 (Python code):** `"Write a concise Python function `is_prime(n: int) -> bool` that handles n <= 1."`
   - **P4 (Logic):** `"If all blips are zogs and no zogs are trams, can any blip be a tram? Answer yes or no and explain in one sentence."`
   - **P5 (Concise technical prose):** `"In two sentences, explain why rotating a weight matrix with a Hadamard transform reduces 4-bit quantization error."`
3. Also measure **chat-formatted cross-entropy / PPL + Top-1% + KL + Logit RMSE** on a held-out 4-turn chat dialogue (`>=200` predicted tokens, chunked `<=8` tokens) comparing BF16 vs Tier 2 `IH-4` so we verify whether the raw-passage PPL (`176` / `162`) drops to natural instruct-model PPL under proper chat framing!
4. Record real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, peak VRAM MiB, `post_exit_vram_mib < 50`, `NaN = 0`, `Inf = 0`).
5. Do **NOT** modify `tier2_cuda_metal_ih4/model.safetensors` or upload to Hugging Face. Save the chat eval receipt to:
   - `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/chat_eval_receipt.json`
   - `$HOME/Projects/expedition/scratch/sprint_dec24/nanbeige43_v2_release/metrics/nanbeige43_v2_chat_eval_receipt.json`
   - `$HOME/Projects/expedition/scratch/sprint_dec24/nanbeige43_v2_release/FINDINGS_CHAT_EVAL.md` (`<=25` lines) with exact BF16 vs Tier 2 `IH-4` chat PPL, Top-1%, KL, Logit RMSE, verdict on all 5 chat prompts (`PASS`/`FAIL` for BF16 and Tier 2), NVML telemetry, `POST_EXIT_VRAM_MIB`, and an honest `READY_FOR_AUDIT` vs `HOLD` recommendation for Tier 2 `IH-4`.
