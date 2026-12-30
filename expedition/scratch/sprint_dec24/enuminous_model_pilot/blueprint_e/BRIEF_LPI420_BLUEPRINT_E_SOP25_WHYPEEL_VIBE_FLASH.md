# Mandatory SOP-25 / SOP-27 Why-Peel: LPI-420 Blueprint E Stage-2 (`DO_NOT_PROMOTE`, +35 GSM8K vs 116 ARC Format-Outside Responses)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e/ASTRA_LPI420_STAGE2_EVAL_REPORT.md` and inspect the saved outputs under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/` (read-only CPU only, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, zero GPU use, zero HF uploads!).

## Mandatory SOP-25 Expectation-Mismatch Questions to Resolve from Raw T0 Artifacts
1. **The `+35` GSM8K vs `-90` ARC Split (`116` format-outside ARC responses vs `9` for base):**
   - Inspect the actual saved ARC greedy responses (Blueprint E vs Base vs Uniform control) inside `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/`.
   - Classify the 116 format-outside responses: Are they *correct reasoning/answers wrapped in CoT / prose* (prototype format-parser friction / specialist-gain imbalance, because `Det. attention/MLP` had `0.5–0.75` math gain and `0` science gain on most layers!), or genuine semantic collapse? Give exact counts (out of 150) using a clean R4 3/3 Python diagnostic script (`peel_blueprint_e_arc_gsm8k.py`)!
   - Also inspect the `+35` GSM8K gain (`49/150 -> 84/150`): How much is genuine reasoning improvement vs answer-format alignment (`####` extraction)? Compare Blueprint E vs Uniform merge vs Uniform search vs Global control across ALL 5 controls!
2. **Decode Throughput Gate 5 (`95.77%` vs `98%` floor):**
   - Why was a merged vanilla LoRA model (`trust_remote_code=False`, identical parameter count & architecture!) `4.23%` slower than Base? Check response-length distribution / thermal throttling / measurement variance in `stage2_eval_run.log` & `ASTRA_LPI420_STAGE2_EVAL_REPORT.md`!
3. **SOP-27 Recursive "Why?" Peel (T1–T4 Bedrock):**
   - Peel why an NLL-calibrated search (`TURTLE` + teacher NLL on 24 examples/domain) selected near-zero science gains (`0` on 10/14 blocks!) and heavy math gains (`0.5–0.75` on every block), driving macro NLL down by `0.53 nats` while sabotaging greedy ARC formatting!
   - State the exact **Law-2b Transformational Steelman** (e.g., format-constrained calibration objective / per-domain greedy format preservation / science-gain floor vs honest `STOP` verdict) and what we should report transparently back to `github.com/enuminous` across the full `B/A1/C/A2/D/E` campaign!

## Output
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e/SOP25_27_WHYPEEL_BLUEPRINT_E_VIBE_FLASH.md` ending with `# VERDICT: BLUEPRINT_E_SOP25_PEELED`.
