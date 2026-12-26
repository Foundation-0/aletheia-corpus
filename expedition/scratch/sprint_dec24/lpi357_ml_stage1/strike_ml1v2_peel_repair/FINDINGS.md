# LPI-357 Strike ML-1v2 · SOP-25
CPU FP64, frozen 256×256 BF16 crops, synthetic states, seeds 101/202/303/404/505. All 12 overlapping crop hashes match ML-1 734000bb381b.
Dory2.0-4B uses model.layers.{14,15,19,20}.mixer.{out,down,o,down}_proj.weight respectively.
Gemma-4-E2B-it uses model.language_model.layers.{4..19}.mlp.down_proj.weight, with 4..7 for A.

## KG-ML1A-v2 · KILL both repairs
Both beat both controls by ≥15% in 5/5 seeds on each model. All clean relative L2 values were zero (0.000%). Unfused gauge round trip ≤3.873e−15.
Own-clean K8 mean cosine loss in combined / skew / gradient order. Raw W4 reproduced ML-1 at 0.010472432 Dory and 0.011499995 Gemma.
- Feedback Dory 0.000054926 / 0.000312467 / 0.000179653, Gemma 0.000059591 / 0.000345716 / 0.000195719.
- Gauge Dory 0.001583335 / 0.004209283 / 0.002267994, Gemma 0.001626354 / 0.004293055 / 0.002485678.
Whole-input sign wins (Dory/Gemma) were 3/5 and 4/5 for feedback (p=.5/.1875), 3/5 each for gauge (p=.5). Coordinate signs preserve the t4 input law.
Correction-only sign gave feedback 2/5 each (p=.8125), gauge 5/5 each (p=.03125). Conjugating Q and damping changes W4. Gauge cycle kick norms fell from .353/.371 to .243/.244.
Holding gauged W4 fixed, damping-only sign wins were 5/5 and 4/5 (p=.03125/.1875). Haar input and correction counts were 0/1 and 3/0 for feedback, 2/5 and 1/5 for gauge.
Four dense products per step across arms, excluding setup. Exact residuals require FP side information. Feedback x−e tracks the clean state. No deployment speed or storage claim.

## KG-ML1B-v2 · PASS in the additive fixture
15 cells (five seeds × 16/64/128 anchors), unit target, τ=.15 per layer. Recall is 1 − relative edit error.
Depths 1/4/8/12/14/16 reached 7.5/30/60/90/100/100% at sin θ=.5. Max discrepancy 2.45e−15 or less. L*=14, worst error 4.27e−16, anchor drift 2.39e−16.
L14 mean recall was 99.891% for rank-16 LoRA, 30.693% for random16 and 3.361% for naive LoRA with 1% anchor drift.
For P=I−XXᵀ and AX=0, ‖Ak‖≤‖A‖F‖Pk‖. Align each rank-one output with the target and scale down together to attain min(1,Στ sin θℓ).
Shared Q gives P′=QPQᵀ and P′Qk=QPk. All shared L8 braids stayed at 60% within 2.67e−15. Key Rk against QX gains iff ‖XᵀQᵀRk‖<‖Xᵀk‖.
Local 67° and golden steps reached 75.914% and 77.778%. Random O(5) WY blocks hit ≥90% in 14/15 cells and 100% in 12/15.
Constructed WY cycle rotates only the key through three extra anchor-null axes and the in-plane tangent. Sines 1,1,1,√3/2,.5,1,1,1 give capacity 1.104904.
All 15 local cycle cases reached 100% at L8. Worst rank-one anchor drift across depths and braids ≤1.187e−15. Escape uses changed relative geometry.

R4 PASS · `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B run_strike_ml1v2.py --r4` · ≤7.320 s/mode, ≤98,084 KiB peak RSS. See r4.tsv.
JSON and stdout SHA-256 `dd4b374d3363ec0ba02adafa60d4e57dacc014cb360c15438ffd6d8f6798c0f4` in all three modes.
