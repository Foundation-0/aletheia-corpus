# Door 1 · Dory 2.0-4B · CLOSED_ARTIFACT
The benchmark is verified. KG-D1B failed. Scores use 1,168 held-out targets and six exact-answer tasks.
| Cycle / arm | NLL | KL | Top-1 | Exact |
|---|---:|---:|---:|---:|
| 1 / BF16_REF | 2.086098508 | 0.000000000 | 100.0000% | 0/6 |
| 1 / W4_RTN | 2.094597118 | 0.111131806 | 85.2740% | 0/6 |
| 1 / ML7B_TRACE_W4W6 | 2.105556039 | 0.111892064 | 86.1301% | 0/6 |
| 1 / TRACE_0625 | 2.108272251 | 0.119615256 | 85.1884% | 0/6 |
| 1 / ML7A_INPUT_GAUGE | 2.114438335 | 0.129398001 | 85.5308% | 0/6 |
| 1 / ML7AB_BRAID | 2.100815110 | 0.113267353 | 85.6164% | 0/6 |
| 2 / C2_DIAG | 2.148227826 | 0.084564920 | 85.5308% | 1/6 |
| 2 / C2_PULLBACK | 2.147454868 | 0.080493729 | 85.9589% | 2/6 |
| 2 / C2_O | 2.092064483 | 0.089165318 | 87.5856% | 1/6 |
| 2 / C2_DIAG_O | 2.136894589 | 0.078757155 | 86.3870% | 1/6 |
| 1 / KV_Q8 | 2.085698377 | 0.000779839 | 98.8014% | 0/6 |
| 1 / KV_Q4 | 2.084939006 | 0.004336187 | 97.5171% | 0/6 |

KG-D1A passed. (WRᵀ)(Rx) FP64 max 3.73e−14, BF16 weight inverse peak 0.0002594, [D_scale,D_gate] error 0.000.
ML7B null-minus-arm ΔKL / ΔNLL was −0.004464 / −0.008432 random, −0.005501 / −0.015730 magnitude, −0.004441 / −0.014580 Gaussian.
ML7B lost both metrics on 5/5 seeds of each stochastic null. Holm p = 1 for all three. Five exact signs give raw p ≥ 1/32.
KG-D1C matched BF16 at the 0/6 floor. All direct answers terminated. Short calculations were often truncated.
Restoring O reduced KL most (0.071158413). C2_O routes 35,328 W6 rows by saved diagonal loss and cuts KL 19.766%.
C2_DIAG_O cuts KL 29.132% with higher NLL. Each W6 arm except TRACE_0625 adds 0.25 bpw relative to W_in.
KG-D1D measured Q4/Q8 key noise 319.78× and KL 5.56×. Direct answers were identical to BF16.
Gemma PLE NULL. Projection RMS 0.03429841, attenuation 0.99993881, ×64 NLL 4.07119235 → 4.07551627, KL 0.00161095.
R4 3/3, 0 warnings, 0 bare asserts. GPU allocated/reserved peaks 5.4216/5.6855 GiB, exit 0 bytes, idle 2 MiB.
SHA-256 values follow. See SHA256SUMS for all receipts.
- `door1_ml7_closer.py` `ef45750dfa189478cc856e8032cde16776a082c9728d458aa791514aa8493f87`
- `results_door1_ml7.json` `3d7581401eb34744328a1b086cc4234cedc39255743bd15ab4752c0536689e55`
- `DOOR1_ML7_REPORT.md` `1b7b77e0ca054e15f0caa4fdd57f29137bbc225da829e545ad5d7557f8ff903e`
