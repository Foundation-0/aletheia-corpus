# Tidepool v2.4 pilot and v2.5 architectural unlock

Verdict: **GO_SPEED_CERT_G2_STRUCTURAL_PIVOT**. This authorizes a structural design experiment, not a claim that the locked quality and certificate speed gates passed. Seed 23901, four threads, 30 seconds per arm; self-test 171/171. Host load average 1.50, available memory 17.2 GiB. Cross-pilot speed comparisons are confounded by host conditions.

## Gate comparison

| Gate | v2.3 | v2.4 evidence and interpretation |
|---|---|---|
| G1 throughput | FAIL, 19,364.95 sites/s, 0.790 of AR | PASS on throughput: 33,683.178456 vs AR 26,398.321352 sites/s, 1.276x; 992 vs 778 updates, overhead 0.0346510. |
| G2 quality | FAIL, FP32 deterministic BPB 4.777844, AR 2.455890, MDLM 5.478335, acc16/32 0.258545/0.180420 | FAIL: FP32 four-draw mixture 5.064078346, deterministic 5.011441392, single draw 5.127549519; W4 mixture 5.059034653. AR FP32 2.515258115, MDLM 5.563184378; FP32 acc16/32 0.165771484/0.121337891. The often-quoted 4.7778 to 5.0590 compares different evaluation and precision protocols. |
| G3 generation | PASS 25/25, distinct-2 0.956250, invalid UTF-8 0 | FP32 distinct-2 0.964583333, invalid UTF-8 0, accuracy 0.0517578125; W4 distinct-2 0.969791667, invalid UTF-8 0. These saved metrics support the listed clauses; no aggregate gate receipt is present. |
| G4 W4 | PASS 13/13, KL 0.001010, BPB delta +0.003863 | Self-test 16/16 native parity, skip readout parity 0; KL 0.000137384676, mixture W4 minus FP32 BPB -0.005043693. |
| G5 adaptive certificate | FAIL, ratio 0.991159, scan2 117, certified accuracy 0.309981 | FAIL: ratio 1.025459164 < 1.10; scan2 198, certified accuracy 0.178375477 < 0.5; 524 certified early exits, fraction 1, 0 flips and 0 bound violations; adaptive/reversed CE 5.176790579/5.180229206, advantage 0.003438627 < 0.005. |
| G6 visual and ablation | PASS 15/15; auxiliary random residual qualification FAIL, random MSE 0.008931 | random MSE 0.00893005384 vs mean-ties 0.00889484029; central 0.01597536842 vs 0.01597932873; 0 observed changes, modality replay 1, weights and text hashes unchanged. Auxiliary residual qualification fails. Matched-update text ablation is below. No aggregate G6 receipt is present. |

V4-1 solver microbenchmark: 194.016375 to 71.1770625 microseconds, 2.725827x; scalar forward and backward parity 0, AVX error 1.38778e-16. V4-2 certificate microbenchmark: 1952.14453125 to 1697.4609375 ns per call, C = 0.00169746094 ms per SIMD certificate, 1.150038x. This is per-call microbenchmark cost, not end-to-end certificate overhead. Full and adaptive medians are 343.025898 and 334.509564 ms, respectively; their difference does not isolate certificate overhead. The saved JSON does not separately measure end-to-end C.

## Matched-update factorial

384 updates, seed 23901, four threads, deterministic validation BPB. One seed, not a statistical replication.

| Config | V4-3 | V4-5 | BPB | gate | wall s |
|---|---|---|---:|---:|---:|
| C0 v23 reference | off | off | 4.861315 | 0.507671 | 13.45 |
| C1 v24 full | on | on | 5.081438 | 0.368462 | 10.82 |
| C2 | on | off | 5.108085 | 0.362422 | 10.47 |
| C3 | off | on | 4.840311 | 0.503270 | 11.37 |
| C4 | off | off | 4.861315 | 0.507671 | 13.15 |

C1-C3 = +0.241127 and C2-C4 = +0.246770 BPB for enabling V4-3; C1-C0 = +0.220123 for the combined intervention. V4-5 improves C3-C4 by -0.021004 and C1-C2 by -0.026647 in this experiment. C0 and C4 match at the reported precision and other reported metrics; this is not evidence that all artifacts are byte-identical. C3's faster wall time is an observation from one run, not an isolated V4-5 speed claim.

## SOP-25 x SOP-27 why peel: regression

T1 observation: V4-3 on shifts BPB upward in both V4-5 settings and correlates with a lower learned gate. T2 intervention: C2 remains poor without V4-5; C3 recovers with V4-5 enabled; C4 reproduces C0's reported values. The factorial attributes this matched-update regression to the V4-3 treatment, including its bundled changes, rather than proving a unique microscopic cause. The original time-budget pilots used different update counts and evaluation protocols.

T3 mechanism candidate from experiment.hpp and optimizer.hpp: for boundary b and wave w, r=b+(w mod (64-b)); reveal sites [b,r), then optimize L_prefix=CE(r) with weight 1 and omit the paired complement. Previously the loss used all hidden sites with hidden/64 weighting and the paired complement. Thus the intervention simultaneously changes input masks, target count, loss weighting, time and complementary supervision. A changed gradient distribution can reduce the learned gate, but no recorded intervention isolates which change caused it. Leakage, a specific scaling defect, and the causal path from changed gradients to gate are unproven. V4-5's pressure weights share slot 22 with the control path, and recorded gradient cosines -0.0492 and -0.3959 show possible conflict; the factorial nevertheless shows a net BPB improvement at this setting, not proof that conflict is harmless everywhere.

T4 false-bedrock tests: restore all-hidden targets and complementary examples one at a time while holding mask, weights, time and update count fixed; measure per-component gradient norms, gate gradient and held-out BPB across seeds. Reject a proposed mechanism if the relevant isolated intervention fails to reproduce the effect. Never call the measured gate correlation a derived causal equation.

## SOP-25 x SOP-27 why peel: fixed readout

T1: Eq. 10 reports 8 hidden suffix sites, squared CE-gradient norm 11.5950320885684 and projected squared norm 4.4189283913727522. T2: for fixed W in R^(256 x 64), P=W(W^T W)^+W^T and R_ret=||Pg||^2/||g||^2=0.38110531800333658, leaving 0.61889468199666342 of squared norm outside the column space. This is a squared-norm fraction for the measured aggregate gradient, not 61.89% of the gradient magnitude or an all-example universal loss. Rank 64 limits first-order logit directions for this fixed head; g in ker(W^T) gives no gradient through that head. Other model paths can still carry gradients.

T3 false bedrock: a faster solver cannot by itself expand this fixed head's output image. T4: compare matched-budget heads on held-out per-example and aggregate projected norms, BPB, output log-probability rank and per-head Jacobian rank. Measure gate saturation and memory collisions; a nonlinear mixture may expand expressiveness but does not guarantee recovery or better quality.

## Tidepool v2.5 specification

Keep V4-1 and V4-2; keep V4-5 as a tested candidate with its slot-22 sharing made explicit, and disable V4-3, restoring v2.3 lane semantics. Separate slot 22 pressure and control parameters in a controlled follow-up, with parameter accounting and ablation. Add three independently switchable changes:

* [onóna](https://arxiv.org/abs/2611.10556v2): `struct TwinHead { std::array<float,256*64> e0,e1; std::array<float,256> router; };` use tied input `(e0[x]+e1[x])/2`; at output compute `p=alpha*softmax(e0*h)+(1-alpha)*softmax(e1*h)`, alpha from the observed current token only. Mix probabilities after normalization, use stable log-sum-exp and never route using hidden target bytes. A two-head mixture is a proposed rank escape, not a guaranteed full-rank Jacobian. Two tables add 32,768 float parameters before any replacement or compression.
* [Engram](https://arxiv.org/abs/2601.07372v2): `struct NgramMemory { std::vector<float> table; std::array<uint64_t,3> seeds; size_t buckets, dim; };` hash observed causal byte n-grams of lengths 2, 3, 4 to bounded rows, aggregate and context-gate a 64-dimensional memory vector into the residual. Specify deterministic hash seeds, collision counters, serialization and mask handling. Disable a lookup if any source byte is hidden. Account for actual memory and W4 packing; test absent and shuffled lookups.
* [CHORUS-GRAD generalized Sigsoftmax](https://wdlctc.github.io/chorus-grad.html): `struct SigHead { float a,b; };` for each head apply a separately specified stable normalized score `s_i=exp(z_i)*sigmoid(a*z_i+b)` before the probability mixture. Initialize a=0,b=0 to recover softmax exactly. This is an adaptation; verify its parameterization against the source before claiming an exact reproduction. Add finite-difference and extreme-logit tests.

Stage-1 kill gates, pre-registered against the C3 baseline, same data, budgets and at least three seeds: G1 median throughput >= AR and >= 90% of C3, overhead <= 5%; G2 deterministic held-out BPB improves C3 by >= 0.05 in each seed with no mixture BPB regression, report AR gap; G3 invalid UTF-8 <= baseline and distinct-2 >= 0.95; G4 W4 parity 16/16, KL < 0.004727, absolute BPB shift <= 0.01; G5 zero flips and bound violations, certified fraction 1, adaptive/full throughput >= 1.10 and certified accuracy >= 0.5; G6 no observed pixel changes, replay hashes stable and random MSE <= 0.98 times mean-ties null. Fail any clause and stop promotion. Report added parameters, total serialized bytes, latency and peak memory, and compare each module alone and combined. These prospective thresholds are a proposed test plan, not measurements.

Sources: `stage3b_v24_pilot/*.json`, `v24_ablation_extracted.txt`, `REPORT_W23_LPI239_TIDEPOOL_V23_PILOT.md`, and Tidepool `src/experiment.hpp` and `src/optimizer.hpp`. No training or compilation was performed for this report.
