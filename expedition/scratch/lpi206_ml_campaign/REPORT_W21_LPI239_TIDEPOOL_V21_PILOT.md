# LPI-239 | Tidepool v2.1 controlled pilot

**NO_GO_WITH_NEXT_PEEL**. Seed 23901, four pinned CPU workers, 30 seconds per arm. The primary recipe is 1x/.95, predesignated to match v2.0 P4. The 1x/.99 recipe is an isolated optimizer comparison. The 220-second run was withheld.

| Gate | Result | Passed / tested | Failed clauses |
|---|---|---:|---|
| G1 | PASS | 6/6 | None |
| G2 | FAIL | 4/10 | BPB vs controls, BPB vs previous locked limit, 16 accuracy floor, 16 accuracy vs controls, 32 accuracy floor, 32 accuracy vs controls |
| G3 | PASS | 25/25 | None |
| G4 | PASS | 13/13 | None |
| G5 | FAIL | 19/25 | scan savings, easy scan 2, certified easy scan 2, certified accuracy, speed ratio, adaptive vs reverse CE |
| G6 | PASS | 15/15 | None |

## Changes and controls

- The compact immediate-previous-byte log-odds prior is initialized from adjacent bytes inside audited training windows with 16 marginal pseudocounts. It uses 256 previous-byte rows and 32 fixed output groups, with a 63-group learned marginal bias. Absent previous bytes use the learned marginal bias. Centering the prior row preserves the categorical quotient. The two 4,096-scalar matrices formerly used for the left neighbor of each encoder hold this prior. Those encoder operations now share the right-neighbor matrix. The scan value broadcast vector is reallocated to 63 bias scalars and one signed visual residual gain. All 98,688 parameters remain trainable. There are 98,304 packed scalars and 384 preserved FP32 scalars, exactly 56,832 B. The two fixed byte-group lookup arrays occupy 2,048 B of program constants. The float affine certificate caches 2,048 B of frame distances. These are algorithmic tables, with zero additional fitted payload bytes. The deployment parameter budget is exactly the packed model payload. Transient training buffers and executable constants are accounted separately.
- Text prediction uses a fixed 0.75 multiplier on the Walsh residual plus the affine prior and bias. The compact prior is G32 W4 in the FP32 and quantized training forwards, with straight-through updates to its latent scalars. The six-scan state remains unit normalized. The readout multiplier was fixed before training and stays fixed through evaluation.
- Grid predictions use the exact Manhattan equal-nearest mean and a signed gain initialized at zero, bounded within +/-0.125. Observations are clamped. The visual objective has fixed weight 4. The learned gain must improve on mean-ties by 2% to earn its compute. The matched geometric nulls are computed from the same masks.
- Prefix masks use a constant e63 hidden initialization and schedule time 1. A deterministic sampled revealed-prefix target substitutes for the complementary pass on suffix masks. Random inpainting retains diffusion and complementary masks. Live text recomputes after each sampled byte and applies a UTF-8 DFA viability check using the observed entry and known suffix boundary. Its sequential inference and constraint work are included in the live-panel time.
- Text scan 2 and scan 4 receive CE weights 0.25 and 0.15 and margin penalties 0.15 and 0.10 respectively. The margin target is the greater of 1 nat and the affine pairwise Lipschitz tail threshold, with the tail treated as fixed in the margin derivative. Q after scan 2 is 0.20 for up to eight hidden sites and 0.65 otherwise. Adaptive exits require every hidden site to satisfy the affine certificate, from scan 2 for easy masks and scan 4 for hard masks. Six-scan endpoint replay is independently computed.
- W4-aware training uses real G32 rounding and expansion on a deterministic subset of waves and a rotating text lane, with a detached FP32 teacher, W4 CE, and 0.5 times KL(FP32||W4) in predictive probability space. Softmax KL is invariant to uniform logit shifts. Quantized transposes are cached for the selected lane. The optimizer's spherical rows retain the AVX-512 path and the same schedule. Prior and visual readout slots use Euclidean Adam updates with the same beta2 setting.
- The preliminary build used the original rank lift and latent FP32 prior readout. Both beta settings collapsed rank and exceeded the W4 KL limit. Its adaptive CE replay omitted the affine bias, so its adaptive CE values are excluded from comparisons. The revised build uses actual initial observed code or mask/noise features in the controller lift (0.20 reference, 0.05 current state, 0.25 learned term), represents the prior in W4 from training onward, and fixes the CE path. This is a second diagnostic attempt on the same validation split. The result is unsuitable as independent confirmatory evidence.
- The final no-QAT and noisy-prefix arms each disable one intervention. AR and MDLM use the same original 4x/.999 AdamW controls and final binary. All arms use the same input manifest, seed, worker placement and charged 30-second cap. The last completed update within the cap is restored after an overrun by deterministic replay. The cap includes training, diagnostics and sparse snapshot work. Evaluation, replay restoration, and output serialization are outside the cap. Input sites count each original canvas once. Processed sites count complementary canvases. The periodic W4 teacher adds forward work inside the charged wall time. FLOPs and logical traffic are algorithmic estimates with incomplete charging of new operations. Equal parameters and wall time leave exposure and compute differences.

## Wall metrics

| Arm | Updates | Input/s | Overhead/F | Overhead ms | BPB | Acc16 | Acc32 | Min erank | Min PR | W4 KL | Random MSE | Central MSE |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| P4_95 | 833 | 28237.63 | 6.387% | 1.96362 | 4.65880516 | 0.138184 | 0.106750 | 5.66615 | 2.98324 | 0.02879921 | 0.008978735 | 0.015982259 |
| P4_99 | 900 | 30517.20 | 6.157% | 1.75501 | 4.64786574 | 0.138062 | 0.111328 | 3.65148 | 1.77768 | 0.03180600 | 0.008947478 | 0.015962215 |
| AR | 780 | 26442.12 | 34.811% | 4.20491 | 2.57857841 | 0.456787 | 0.329773 | 4.25553 | 1.96407 | 0.02002527 | 0.023714227 | 0.037023017 |
| MDLM | 656 | 22187.08 | 36.361% | 4.31297 | 5.44660521 | 0.066162 | 0.059082 | 1.98253 | 1.51131 | 0.00153558 | 0.031689012 | 0.033162957 |
| P4_v20 | 814 | 27604.92 | 2.038% | 0.66690 | 5.22651652 | 0.287476 | 0.192078 | 23.34612 | 13.05345 | 0.00668733 | 0.032688242 | 0.036906496 |
| P4_95_no_qat | 887 | 30110.32 | 2.392% | 0.71584 | 4.66764695 | 0.113281 | 0.093445 | 3.44510 | 1.95395 | 0.02855578 | 0.008953970 | 0.015975049 |
| P4_95_noisy | 898 | 30452.14 | 6.183% | 1.76918 | 4.67696958 | 0.106079 | 0.088440 | 4.72709 | 2.39480 | 0.03069928 | 0.008930112 | 0.015960736 |
| Final_95 | 828 | 28080.26 | 3.187% | 1.02060 | 4.75150849 | 0.130127 | 0.102966 | 34.75785 | 15.50839 | 0.00025837 | 0.009036309 | 0.016013231 |
| Final_99 | 855 | 28991.62 | 2.979% | 0.92623 | 4.76568127 | 0.135986 | 0.104248 | 29.70375 | 11.34633 | 0.00021518 | 0.008912299 | 0.015955750 |
| AR_final | 754 | 25560.11 | 34.400% | 4.32443 | 2.43371760 | 0.502075 | 0.372803 | 4.37822 | 2.00458 | 0.02173986 | 0.023177136 | 0.032505299 |
| MDLM_final | 650 | 22004.32 | 36.907% | 4.39751 | 5.48813137 | 0.044556 | 0.044128 | 1.80038 | 1.40985 | 0.00145790 | 0.022748132 | 0.025377667 |
| Final_no_qat | 865 | 29348.35 | 2.385% | 0.73575 | 4.71247938 | 0.127686 | 0.101440 | 38.54377 | 20.76549 | 0.00013181 | 0.008932648 | 0.015955498 |
| Final_noisy | 847 | 28735.16 | 3.199% | 1.00266 | 4.74581981 | 0.144531 | 0.113464 | 38.43940 | 21.03502 | 0.00022109 | 0.008895325 | 0.015962362 |

## Final candidate gate comparisons

| Arm | G1 | G2 | G3 | G4 | G5 | G6 | Train suffix BPB |
|---|---|---|---|---|---|---|---:|
| Final_95 | PASS | FAIL | PASS | PASS | FAIL | PASS | 4.71949898 |
| Final_99 | PASS | FAIL | PASS | PASS | FAIL | PASS | 4.67213234 |
| Final_no_qat | PASS | FAIL | PASS | PASS | FAIL | PASS | 4.69795773 |
| Final_noisy | PASS | FAIL | PASS | PASS | FAIL | PASS | 4.82331407 |

Training-only suffix BPB favors Final_99. The validation BPB difference (.99 minus .95) is +0.014172782. Both arms were independently gated, with the primary .95 recipe retained for the headline decision.

## G2, G4 and G6 detail

Primary conditional BPB 4.751508485, AR 2.433717596, MDLM 5.488131369. W4 BPB 4.756762941, delta +0.005254456. W4 KL 0.000258366 nats against the fixed strict 0.004727 cutoff. Live distinct-2 0.95937500, invalid UTF-8 0.00000000.
Relative to the frozen v2.0 P4 BPB 4.878688703, the primary improves by 0.127180218 BPB. The first compact-readout kill threshold is 4.378688703 BPB. Relative to the contemporaneous P4_v20 arm, the change is -0.475008038 BPB.
Disabling periodic full-model QAT changes KL by -0.000126560 and FP32 BPB by -0.039029106. The compact prior itself is W4 in both arms. The no-QAT control achieved a lower BPB and a lower KL in this wall snapshot. The extra full-model KL objective has no demonstrated benefit at this budget. Noisy-prefix retraining changes BPB by -0.005688680, against the 0.10 improvement target for deterministic initialization.
Learned visual gain +0.012443315. Random single-nearest null 0.018451948, mean-ties 0.008894840, fitted residual 0.009036309, 2% improvement cutoff 0.008716943. Central single-nearest 0.022342728, mean-ties 0.015979329, fitted residual 0.016013231. The learned residual qualification is FAIL.

## G5 | Independent endpoint replay

| Arm | Easy depth | Hard depth | Easy at 2 | Early | Cert easy at 2 | Cert early | Cert acc | Flips | Bound violations | Speedup | Adaptive CE | Reverse CE |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Final_95 | 3.173828 | 5.986328 | 10 | 519 | 10 | 519 | 0.166426 | 0 | 0 | 0.999114 | 5.08474604 | 5.08825812 |
| Final_99 | 3.195312 | 5.982422 | 19 | 521 | 19 | 521 | 0.169746 | 0 | 0 | 1.004989 | 5.03657096 | 5.03935829 |
| Final_no_qat | 3.210938 | 5.742188 | 17 | 642 | 17 | 642 | 0.148559 | 0 | 0 | 1.019963 | 5.04728121 | 5.05076306 |
| Final_noisy | 3.511719 | 6.000000 | 6 | 508 | 6 | 508 | 0.171260 | 0 | 0 | 1.024323 | 5.00713268 | 5.00953211 |

Fixed-depth CE and actual timing, equal-scan reverse assignments, full and early accuracy loss, and the complete per-window tail traces are in the linked arm receipts. Counts refer to 512 easy and 512 hard windows. All early exits require certification. The full-depth comparison is independent of the latch.

## Frozen matched nulls

| Diagnostic | Final_95 | Final_99 |
|---|---:|---:|
| null/compact_model_bpb | 4.751508485 | 4.765681267 |
| null/compact_prior_only_bpb | 4.680987212 | 4.677895610 |
| null/full_bigram_only_bpb | 4.042206684 | 4.042206684 |
| null/full_bigram_residual_bpb | 4.930811820 | 5.137273008 |
| null/noisy_bpb | 4.783325927 | 4.762399271 |
| null/noisy_four_draw_mean_bpb | 4.764209267 | 4.732673362 |
| null/noisy_four_draw_mixture_bpb | 4.733838248 | 4.702381135 |
| null/prior_max_w4_logit_delta | 0.000000000 | 0.000000000 |
| null/shuffled_context_bpb | 7.214252860 | 7.222553347 |
| null/temperature1_w4_kl | 0.000436362 | 0.000358472 |
| null/unigram_only_bpb | 5.481187760 | 5.481187760 |
| null/unigram_residual_bpb | 5.780746344 | 5.818081784 |
| train_only/image_gain_gradient | 0.499048710 | 0.352315366 |
| train_only/image_tangent_gradient_norm | 0.000103026 | 0.000062522 |
| train_only/suffix_bpb | 4.719498983 | 4.672132341 |
| train_only/text_tangent_gradient_norm | 1.376414316 | 1.322776551 |

The full bigram table is a temporary exploratory scoring reference with a 524,288 B FP64 count/probability table and a 2,048 B marginal vector. Its BPB cannot qualify the locked 56,832 B model. The shuffled-context swap keeps state and weights frozen. The four-draw mixture uses four forward passes. The gradient norms are training-only measurements at the wall weights. The fixed visual mixing weight was chosen before training.

## Exact primary clauses

| Gate | Clause | Value | Op | Limit | Result |
|---|---|---:|---|---:|---|
| G1 | input sites/s | 28080.26246 | >= | 2000 | PASS |
| G1 | rate / faster control | 1.098596988 | >= | 0.2 | PASS |
| G1 | updates | 828 | >= | 256 | PASS |
| G1 | overhead / F | 0.03186849349 | < | 0.15 | PASS |
| G1 | overhead ms | 1.020600833 | < | 1.97 | PASS |
| G1 | v2.1 rate / AR | 1.098596988 | > | 1 | PASS |
| G2 | BPB vs controls | 4.751508485 | <= | 2.683717596 | FAIL |
| G2 | BPB vs previous locked limit | 4.751508485 | <= | 2.686014471 | FAIL |
| G2 | BPB vs unigram | 4.751508485 | <= | 5.38118776 | PASS |
| G2 | 16 accuracy floor | 0.1301269531 | >= | 0.2 | FAIL |
| G2 | 16 accuracy vs controls | 0.1301269531 | >= | 0.4720751953 | FAIL |
| G2 | 32 accuracy floor | 0.1029663086 | >= | 0.2 | FAIL |
| G2 | 32 accuracy vs controls | 0.1029663086 | >= | 0.3428027344 | FAIL |
| G2 | live distinct-2 | 0.959375 | >= | 0.86390625 | PASS |
| G2 | invalid UTF-8 | 0 | <= | 0.129375 | PASS |
| G2 | unresolved | 0 | = | 0 | PASS |
| G3 | init 16 erank | 39.04197971 | >= | 8 | PASS |
| G3 | init 16 pr | 25.99795267 | >= | 8 | PASS |
| G3 | init 16 correlation | 0.6670065041 | <= | 0.995 | PASS |
| G3 | init 16 peak/RMS | 1.568270596 | <= | 9.0001 | PASS |
| G3 | init 16 max/median | 1.202278212 | <= | 6.186888565 | PASS |
| G3 | init 16 centered max/median | 1.201054726 | < | 20 | PASS |
| G3 | init 32 erank | 48.30374283 | >= | 8 | PASS |
| G3 | init 32 pr | 35.76426858 | >= | 8 | PASS |
| G3 | init 32 correlation | 0.5209751553 | <= | 0.995 | PASS |
| G3 | init 32 peak/RMS | 1.585117103 | <= | 9.0001 | PASS |
| G3 | init 32 max/median | 1.158750054 | <= | 7.597687787 | PASS |
| G3 | init 32 centered max/median | 1.150566606 | < | 20 | PASS |
| G3 | raw 16 erank | 34.75784738 | >= | 8 | PASS |
| G3 | raw 16 pr | 15.50839336 | >= | 8 | PASS |
| G3 | raw 16 correlation | 0.7357205664 | <= | 0.995 | PASS |
| G3 | raw 16 peak/RMS | 1.695093932 | <= | 9.0001 | PASS |
| G3 | raw 16 max/median | 1.435514343 | <= | 9.0001 | PASS |
| G3 | raw 16 centered max/median | 1.221108708 | < | 20 | PASS |
| G3 | raw 32 erank | 41.64904241 | >= | 8 | PASS |
| G3 | raw 32 pr | 17.74818676 | >= | 8 | PASS |
| G3 | raw 32 correlation | 0.617917183 | <= | 0.995 | PASS |
| G3 | raw 32 peak/RMS | 1.688938243 | <= | 9.0001 | PASS |
| G3 | raw 32 max/median | 1.438035559 | <= | 9.0001 | PASS |
| G3 | raw 32 centered max/median | 1.19615095 | < | 20 | PASS |
| G3 | max training activation ratio | 1.972856267 | <= | 9.0001 | PASS |
| G4 | payload bytes | 56832 | = | 56832 | PASS |
| G4 | native parity fixtures | 16 | = | 16 | PASS |
| G4 | KL fixed strict threshold | 0.0002583656547 | < | 0.004727 | PASS |
| G4 | KL vs controls | 0.0002583656547 | <= | 0.00445790485 | PASS |
| G4 | KL absolute | 0.0002583656547 | <= | 0.03 | PASS |
| G4 | positive BPB increase | 0.005254455892 | <= | 0.05 | PASS |
| G4 | BPB increase vs controls | 0.005254455892 | <= | 0.01 | PASS |
| G4 | v2.1 BPB increase | 0.005254455892 | <= | 0.01 | PASS |
| G4 | 16 accuracy loss | 0.001586914062 | <= | 0.01 | PASS |
| G4 | 32 accuracy loss | 0.001037597656 | <= | 0.01 | PASS |
| G4 | live distinct-2 | 0.9630208333 | >= | 0.91140625 | PASS |
| G4 | live accuracy loss | 0.0029296875 | <= | 0.02 | PASS |
| G4 | unresolved | 0 | = | 0 | PASS |
| G5 | easy depth | 3.173828125 | <= | 3.6 | PASS |
| G5 | depth difference | 2.8125 | >= | 0.5 | PASS |
| G5 | scan savings | 0.2366536458 | >= | 0.25 | FAIL |
| G5 | easy scan 2 | 10 | >= | 128 | FAIL |
| G5 | early | 519 | > | 0 | PASS |
| G5 | certified fraction | 1 | >= | 0.5 | PASS |
| G5 | certified easy scan 2 | 10 | >= | 64 | FAIL |
| G5 | certified accuracy | 0.1664258189 | >= | 0.5 | FAIL |
| G5 | certified flips | 0 | = | 0 | PASS |
| G5 | all flips | 0 | = | 0 | PASS |
| G5 | bound violations | 0 | = | 0 | PASS |
| G5 | site bound violations | 0 | = | 0 | PASS |
| G5 | speed ratio | 0.9991141718 | >= | 1.1 | FAIL |
| G5 | 0 accuracy loss | 0 | <= | 0 | PASS |
| G5 | 0 CE increase | 0.001629301699 | <= | 0.05 | PASS |
| G5 | 0 early accuracy loss | 0 | <= | 0 | PASS |
| G5 | 0 early CE increase | 0.001629301699 | <= | 0.05 | PASS |
| G5 | 1 accuracy loss | 0 | <= | 0 | PASS |
| G5 | 1 CE increase | 1.97766416e-06 | <= | 0.05 | PASS |
| G5 | 1 early accuracy loss | 0 | <= | 0 | PASS |
| G5 | 1 early CE increase | 0.0001446520072 | <= | 0.05 | PASS |
| G5 | equal total_scans | 4690 | = | 4690 | PASS |
| G5 | equal adaptive_dense_flops | 2.057306112e+10 | = | 2.057306112e+10 | PASS |
| G5 | equal adaptive_solve_flops | 1336762560 | = | 1336762560 | PASS |
| G5 | adaptive vs reverse CE | 5.084746037 | <= | 5.083258121 | FAIL |
| G6 | byte code errors | 0 | = | 0 | PASS |
| G6 | clean MSE | 2.489175778e-17 | <= | 1e-12 | PASS |
| G6 | random fixed MSE threshold | 0.009036308915 | < | 0.018083 | PASS |
| G6 | random MSE vs clean | 0.009036308915 | <= | 0.04 | PASS |
| G6 | random MSE vs original null | 0.009036308915 | <= | 0.01808290924 | PASS |
| G6 | random MSE vs controls | 0.009036308915 | <= | 0.03274813229 | PASS |
| G6 | random flags | 0 | = | 0 | PASS |
| G6 | random observed changes | 0 | = | 0 | PASS |
| G6 | central fixed MSE threshold | 0.01601323076 | < | 0.018083 | PASS |
| G6 | central MSE vs clean | 0.01601323076 | <= | 0.04 | PASS |
| G6 | central MSE vs original null | 0.01601323076 | <= | 0.02189587375 | PASS |
| G6 | central MSE vs controls | 0.01601323076 | <= | 0.03537766703 | PASS |
| G6 | central flags | 0 | = | 0 | PASS |
| G6 | central observed changes | 0 | = | 0 | PASS |
| G6 | modality replay | 1 | = | 1 | PASS |

## Verdict and next peel

The final pilot remains a diagnostic single-seed, same-validation-split comparison. A failed hard gate blocks the 220-second run. The optimizer comparison changes update counts under equal wall time. Its validation minimum is descriptive.
- G2 next peel: the compact readout misses the first kill threshold by 0.372819782 BPB. Compare a train-only frequency-adaptive allocation of the same 8,192 prior scalars against the frozen full-bigram and shuffled-context nulls, with specific next-byte classes for the most frequent bytes. Require the original BPB and accuracy gates before increasing the wall budget.
- G5 next peel: 10/512 easy windows certify at scan 2, against 64 required. Certified accuracy is 0.166426. Improve correct-class margin on the one-hole task and vectorize the affine pairwise bound. Preserve the independently computed six-scan endpoint and test the 1.10x actual speed requirement. The measured adaptive CE advantage is 0.003512085 BPB, against 0.005 required.
- G6 next peel: mean-ties alone gives 0.008894840 random and 0.015979329 central MSE. Keep the zero-gain geometric anchor as the next null, and require a trained innovation to beat it by 2%. The fixed 4x image mixing weight is a heuristic. Norm-based adaptive mixing, a smaller spherical step, and non-restarting warmup remain untested subordinate probes.
- Retain the content-conditioned rank lift and W4 prior representation if G1, G3 and G4 pass. Repeat any further candidate on fresh train-only selection and a new held-out panel before a locked 220-second decision.

## Reproducibility

- Guarded C++ self-test 57/57 passed. Exact native/expanded W4 parity 16/16 per arm. 98,688 trainable scalars, 56,832 B packed. CPU AVX-512, C++20, -O3 -march=native -mavx512f -pthread -fopenmp -fno-fast-math -ffp-contract=off -Wall -Wextra.
- All binary invocations use the required K-06 guard with 12 GiB minimum memory and 360-second timeout. All weight snapshots, packed payloads, logs, update ledgers, trace files and binaries are external to both project directories. WEIGHTS=0 in the projects. The preexisting project binary was not overwritten. The workspace has no Git metadata, and no push was made.
- Final binary SHA-256 `03a96eb297911cbb1f027c26f2805d6afc7e87c7177bef95b76f0091ec96ee25`
- Preliminary binary SHA-256 `4a6725a568400eb44224aa6045e187a44fb879b50d6f57a2c3c9b748960535b3`
- JSON SHA-256 `0070b752df034af7aeabd4c2d6680e26d11d7c85e705b9172e48378eb39f6528`
- Aggregate `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v21_pilot/STAGE3B_TIDEPOOL_RECEIPT_S23901_V21_PILOT.json`
- Full input/artifact hashes, argv, source hashes, raw per-arm receipts and every numerical clause are embedded in the aggregate. The verification script reconstructs the report, aggregate and 15-line receipt under all three R4 interpreter modes (-I -B, -I -O -B, -I -B -W error).
