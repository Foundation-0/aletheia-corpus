# LPI-239 | Tidepool v2.2 controlled pilot audit

**NO_GO_WITH_NEXT_PEEL**. Seed 23901, four pinned CPU workers, 30 seconds per arm, all runs through the host resource guard (min 10 GiB, 360 s timeout) per `run_v22.sh`. The primary arm is Final_95 (1x/.95, `--v22`); the controls AR_final and MDLM_final (4x/.999) ran with the same v2.2 binary, same manifest, seed and cap. The 220-second run was withheld. This audit read the completed artifacts only: no C++ source was modified and no training was re-run.

## Gate summary (v2.2, primary arm Final_95)

| Gate | Result | Passed / tested | Failed clauses |
|---|---|---:|---|
| G1 | PASS | 6/6 | None |
| G2 | FAIL | 5/10 | BPB vs controls, BPB vs previous locked limit, 16 accuracy vs controls, 32 accuracy floor, 32 accuracy vs controls |
| G3 | PASS | 25/25 | None |
| G4 | FAIL | 12/13 | KL fixed strict threshold |
| G5 | FAIL | 21/25 | easy scan 2, certified accuracy, speed ratio, adaptive vs reverse CE |
| G6 | PASS | 15/15 | None |

Residual qualification (auxiliary to G6): FAIL. Random MSE 0.008895035 does not beat the mean-ties null 0.008894840 by 2 percent (cutoff 0.008716943); the fitted residual MSE exceeds the mean-ties null by 0.000000195. The verdict rule requires all six gates plus residual qualification, so the verdict is NO_GO_WITH_NEXT_PEEL.

Gate formulas and thresholds are identical to `STAGE3B_TIDEPOOL_RECEIPT_S23901_V21_PILOT.json` (recomputed by `verify_v22.py`, adapted line-for-line from `verify_v21.py`). The only textual changes are the two clause names that embed the version: `v2.1 rate / AR` became `v2.2 rate / AR` and `v2.1 BPB increase` became `v2.2 BPB increase`, with unchanged formulas and limits. The hardcoded previous locked limit 2.686014471 is retained unchanged.

## Side-by-side v2.0 -> v2.1 -> v2.2 (primary arms P4, Final_95, Final_95)

| Metric | v2.0 (P4) | v2.1 (Final_95) | v2.2 (Final_95) |
|---|---:|---:|---:|
| G1 | PASS | PASS | PASS |
| G2 | FAIL | FAIL | FAIL |
| G3 | PASS | PASS | PASS |
| G4 | FAIL | PASS | FAIL |
| G5 | FAIL | FAIL | FAIL |
| G6 | FAIL | PASS | PASS |
| Conditional BPB (FP32) | 4.878688703 | 4.751508485 | 4.846769820 |
| AR control BPB | 2.436014470 | 2.433717596 | 2.578578410 |
| MDLM control BPB | 5.501041030 | 5.488131369 | 5.582165166 |
| W4 BPB delta (W4 minus FP32) | -0.004613540 | +0.005254456 | +0.000314822 |
| W4 KL (nats) | 0.007355830 | 0.000258366 | 0.005752846 |
| Acc16 | 0.300659180 | 0.130126953 | 0.239746094 |
| Acc32 | 0.213806150 | 0.102966309 | 0.143310547 |
| Live distinct-2 | 0.992708330 | 0.959375000 | 0.970312500 |
| Invalid UTF-8 | 0.617187500 | 0.000000000 | 0.000000000 |
| Input sites/s | 26552.45 | 28080.26 | 27461.31 |
| Overhead / F | 2.399% | 3.187% | 2.755% |
| Overhead ms per update | 0.81560 | 1.02060 | 0.90284 |
| Updates in 30 s | 783 | 828 | 810 |
| Text targets | 696192 | 320282 | 720384 |
| Easy depth / hard depth | 2.986328 / 3.000000 | 3.173828 / 5.986328 | 3.000000 / 5.867188 |
| Easy at scan 2 | 7 | 10 | 95 |
| Certified easy at scan 2 | 0 | 10 | 95 |
| Early exits | 1024 | 519 | 579 |
| Certified early | 59 | 519 | 579 |
| Certified fraction | 0.057617 | 1.000000 | 1.000000 |
| Certified accuracy | 0.830508 | 0.166426 | 0.282383 |
| Flips | 1943 | 0 | 0 |
| Speed ratio (full / adaptive) | 2.102460 | 0.999114 | 1.015867 |
| Scan savings | n/a (pre-clause) | 0.236654 | 0.261068 |
| Adaptive CE / reverse CE | 4.84615853 / 4.84311848 | 5.08474604 / 5.08825812 | 4.75497244 / 4.75620887 |
| Random MSE | 0.032668560 | 0.009036309 | 0.008895035 |
| Central MSE | 0.036890220 | 0.016013231 | 0.015978105 |
| Trainable scalars / packed bytes | 98,688 / 56,832 | 98,688 / 56,832 | 98,688 / 56,832 |

Notes on the table: the v2.0 pilot used the earlier gate clause set (its G5 failed on depth difference, scan2_easy, certified_fraction, certified_scan2_easy and adaptive vs reverse CE; scan savings and the equal-scan clauses did not exist yet), so its row values are the measured wall numbers, not v2.1-formula clauses. v2.1 and v2.2 use identical gate formulas. v2.0 AR/MDLM BPBs are 2.436014470 and 5.501041030 from the v2.0 report; v2.1 controls are AR_final 2.433717596 and MDLM_final 5.488131369; v2.2 controls are AR_final 2.578578410 and MDLM_final 5.582165166.

## v2.2 wall metrics (all three arms, same binary, seed, manifest, 30 s cap)

| Arm | Updates | Input/s | Overhead/F | Overhead ms | BPB | Acc16 | Acc32 | Min erank | Min PR | W4 KL | Random MSE | Central MSE |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Final_95 | 810 | 27461.31 | 2.755% | 0.90284 | 4.84676982 | 0.239746 | 0.143311 | 36.37380 | 23.03910 | 0.00575285 | 0.008895035 | 0.015978105 |
| AR_final | 780 | 26439.32 | 34.776% | 4.18498 | 2.57857841 | 0.456787 | 0.329773 | 4.25553 | 1.96407 | 0.02002527 | 0.023714227 | 0.037023017 |
| MDLM_final | 670 | 22670.21 | 35.581% | 4.17482 | 5.58216517 | 0.112793 | 0.119568 | 2.46044 | 2.08709 | 0.00399736 | 0.018871608 | 0.021262850 |

Final_95 train suffix BPB is 4.683067839 (v2.1: 4.719498983, improved by 0.036431144), while validation BPB regressed to 4.846769820 (v2.1: 4.751508485, worse by 0.095261335). The train-to-validation gap widened from 0.032009502 to 0.163701981: the v2.2 changes improved the training suffix objective but underfit the validation panel at this 30 s budget. Text targets were restored to 720,384 (v2.1: 320,282), above the AR control 693,504, so fix #6 achieved exposure parity. The learned visual gain collapsed to 0.000178270 (v2.1: 0.012443315).

## Implemented v2.2 C++ changes (file:line)

Changed files by SHA-256 against the v2.1 receipt `sources`: `src/ablation.hpp`, `src/config.hpp`, `src/experiment.hpp`, `src/model.hpp`, `src/optimizer.hpp`, `src/self_test_v2.hpp`. New launcher `run_v22.sh`. Unchanged: `Makefile`, `src/main.cpp` and 13 other headers. All behavioral changes are gated behind the new `--v22` flag; the AR and MDLM arms run without variant flags.

1. Flag: `config.hpp:421` adds `v22` to the Variant struct; `config.hpp:483-485` adds `--v22`, which sets v22=v21=rank=fast=bent=supervise=anchor=cert=true and cosine=false (the v2.1 feature set plus v22).
2. Fix #1 residual gate: `model.hpp:287-290` - `residual_gate` returns the learned scalar at `visual_gain_slot[63]` under v22 instead of the fixed 0.75 `readout_temperature`; bias groups 62 and 63 were merged to free this scalar inside the same 56,832 B budget. The gate is zero-initialized (self-test `v22.gate.zero_init`) and trained through the raw-logit gradient at `model.hpp:336-341` (`bias[63] += gate_grad`; raw logits captured at `model.hpp:750-751`, passed at `model.hpp:777`). It is applied in the readout at `model.hpp:319` and in the certificate at `model.hpp:346`.
3. Fix #2 compact prior allocation: `experiment.hpp:52-90` - the v22 branch counts bigrams at full 256x256 resolution inside audited training windows and projects each previous-byte row onto the 32 output groups with probability-weighted log-space averaging and adaptive pseudocounts (alpha 4/8/16 by row frequency), replacing the v2.1 grouped-count init with 16 marginal pseudocounts. Same 8,192-scalar prior budget, zero payload growth.
4. Fix #3 multi-byte context channel: `model.hpp:308-316` - under v22, when the byte at site-2 is observed, a skip-1 bigram term adds 0.5 times the same prior-table row of `e.bytes[site-2]` to the 32 prior groups; gradient at `model.hpp:330-335`. Fixed 0.5 weight, zero new parameters. Self-test `v22.multibyte.skip1` pins the term numerically.
5. Fix #4 certificate pre-filter: `model.hpp:352-405` - `contextual_certificate` finds the winner and runner-up with `std::max_element` plus one scan, computes the minimum diff, and under v22 returns false early when the closest competitor already fails its outward-rounded bound; otherwise it runs a blocked 8-wide exact-bound loop instead of the scalar 255-competitor loop with 510 `nextafter` calls per site check. Verified bit-exact against the scalar reference by self-test `v22.cert.prefilter_parity` (0 mismatches).
6. Fix #5 latch schedule and vacuous skip: `model.hpp:478-481` - the hard-mask latch gate moves from k+1>=4 to k+1>=5 under v22 (easy masks unchanged at k+1>=2); `model.hpp:493-506` - at depth 6 the vacuous certificate (empty tail loop, test degenerates to gap > 2^-38) is replaced by a value-based top-2 scan with 2 `nextafter` calls. Self-tests `v22.latch.min_depth` and `v22.cert.vacuous_parity` verify the schedule and parity.
7. Fix #6 text target parity: `ablation.hpp:39-44`, `optimizer.hpp:214` and `optimizer.hpp:243`, `experiment.hpp:122-129` - the v2.1 sampled revealed-prefix substitution is gated `variant.v21&&!variant.v22`, so under v22 the complementary pass always runs for paired tidepool examples and every hidden site is a target. Text targets rose from 320,282 (v2.1) to 720,384.
8. Self-tests: `self_test_v2.hpp:166-253` adds `self_test_v22` (registered at `self_test_v2.hpp:309`) with 11 new checks: `v22.gate.zero_init`, `v22.gate.zero_residual`, `v22.gate.scale`, `v22.multibyte.skip1`, `v22.cert.prefilter_parity`, `v22.cert.vacuous_parity`, `v22.latch.min_depth`, `v22.params` (98,688), `v22.payload` (56,832), `v22.w4.expansion`, `v22.w4.parity_16` (16). The guarded self-test is 68/68 PASS with 0 errors.

## Non-autoregressive confirmation

Tidepool remained a genuine non-autoregressive diffusion architecture; no causal AR cheating was introduced:

- The skip-1 channel (`model.hpp:313-316`) reads only `e.obs[site-2]`, that is, bytes already observed in the input example. It never reads generated or right-side context, reuses the existing prior table at a fixed 0.5 weight, and adds zero parameters. In panel1 scoring the hidden suffix bytes are scored with true observed bytes as context, exactly as in v2.1; in training the channel conditions only on observed (non-hidden) bytes.
- The residual gate (`model.hpp:289-290`) is a learned scalar multiplying the Walsh residual logits, zero-initialized and trained by gradient; it does not alter the state update or the scan schedule.
- The diffusion core is untouched: hidden sites still initialize to noise at time 1 and are refined by six unit-normalized spherical scans (`tide_forward` scan loop, `model.hpp:417-476`). Fix #6 actually restores the complementary-mask paired pass (`optimizer.hpp:243`, `ablation.hpp:43-44`), so training is bidirectional infilling, not left-to-right factorization.
- The AR arm remains a separate causal ablation control: its v2.2 weights are bit-identical to the v2.1 preliminary AR run (see audit findings), confirming the AR code path was not merged into or altered for the tidepool arm.

## G2, G4 and G6 detail

Primary conditional BPB 4.846769820, AR 2.578578410, MDLM 5.582165166; unigram 5.481187760. W4 BPB 4.847084642, delta +0.000314822 (v2.1: +0.005254456, much tighter quantization match). W4 KL 0.005752846 nats against the fixed strict 0.004727 cutoff: FAIL by 0.001025846, though it passes the controls-relative limit 0.006997363 and the absolute 0.03. Live distinct-2 0.97031250, invalid UTF-8 0.00000000, unresolved slots 0. Acc16 0.239746094 now passes the 0.2 floor (v2.1 failed it at 0.130126953); Acc32 0.143310547 still misses the 0.2 floor by 0.056689453. Versus controls, BPB misses by 2.018191410 (limit 2.828578410) and the previous locked limit 2.686014471 by 2.160755349; Acc16 vs controls misses by 0.187041016, Acc32 vs controls by 0.156462402.

G6 passes all 15 clauses: clean MSE 2.489175778e-17, random MSE 0.008895035 and central MSE 0.015978105 both below the fixed 0.018083 threshold, below clean+0.04, below 0.98 times the original nulls, and below the controls plus 0.01; zero flags, zero observed changes, modality replay 1. However the auxiliary residual qualification fails: random MSE 0.008895035 versus mean-ties null 0.008894840 (the model no longer beats even the mean-ties null; 2 percent cutoff 0.008716943). Central MSE 0.015978105 is marginally better than its mean-ties null 0.015979329 but far from any 2 percent margin. The learned visual gain is 0.000178270.

## G5 | Independent endpoint replay

| Arm | Easy depth | Hard depth | Easy at 2 | Early | Cert easy at 2 | Cert early | Cert acc | Flips | Bound violations | Speedup | Adaptive CE | Reverse CE |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Final_95 (v2.2) | 3.000000 | 5.867188 | 95 | 579 | 95 | 579 | 0.282383 | 0 | 0 | 1.015867 | 4.75497244 | 4.75620887 |
| Final_95 (v2.1) | 3.173828 | 5.986328 | 10 | 519 | 10 | 519 | 0.166426 | 0 | 0 | 0.999114 | 5.08474604 | 5.08825812 |

Counts refer to 512 easy and 512 hard windows. v2.2 improves every certificate coverage metric: scan savings now pass (0.261068 >= 0.25, v2.1 failed at 0.236654), certified easy at scan 2 now passes (95 >= 64, v2.1 had 10), easy depth 3.0, early 579 with certified fraction 1.0, zero flips and zero bound violations. The remaining G5 failures are exact: easy scan 2 count 95 against 128 required (short 33), certified accuracy 0.282383 against 0.5 (short 0.217617), speed ratio 1.015867 against 1.1 (short 0.084133, improved from 0.999114 but still no measurable 1.10x win), and adaptive CE 4.75497244 against reverse CE minus 0.005 = 4.75120887 (advantage 0.001236433, short 0.003763567 of the 0.005 required). Equal-scan checks hold: total_scans 4540 = 4540, adaptive dense flops 20258488320 equal, adaptive solve flops 1294008960 equal. Per-panel accuracy losses are 0 and CE increases are at most 0.000114458, all within limits.

## Audit findings and deviations from the v2.1 receipt schema

- All input hashes, artifact hashes (restricted to the stage directory), the binary binding, the self-test binding and `build_final.sha256` verify exactly for all three arms and the self-test. Arm checks: Final_95 17/17, AR_final 14/14, MDLM_final 14/14, all pass; native W4 parity fixtures 16/16 per arm; params 98,688 and payload 56,832 per arm; train wall times inside the 29-30 s budget.
- Control provenance: the v2.2 AR_final training weights (9783f3bfd6f63be4fbfb1ca402a4c7274d4b8c49763fd47830e7d28ec7f96e4e, 780 updates) and every panel metric are bit-identical to the v2.1 preliminary AR arm (`stage3b_v21_pilot/AR.json`), differing only in timing fields; they differ from the v2.1 AR_final arm (0fd2775902a4..., 754 updates). The v2.2 MDLM_final weights (1ddae483f4d2...) differ from both v2.1 MDLM runs (4d618421e587..., e722267a234a...). Within-pilot control still holds because all three v2.2 arms used the same binary, manifest, seed and cap.
- No `build_final.log` was retained for v2.2 (only `build_final.sha256`), so a warning-free compilation could not be re-verified from artifacts in this audit; the binary hash matches the recorded build hash and the self-test input binding.
- Schema deviations, all documented: `preliminary_binary_sha256` is null because no separate preliminary v2.2 binary was retained (the project binary `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` is byte-identical to the final, 57191f7c...); `diagnostics` is empty (no v2.2 diagnostics runs); `candidate_gates` contains only Final_95 (no .99 or ablation candidates were run); `optimizer_train_choice` is Final_95 (single recipe); `arms` contains the three executed arms.
- This audit added `verify_v22.py` to `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` (mirroring `verify_v21.py`); it recomputes every gate from the arm receipts, verifies all hashes and budgets, and is hashed in the aggregate `sources`. No C++ source was modified.

## Verdict and next peel

NO_GO_WITH_NEXT_PEEL. G1, G3 and G6 pass; G2, G4 and G5 fail, and the residual qualification fails. Exact remaining bottlenecks:

- G2: validation BPB 4.846769820 misses the controls limit 2.828578410 by 2.018191410 and the previous locked limit 2.686014471 by 2.160755349; Acc32 0.143310547 misses the 0.2 floor by 0.056689453; Acc16 vs controls misses by 0.187041016 and Acc32 vs controls by 0.156462402. BPB regressed 0.095261335 versus v2.1 despite fixes #1-#3, while train suffix BPB improved 0.036431144, so the gap is an optimization/generalization failure at 30 s, not a representation win.
- G4: W4 KL 0.005752846 exceeds the fixed strict 0.004727 cutoff by 0.001025846 (22.3x the v2.1 KL of 0.000258366), although the W4-FP32 BPB delta tightened to +0.000314822. The new zero-initialized gate scalar and the new prior init interact badly with the QAT/KL objective at this budget.
- G5: speed ratio 1.015867 against 1.1 (short 0.084133), certified accuracy 0.282383 against 0.5 (short 0.217617), easy scan-2 count 95 against 128 (short 33), adaptive CE advantage 0.001236433 against 0.005 (short 0.003763567). Certificate coverage itself improved substantially (certified scan-2 95 versus 10, scan savings now passing).
- G6 auxiliary: random MSE 0.008895035 does not beat the mean-ties null 0.008894840 by 2 percent; the learned visual gain is 0.000178270.

Next minimal peel: the text readout channel. Re-initialize or constrain the residual gate (the v2.1 fixed 0.75 temperature passed G4 with KL 0.000258366) and re-check the KL before any further G5 work; require validation BPB at or below the v2.1 level 4.751508485 and KL below 0.004727 on a repeat of the same three-arm 30 s pilot. G5 additionally needs certified accuracy at or above 0.5 and the 1.10x measured speed ratio. The 220-second locked run stays withheld until G2 and G5 pass on a fresh selection.

## Exact primary clauses

| Gate | Clause | Value | Op | Limit | Result |
|---|---|---:|---|---:|---|
| G1 | input sites/s | 27461.31216 | >= | 2000 | PASS |
| G1 | rate / faster control | 1.038654276 | >= | 0.2 | PASS |
| G1 | updates | 810 | >= | 256 | PASS |
| G1 | overhead / F | 0.02754819575 | < | 0.15 | PASS |
| G1 | overhead ms | 0.9028362605 | < | 1.97 | PASS |
| G1 | v2.2 rate / AR | 1.038654276 | > | 1 | PASS |
| G2 | BPB vs controls | 4.84676982 | <= | 2.82857841 | FAIL |
| G2 | BPB vs previous locked limit | 4.84676982 | <= | 2.686014471 | FAIL |
| G2 | BPB vs unigram | 4.84676982 | <= | 5.38118776 | PASS |
| G2 | 16 accuracy floor | 0.2397460938 | >= | 0.2 | PASS |
| G2 | 16 accuracy vs controls | 0.2397460938 | >= | 0.4267871094 | FAIL |
| G2 | 32 accuracy floor | 0.1433105469 | >= | 0.2 | FAIL |
| G2 | 32 accuracy vs controls | 0.1433105469 | >= | 0.2997729492 | FAIL |
| G2 | live distinct-2 | 0.9703125 | >= | 0.849375 | PASS |
| G2 | invalid UTF-8 | 0 | <= | 0.0825 | PASS |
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
| G3 | raw 16 erank | 36.37380401 | >= | 8 | PASS |
| G3 | raw 16 pr | 23.03909826 | >= | 8 | PASS |
| G3 | raw 16 correlation | 0.691190458 | <= | 0.995 | PASS |
| G3 | raw 16 peak/RMS | 1.72105233 | <= | 9.0001 | PASS |
| G3 | raw 16 max/median | 1.199996114 | <= | 9.0001 | PASS |
| G3 | raw 16 centered max/median | 1.26519804 | < | 20 | PASS |
| G3 | raw 32 erank | 46.32651452 | >= | 8 | PASS |
| G3 | raw 32 pr | 32.75774881 | >= | 8 | PASS |
| G3 | raw 32 correlation | 0.5433845022 | <= | 0.995 | PASS |
| G3 | raw 32 peak/RMS | 1.728522573 | <= | 9.0001 | PASS |
| G3 | raw 32 max/median | 1.281741161 | <= | 9.0001 | PASS |
| G3 | raw 32 centered max/median | 1.187107483 | < | 20 | PASS |
| G3 | max training activation ratio | 1.859925722 | <= | 9.0001 | PASS |
| G4 | payload bytes | 56832 | = | 56832 | PASS |
| G4 | native parity fixtures | 16 | = | 16 | PASS |
| G4 | KL fixed strict threshold | 0.005752846352 | < | 0.004727 | FAIL |
| G4 | KL vs controls | 0.005752846352 | <= | 0.006997363001 | PASS |
| G4 | KL absolute | 0.005752846352 | <= | 0.03 | PASS |
| G4 | positive BPB increase | 0.0003148217216 | <= | 0.05 | PASS |
| G4 | BPB increase vs controls | 0.0003148217216 | <= | 0.01 | PASS |
| G4 | v2.2 BPB increase | 0.0003148217216 | <= | 0.01 | PASS |
| G4 | 16 accuracy loss | -0.00244140625 | <= | 0.01 | PASS |
| G4 | 32 accuracy loss | -0.002075195312 | <= | 0.01 | PASS |
| G4 | live distinct-2 | 0.9666666667 | >= | 0.921796875 | PASS |
| G4 | live accuracy loss | 0.00341796875 | <= | 0.02 | PASS |
| G4 | unresolved | 0 | = | 0 | PASS |
| G5 | easy depth | 3 | <= | 3.6 | PASS |
| G5 | depth difference | 2.8671875 | >= | 0.5 | PASS |
| G5 | scan savings | 0.2610677083 | >= | 0.25 | PASS |
| G5 | easy scan 2 | 95 | >= | 128 | FAIL |
| G5 | early | 579 | > | 0 | PASS |
| G5 | certified fraction | 1 | >= | 0.5 | PASS |
| G5 | certified easy scan 2 | 95 | >= | 64 | PASS |
| G5 | certified accuracy | 0.2823834197 | >= | 0.5 | FAIL |
| G5 | certified flips | 0 | = | 0 | PASS |
| G5 | all flips | 0 | = | 0 | PASS |
| G5 | bound violations | 0 | = | 0 | PASS |
| G5 | site bound violations | 0 | = | 0 | PASS |
| G5 | speed ratio | 1.015867454 | >= | 1.1 | FAIL |
| G5 | 0 accuracy loss | 0 | <= | 0 | PASS |
| G5 | 0 CE increase | 0.000114234029 | <= | 0.05 | PASS |
| G5 | 0 early accuracy loss | 0 | <= | 0 | PASS |
| G5 | 0 early CE increase | 0.000114457579 | <= | 0.05 | PASS |
| G5 | 1 accuracy loss | 0 | <= | 0 | PASS |
| G5 | 1 CE increase | 7.482348443e-06 | <= | 0.05 | PASS |
| G5 | 1 early accuracy loss | 0 | <= | 0 | PASS |
| G5 | 1 early CE increase | 5.633768243e-05 | <= | 0.05 | PASS |
| G5 | equal total_scans | 4540 | = | 4540 | PASS |
| G5 | equal adaptive_dense_flops | 2.025848832e+10 | = | 2.025848832e+10 | PASS |
| G5 | equal adaptive_solve_flops | 1294008960 | = | 1294008960 | PASS |
| G5 | adaptive vs reverse CE | 4.754972438 | <= | 4.751208871 | FAIL |
| G6 | byte code errors | 0 | = | 0 | PASS |
| G6 | clean MSE | 2.489175778e-17 | <= | 1e-12 | PASS |
| G6 | random fixed MSE threshold | 0.008895034945 | < | 0.018083 | PASS |
| G6 | random MSE vs clean | 0.008895034945 | <= | 0.04 | PASS |
| G6 | random MSE vs original null | 0.008895034945 | <= | 0.01808290924 | PASS |
| G6 | random MSE vs controls | 0.008895034945 | <= | 0.02887160782 | PASS |
| G6 | random flags | 0 | = | 0 | PASS |
| G6 | random observed changes | 0 | = | 0 | PASS |
| G6 | central fixed MSE threshold | 0.01597810473 | < | 0.018083 | PASS |
| G6 | central MSE vs clean | 0.01597810473 | <= | 0.04 | PASS |
| G6 | central MSE vs original null | 0.01597810473 | <= | 0.02189587375 | PASS |
| G6 | central MSE vs controls | 0.01597810473 | <= | 0.03126284957 | PASS |
| G6 | central flags | 0 | = | 0 | PASS |
| G6 | central observed changes | 0 | = | 0 | PASS |
| G6 | modality replay | 1 | = | 1 | PASS |

## Reproducibility

- Guarded C++ self-test 68/68 passed (`self-test-final.json`, 0 errors), including the 11 new v22 checks; exact native/expanded W4 parity 16/16 per arm and `v22.w4.parity_16` = 16 in the self-test. 98,688 trainable scalars, 56,832 B packed (98,304 quantized plus 384 FP32), unchanged from v2.0 and v2.1. CPU AVX-512, C++20, -O3 -march=native -mavx512f -pthread -fopenmp -fno-fast-math -ffp-contract=off -Wall -Wextra.
- All binary invocations used the required guard with 10 GiB minimum memory and a 360-second timeout per `run_v22.sh`. All weight snapshots, packed payloads, logs, update ledgers and receipts are external to both project directories under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v22_pilot/`. WEIGHTS=0 verified: no `.f32` or `.w4` files under `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`.
- Final binary SHA-256 `57191f7c66d702909adf6bd60af386c8f9071f9bb78fd72b7b412b0ec29a0d73` (`tidepool_v22_final`; matches `build_final.sha256`, the self-test input binding and the project binary).
- Aggregate JSON SHA-256 `06b4ad8b659d0409fbc31cf051965490f718d6ba61ccc3f1eaa210bbff0e719c`, at `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v22_pilot/STAGE3B_TIDEPOOL_RECEIPT_S23901_V22_PILOT.json` (schema `lpi239.stage3b.tidepool.v22.pilot`, all v2.1 top-level keys present).
- Arm receipt SHA-256 values, full argv, input and artifact hashes, source hashes and every numerical clause are embedded in the aggregate. The verification script `verify_v22.py` (in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`, hashed in `sources`) reconstructs the aggregate from the arm receipts under all three interpreter modes (-I -B, -I -O -B, -I -B -W error).
- The workspace has no Git metadata, and no push was made.
