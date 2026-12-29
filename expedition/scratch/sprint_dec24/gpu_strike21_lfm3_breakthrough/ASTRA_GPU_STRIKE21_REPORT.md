# VERDICT: KEEP_M2_V2

Keep M2. GS_S1 at γ = 0.90 won selection and lowered KL on all four tests. It improved perplexity on three, but ARC-C rose by 0.000255760. That small change fails the strict per-split gate. M2+R reduced perplexity on every split and lost both selection comparisons to M2.

## Pre-test decision
LiquidAI/LFM3-1.7B at `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. The [protocol](deliverable/PROTOCOL.md) used 48 fit, eight hyper-validation and eight selection windows of 256 targets. [Freeze](deliverable/results/freeze.sha256) SHA-256 `42f2f696cae811a4d6d4d227cc84197a2164a2caf4589b0977de388f99b9ef52` preceded test access. The full Jacobi replay reproduced M2's slot hash and all 153 grid choices.

Rows 56–63 selected BEST_21 = GS_S1 at γ = 0.90 by both KL and KL + 0.05 NLL among the zero-byte arms. The readout exception was ineligible under its separate comparison with M2. No candidate was substituted after testing. All four-value sequences follow Wiki 2K, Wiki 16K, GSM8K and ARC-C.

| Arm | Hyper KL | Selection KL | KL + 0.05 NLL | Scale L2 | R in split order |
| --- | ---: | ---: | ---: | ---: | ---: |
| A | 0.107976107385 | 0.096903129094 | 0.238999409524 | 0.0000000 | undefined |
| v1 | 0.080874793470 | 0.076828979780 | 0.216517210537 | 3.5692922 | 4.86564 / 4.51300 / 5.39093 / 5.68072 |
| S1 | 0.081922821666 | 0.077373352620 | 0.217607443183 | 3.5692922 | 5.24528 / 4.74657 / 5.37922 / 5.76515 |
| M2 | 0.078734503985 | 0.073424283496 | 0.213357119890 | 3.0361754 | 3.29764 / 3.25777 / 3.42404 / 3.52282 |
| M2+R | 0.078760050052 | 0.073766911657 | 0.213453423852 | 3.0361754 | 3.32096 / 3.25903 / 3.44007 / 3.53589 |
| GS γ1 | 0.079116589718 | 0.073659573918 | 0.213650278786 | 2.9899240 | 3.20490 / 3.20643 / 3.41298 / 3.40203 |
| GS_S1 γ.9 | 0.078448743115 | 0.073192384527 | 0.213149738579 | 2.9784064 | 3.19937 / 3.18050 / 3.28600 / 3.38752 |
| M2_damp | 0.078238201727 | 0.073465924314 | 0.213397069315 | 3.0120871 | 3.24132 / 3.25214 / 3.37094 / 3.44833 |
| M3 γ1 | 0.079032801820 | 0.073635690849 | 0.213602709646 | 3.0388137 | 3.29209 / 3.24594 / 3.30095 / 3.46670 |
| M3_damp | 0.079140003873 | 0.073886995238 | 0.213895110647 | 3.0384776 | 3.31221 / 3.25004 / 3.35878 / 3.42778 |
| LUT_fixed | 0.078569181194 | 0.073488818817 | 0.213493628710 | 2.9856291 | 3.24666 / 3.22066 / 3.36438 / 3.41061 |
| LUT_global | 0.078516523459 | 0.073397998599 | 0.213414418907 | 2.9834780 | 3.21752 / 3.16326 / 3.39577 / 3.36661 |
| LUT_per_proj | 0.078038205557 | 0.073142422490 | 0.213054648435 | 2.9848536 | 3.17053 / 3.17092 / 3.31680 / 3.33624 |

R divides the reflected KL increase by the absolute fitted change from A. The [layer file](deliverable/results/drift.json) covers all arms and nulls. Scale L2 above is the norm of all 22,910,464 scale changes. The [audit](deliverable/results/audit.json) also gives η_naive = 2(R−1)/(R+1). Neither statistic establishes convergence.

## Matched comparisons
Signed KL differences use unrounded scores. Positive values favour the right-hand arm.

| Contrast | Hyper | Selection | Wiki 2K | Wiki 16K | GSM8K | ARC-C |
|---|---:|---:|---:|---:|---:|---:|
| GS γ1 − M2 | +0.000382085734 | +0.000235290422 | -0.000366041881 | -0.000035479874 | +0.000251332622 | -0.000079457157 |
| GS_S1 γ.9 − M2 | -0.000285760869 | -0.000231898970 | -0.000433353428 | -0.000487533459 | -0.000289071708 | -0.000422035595 |
| GS_S1 γ.9 − M2_damp | +0.000210541388 | -0.000273539787 | +0.000256599452 | -0.000119438473 | -0.000040747248 | +0.000016780243 |
| M2_damp − M2 | -0.000496302258 | +0.000041640818 | -0.000689952880 | -0.000368094986 | -0.000248324461 | -0.000438815838 |
| M3_damp − M2 | +0.000405499888 | +0.000462711742 | -0.000011674914 | -0.000045766964 | -0.000284296432 | -0.000403978501 |
| M2+R − M2 | +0.000025546068 | +0.000342628161 | +0.000248803609 | +0.000011878810 | +0.000072326901 | +0.000064891572 |
| LUT_global − LUT_fixed | -0.000052657735 | -0.000090820219 | -0.000324264066 | -0.000214092421 | -0.000066078788 | +0.000081137425 |
| LUT_per_proj − LUT_fixed | -0.000530975637 | -0.000346396328 | -0.000582150568 | -0.000124908081 | -0.000329387855 | -0.000264065640 |

**Order.** Both methods started at S1 and used local BF16 weights on student inputs. At the full step, Jacobi won hyper-validation and selection. Gauss-Seidel then won three test splits and lost GSM8K. At 0.90, Gauss-Seidel won selection and two test splits against equally damped Jacobi. Neither order consistently won. Full-step GS changed the chosen penalty only for layer 19 feed_forward.w2, from index 3 to 6, under the same 12-point rule. Its drift was smaller in 22/24 layers. At γ = 0.90 all 153 choices agreed. Full GS won 31/56 windows over M2. Damped GS won 27/56 over damped Jacobi. This is evidence from one model and split.

**Damping.** At γ = 1 / 0.8 / 0.9, hyper KL was 0.078734503985 / 0.078321109423 / 0.078238201727 for pass two and 0.079032801820 / 0.079159348159 / 0.079140003873 for pass three from M2. Pass three chose zero gain on 127/153 projections. Both damped arms chose 0.90. Only pass two improved hyper KL. Both damped passes later beat M2 on KL and PPL across all four splits, but neither beat M2 on selection.

**Readout.** Of 27 hinge proposals, γ = 0.0, step = 1.5 and penalty = 0.02 changed 2046 BF16 norm entries. M2+R beat M2 on PPL in 4/4 and reached v1 in 3/4. It retained 99.29798 / 99.96131 / 99.53397 / 99.63031% of M2's KL reduction from A, 99.84688% pooled by target. The registered gates use 99% on each split and 99.3% pooled. Wiki 2K alone fell just below 99.3% before rounding. The PPL gap persisted on GSM8K. Refitting the norm alone therefore explains much of the gap but does not close it everywhere.

**Centroids.** The starting point was GS_S1 at γ = 0.90. At λ = 0.01 / 1 the shared table scored 0.078591797742 / 0.078516523459 and the individual tables 0.078038205557 / 0.078627969061 on hyper-validation. Chosen λ values were 1.0 and 0.01. They changed 14/16 and 2220/2448 entries.

The [extra control](deliverable/ABLATION.md) repeats the scale step with unchanged levels. On common student inputs, hyper-validation projection SSE fell by 0.00218% and 0.06675% relative to that control. Individual tables beat the unchanged table on all four splits and 37/56 windows. They beat M2 on KL and perplexity across all four splits. The gains over M2 were 0.623, 0.431, 0.352 and 0.736 percentage points of A's KL. Both Wiki gains fell below the two-point target. The shared table lost to the unchanged table on ARC-C.

Shared levels replace the 16 FP16 constants in lut4.py. The table is nonpersistent, so the checkpoint adds 0 B. Individual levels need 153 × 32 = 4,896 B (4.78125 KiB, 0.00037544%) as a raw sidecar. No arm adds inference operations.

## Test results
A, v1 and M2 reproduced the pinned KL values with maximum absolute error 0. No token 8-gram or decoded 64-character span overlapped calibration. Wiki 16K uses 32 × 512 targets. The others use 8 × 256 each. Wins are strict lower KL out of 56. GSM/ARC count exact greedy 16-token matches out of eight. PPL and R use column order.

| Arm | Wiki 2K KL | Wiki 16K KL | GSM8K KL | ARC-C KL | Reference PPL in split order | Wins A/v1/M2 | GSM/ARC |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 0.1293762389 | 0.1128894667 | 0.0769087441 | 0.0806851157 | 39.839988 / 22.362165 / 6.061445 / 12.681437 | 0/1/0 | 0/1 |
| v1 | 0.1011880971 | 0.0868906742 | 0.0648313784 | 0.0679980908 | 37.934580 / 21.349332 / 5.899178 / 12.288572 | 55/0/5 | 0/1 |
| S1 | 0.1032282404 | 0.0881700182 | 0.0648050779 | 0.0681838895 | 38.494259 / 21.560889 / 5.945422 / 12.420725 | 55/9/3 | 0/1 |
| M2 | 0.0939350288 | 0.0821839656 | 0.0613889358 | 0.0631319155 | 38.172944 / 21.361164 / 5.946562 / 12.332413 | 56/51/0 | 0/1 |
| M2+R | 0.0941838324 | 0.0821958445 | 0.0614612627 | 0.0631968071 | 37.872539 / 21.274316 / 5.920159 / 12.269227 | 56/53/26 | 1/1 |
| GS γ1 | 0.0935689869 | 0.0821484858 | 0.0616402684 | 0.0630524584 | 38.098850 / 21.360111 / 5.939128 / 12.313542 | 56/52/31 | 1/1 |
| GS_S1 γ.9 | 0.0935016754 | 0.0816964322 | 0.0610998641 | 0.0627098799 | 38.095981 / 21.348726 / 5.946283 / 12.332669 | 56/55/35 | 1/1 |
| M2_damp | 0.0932450759 | 0.0818158707 | 0.0611406114 | 0.0626930997 | 38.100902 / 21.355300 / 5.942250 / 12.307100 | 56/53/38 | 1/1 |
| M3 γ1 | 0.0939152698 | 0.0820936141 | 0.0608630079 | 0.0628505982 | 38.125256 / 21.349886 / 5.932307 / 12.309335 | 56/53/37 | 1/1 |
| M3_damp | 0.0939233539 | 0.0821381987 | 0.0611046394 | 0.0627279370 | 38.146370 / 21.343854 / 5.933715 / 12.315350 | 56/53/33 | 1/1 |
| LUT_fixed | 0.0937115767 | 0.0818219721 | 0.0614476304 | 0.0628018659 | 38.138345 / 21.353951 / 5.937709 / 12.308692 | 56/54/34 | 1/1 |
| LUT_global | 0.0933873126 | 0.0816078797 | 0.0613815516 | 0.0628830033 | 38.123256 / 21.350595 / 5.949415 / 12.311606 | 56/54/40 | 1/1 |
| LUT_per_proj | 0.0931294261 | 0.0816970640 | 0.0611182425 | 0.0625378002 | 38.033090 / 21.347445 / 5.939995 / 12.311305 | 56/54/43 | 1/1 |
| N_v1 | 0.2665297053 | 0.2302219406 | 0.1420170208 | 0.1527565235 | 45.330626 / 25.013626 / 6.377539 / 13.597591 | 0/0/0 | 0/0 |
| N_S1 | 0.2665297053 | 0.2302219406 | 0.1420170208 | 0.1527565235 | 45.330626 / 25.013626 / 6.377539 / 13.597591 | 0/0/0 | 0/0 |
| N_M2 | 0.2462486999 | 0.2129208737 | 0.1300492153 | 0.1425217988 | 44.910579 / 24.820626 / 6.337797 / 13.547250 | 0/0/0 | 0/0 |
| N_M2+R | 0.2462486999 | 0.2129208737 | 0.1300492153 | 0.1425217988 | 44.910579 / 24.820626 / 6.337797 / 13.547250 | 0/0/0 | 0/0 |
| N_GS γ1 | 0.2441348988 | 0.2114583009 | 0.1290197873 | 0.1406719654 | 44.744984 / 24.776022 / 6.326851 / 13.535469 | 0/0/0 | 0/0 |
| N_GS_S1 γ.9 | 0.2441521052 | 0.2120988642 | 0.1288566940 | 0.1415765730 | 44.621221 / 24.771824 / 6.315910 / 13.534474 | 0/0/0 | 0/0 |
| N_M2_damp | 0.2464887683 | 0.2139450325 | 0.1300622092 | 0.1427274498 | 44.783952 / 24.818891 / 6.325974 / 13.521490 | 0/0/0 | 0/0 |
| N_M3 γ1 | 0.2461169751 | 0.2128508284 | 0.1298748571 | 0.1425120615 | 44.836172 / 24.827880 / 6.337947 / 13.573684 | 0/0/0 | 0/0 |
| N_M3_damp | 0.2468037662 | 0.2128324390 | 0.1299913295 | 0.1422384198 | 44.873684 / 24.821569 / 6.330080 / 13.542102 | 0/0/0 | 0/0 |
| N_LUT_fixed | 0.2451674470 | 0.2129471885 | 0.1289257680 | 0.1416779848 | 44.773390 / 24.819156 / 6.329732 / 13.542927 | 0/0/0 | 0/0 |
| N_LUT_global | 0.2451711800 | 0.2118413813 | 0.1296354687 | 0.1406178988 | 44.737222 / 24.789031 / 6.327741 / 13.470450 | 0/0/0 | 0/0 |
| N_LUT_per_proj | 0.2442979936 | 0.2117981291 | 0.1292827201 | 0.1412288252 | 44.806176 / 24.785243 / 6.326549 / 13.504890 | 0/0/0 | 0/0 |

Nulls reflect every scale and changed codebook entry exactly about A. The norm stays at A, so N_M2+R equals N_M2 and N_v1 equals N_S1. This checks the scale direction alone for readout arms. All reflected controls combined recorded 0 wins against A. BEST and N_BEST were evaluated again and matched their frozen arms.

## Decision and integrity
The frozen GS arm gained 5.941139 / 4.601175 / 4.851873 / 6.554134 points over v1. It cleared the 3.5 / 3.5 / 3 / 3 point gates and the 54 and 48 win thresholds against A and v1. Its PPL differences from M2 were -0.076962809 / -0.012437738 / -0.000278975 / +0.000255760. LUT_global also beat M2 on selection and all four test KLs, but its GSM8K PPL rose by 0.002852344. Neither qualified for release. No cold reload, decode trials or v3 staging followed. See the [decision record](deliverable/results/decision.json).

All 9 GPU stages released every live tensor and left at most 2 MiB after exit. CPU tests passed normally, with optimisation and with warnings as errors. Strict README checks returned zero failures and zero warnings. No host paths, internal IDs, weights or bytecode in the [deliverable](deliverable/README.md).

Deliverable SHA256SUMS SHA-256 `8a4f54262b51b8ba131948b42e68d744b00a57c78add84d3f6a5981be789acd4`.
No upload. The v2 directory was untouched.
