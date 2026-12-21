# LPI-239 | Tidepool v2.0 controlled pilot

**NO-GO for the locked 220 s per arm benchmark.** P4 failed G2, G4, G5, G6 at the diagnostic wall snapshot. The pilot used one seed and one sequential run per configuration. The decision below uses the numerical wall checks only. Full Stage 3 requires equal compute, longer charged clocks, frozen selection and the remaining contract evidence.

## P4 decision

| Gate | Pilot | Passed | Tested | Failed checks |
|---|---|---|---|---|
| G1 | PASS | 5 | 5 | None |
| G2 | FAIL | 5 | 9 | BPB vs control, 16 accuracy vs control, 32 accuracy vs control, invalid UTF-8 |
| G3 | PASS | 25 | 25 | None |
| G4 | FAIL | 9 | 10 | KL vs control |
| G5 | FAIL | 19 | 24 | depth difference, scan2_easy, certified_fraction, certified_scan2_easy, adaptive vs reverse CE |
| G6 | FAIL | 7 | 8 | MSE vs null |

P4 measured 26552.45 input sites/s, 2.399% overhead, 4.878689 conditional BPB and 30.0659% 16-hole accuracy. AR measured 2.436014 BPB. The best observed P2 BPB was 4.821881 (P2_1_99_only). P3 and P4 used the preselected 1×, 0.95, CE-only setting throughout. The observed P2 minimum is descriptive.

P4 trailed AR by 2.442674 BPB and improved on MDLM by 0.622352 BPB. Its 16-hole and 32-hole accuracies passed the absolute floors but missed the AR-relative thresholds. Live invalid UTF-8 reached 61.72%. G4 failed only the relative KL test. P4 measured 0.00735583 nats, above MDLM plus 0.003 (0.00472734). Native W4 arithmetic parity was exact.

Only 59 of 1024 early windows were certified, versus a minimum of 512. The sharp rule changed coverage from 31 to 59 on the same weights. Easy and hard mean depth differed by only 0.01367 scans. The anchor reduced random MSE relative to P3 fixed but still missed the nearest baseline by 0.0142166. Zero observed drift and zero certified flips are separate safety checks.

Keep the fast path and signed lift for further diagnostic runs. Before allocating 220 seconds per arm, prioritize conditional byte quality, scan-2 coverage and a residual that improves on nearest-only interpolation. Compare the residual against a zero residual on identical masks and freeze all choices on training-only data before a new locked comparison.

## What changed and how to read the rows

- P0 runs with all upgrades off. Fast isolates G1. P1 adds the broadcast scaling and signed lift in both encoders and all six shared scans. Minimum effective rank rose from 1.86902 to 11.60990. P1 still missed the participation floor at 6.23944.
- P2 adds complementary supervision. IDs give multiplier, beta2 hundredths and loss. The cos rows use CE plus 0.25 cosine. The only rows use CE. The original hidden set and its complement each contribute their hidden fraction to the canvas loss. Each site is a target exactly once. The fully masked text canvas has no second pass. This costs 15 forward/backward canvases per wave instead of eight. The original partial-noise schedule remains in place. Text exposure and the number of distinct input sites per wave remain unchanged.
- P3 changes byte encoding and readout to the two signed Walsh bases. P3_gain alone uses 16 times the squashed final proposal norm, with its gradient. The fixed and gain BPBs are 5.080270 and 5.128389. A zero proposal permits uniform logits. The 16 bound applies to the state at fixed gain. No positive future gain is guaranteed, so early confidence certificates fail closed.
- P4 uses --v2 --ce-only, including fixed gain, per-site certification and the anchor. A frozen P4 replay disables only the new certificate. The anchor uses minimum raster index for Manhattan ties. The bounded residual is (circle cosine minus nearest value) / 8, followed by clipping after addition to the nearest value. Its initial residual is zero up to FP32 rounding. The gain of 1/8 was an implementation choice. P3 to P4 changes both the anchor and certificate cost. Wall comparisons also change update count.
- AR and MDLM retain the v1.1 selected 4× and 0.999 AdamW settings. Same audited R3 input hashes, seed 23901, four OpenMP workers pinned to physical cores 0 through 3. Every executable ran through host_resource_guard.py with 12 GiB minimum memory and a 600 s timeout. The compiled model and benchmark use C++20, OpenMP, pthreads and AVX-512. GCC 16.2.1 used -O3 -march=native -mavx512f -fno-fast-math -ffp-contract=off -Wall -Wextra. No build warnings.

## G1 | Charged training

Each row uses the last complete update within 30 s, including update diagnostics, batching and sparse snapshot work. After an overrun the last in-budget weights are restored by deterministic replay. Receipt output, CSV formatting and evaluation are outside the clock. F excludes the union of repack intervals. O, R and P are optimizer, reduction and repack. Times are mean ms per update. Input counts each original canvas once. Processed includes complementary passes. The ledger's FLOPs and logical traffic are estimates, with incomplete charging of new operations. No compute match or hardware-counter claim follows.

| Arm | Updates | Waves | Seconds | Input/s | Processed/s | F | O | R | P | O+R+P | Overhead/F |
|---|---|---|---|---|---|---|---|---|---|---|---|
| P0 | 1316 | 2620 | 29.980302472 | 44744.04 | 44744.04 | 14.47968 | 2.03259 | 0.20738 | 2.65326 | 4.89323 | 33.7938% |
| Fast | 1620 | 3228 | 29.997846122 | 55095.16 | 55095.16 | 14.47011 | 0.56446 | 0.08231 | 0.04993 | 0.69669 | 4.8147% |
| P1 | 1582 | 3152 | 29.982734952 | 53825.11 | 53825.11 | 15.11077 | 0.56666 | 0.09956 | 0.05093 | 0.71714 | 4.7459% |
| P2_1_95_cos | 895 | 1778 | 29.981833728 | 30362.92 | 56930.47 | 29.27610 | 0.55710 | 0.06600 | 0.04910 | 0.67220 | 2.2961% |
| P2_1_95_only | 866 | 1720 | 29.966710523 | 29387.28 | 55101.14 | 30.27011 | 0.56852 | 0.14375 | 0.05505 | 0.76732 | 2.5349% |
| P2_1_99_cos | 874 | 1736 | 29.993402962 | 29634.25 | 55564.22 | 30.00045 | 0.55888 | 0.12074 | 0.05383 | 0.73344 | 2.4448% |
| P2_1_99_only | 913 | 1814 | 29.981064543 | 30978.49 | 58084.66 | 28.68734 | 0.54437 | 0.05782 | 0.04761 | 0.64980 | 2.2651% |
| P2_2_95_cos | 845 | 1678 | 29.999576302 | 28638.27 | 53696.76 | 30.90748 | 0.57748 | 0.19545 | 0.06271 | 0.83565 | 2.7037% |
| P2_2_95_only | 888 | 1764 | 29.974089563 | 30131.62 | 56496.80 | 29.41193 | 0.55783 | 0.08142 | 0.05078 | 0.69004 | 2.3461% |
| P2_2_99_cos | 891 | 1770 | 29.981203423 | 30226.94 | 56675.51 | 29.37469 | 0.55094 | 0.07000 | 0.04792 | 0.66886 | 2.2770% |
| P2_2_99_only | 814 | 1616 | 29.984608138 | 27593.89 | 51738.55 | 32.18899 | 0.58720 | 0.13598 | 0.05528 | 0.77845 | 2.4184% |
| P3_fixed | 852 | 1692 | 29.998384289 | 28878.36 | 54146.92 | 30.81198 | 0.58764 | 0.14860 | 0.05729 | 0.79353 | 2.5754% |
| P3_gain | 845 | 1678 | 29.990528739 | 28646.91 | 53712.96 | 31.00362 | 0.58717 | 0.15472 | 0.06049 | 0.80238 | 2.5880% |
| P4 | 783 | 1554 | 29.965149535 | 26552.45 | 49785.84 | 33.99221 | 0.56267 | 0.19353 | 0.05939 | 0.81560 | 2.3994% |
| AR | 770 | 1538 | 29.998265663 | 26250.05 | 26250.05 | 12.36132 | 3.13790 | 0.15314 | 0.99473 | 4.28577 | 34.6708% |
| MDLM | 648 | 1284 | 29.961438161 | 21941.80 | 21941.80 | 12.10456 | 3.04947 | 0.17215 | 1.17965 | 4.40127 | 36.3604% |

The engineering control preserves losses, rank, activation ratios and exposures for all 1316 common updates. Independent fast replay matched the P0 and Fast wall weight and stream hashes at their respective updates and the published v1.1 compute snapshot at update 2385. Fast uses one additional packed transpose view per gradient call, shared by all examples and scans. The optimizer applies AVX-512 two-sided pair products, tangent projections and retractions with scalar ordered reductions and inverse-root residual checks. The eight gradient lanes still accumulate in ascending order.

| Arm | Text targets | Image targets | Input sites | Processed sites |
|---|---|---|---|---|
| P0 | 589500 | 62880 | 1341440 | 1341440 |
| Fast | 726300 | 77472 | 1652736 | 1652736 |
| P1 | 709200 | 75648 | 1613824 | 1613824 |
| P2_1_95_cos | 796544 | 113792 | 910336 | 1706880 |
| P2_1_95_only | 770560 | 110080 | 880640 | 1651200 |
| P2_1_99_cos | 777728 | 111104 | 888832 | 1666560 |
| P2_1_99_only | 812672 | 116096 | 928768 | 1741440 |
| P2_2_95_cos | 751744 | 107392 | 859136 | 1610880 |
| P2_2_95_only | 790272 | 112896 | 903168 | 1693440 |
| P2_2_99_cos | 792960 | 113280 | 906240 | 1699200 |
| P2_2_99_only | 723968 | 103424 | 827392 | 1551360 |
| P3_fixed | 758016 | 108288 | 866304 | 1624320 |
| P3_gain | 751744 | 107392 | 859136 | 1610880 |
| P4 | 696192 | 99456 | 795648 | 1491840 |
| AR | 689024 | 98432 | 787456 | 787456 |
| MDLM | 288900 | 30816 | 657408 | 657408 |

## G2 and G6 | Held-out wall metrics

Conditional BPB covers 128 windows times eight teacher-forced suffix bytes. The unigram is 5.48118776 BPB. CE is bits per hidden byte. Both hole panels use 512 windows. AR fills causally. Masked models see available context. Live scores cover 128 suffix samples. Visual metrics pool 4096 hidden pixels per mask type from 256 patches.

| Arm | BPB | CE16 | Acc16 | CE32 | Acc32 | Distinct-2 | Invalid UTF-8 | Random MSE | Central MSE |
|---|---|---|---|---|---|---|---|---|---|
| P0 | 5.27736748 | 4.91229973 | 0.20678711 | 5.32635743 | 0.12817383 | 0.99218750 | 0.51562500 | 0.03164318 | 0.10242194 |
| Fast | 5.44843125 | 5.05929169 | 0.19104004 | 5.45781821 | 0.12927246 | 0.99635417 | 0.52343750 | 0.05236396 | 0.09829511 |
| P1 | 5.65920139 | 5.26355639 | 0.16625977 | 5.55396560 | 0.10046387 | 0.99322917 | 0.51562500 | 0.03874601 | 0.10231269 |
| P2_1_95_cos | 5.06372482 | 4.44587967 | 0.29943848 | 4.94444184 | 0.20312500 | 0.99270833 | 0.50000000 | 0.02814909 | 0.05450546 |
| P2_1_95_only | 5.11099621 | 4.68462831 | 0.24548340 | 5.16958995 | 0.16003418 | 0.99479167 | 0.46093750 | 0.05326013 | 0.06590376 |
| P2_1_99_cos | 4.95868409 | 4.48556703 | 0.27429199 | 5.04345063 | 0.16864014 | 0.99062500 | 0.48437500 | 0.02314856 | 0.08160077 |
| P2_1_99_only | 4.82188076 | 4.39918722 | 0.29553223 | 4.87806133 | 0.20922852 | 0.99479167 | 0.44531250 | 0.02449526 | 0.05788580 |
| P2_2_95_cos | 5.52600385 | 5.22015358 | 0.16052246 | 5.40384147 | 0.12164307 | 0.99479167 | 0.53125000 | 0.04587306 | 0.07531362 |
| P2_2_95_only | 5.41660037 | 5.15929030 | 0.16296387 | 5.42063891 | 0.11920166 | 0.99218750 | 0.53906250 | 0.03350231 | 0.12390971 |
| P2_2_99_cos | 5.61981833 | 5.13616624 | 0.17797852 | 5.39024077 | 0.12609863 | 0.99427083 | 0.53906250 | 0.04733713 | 0.08461655 |
| P2_2_99_only | 5.68571976 | 5.48030133 | 0.08825684 | 5.67075624 | 0.06860352 | 0.99166667 | 0.53125000 | 0.10494528 | 0.11102945 |
| P3_fixed | 5.08026978 | 4.53009536 | 0.31701660 | 5.00769306 | 0.22375488 | 0.99427083 | 0.69531250 | 0.07638134 | 0.20696859 |
| P3_gain | 5.12838929 | 4.59809734 | 0.31579590 | 5.05300119 | 0.22698975 | 0.99479167 | 0.81250000 | 0.06246945 | 0.17375724 |
| P4 | 4.87868870 | 4.52257564 | 0.30065918 | 5.02080579 | 0.21380615 | 0.99270833 | 0.61718750 | 0.03266856 | 0.03689022 |
| AR | 2.43601447 | 3.18909367 | 0.51611328 | 4.67917429 | 0.38629150 | 0.95781250 | 0.01562500 | 0.02353392 | 0.03438953 |
| MDLM | 5.50104103 | 5.28354765 | 0.04333496 | 5.27107741 | 0.04211426 | 0.98697917 | 0.09375000 | 0.02405529 | 0.02649762 |

Random nulls were 0.1175458435 (zero) and 0.0184519482 (nearest). The 0.98 cutoff was 0.0180829092. P4 changed MSE by +77.047% relative to nearest. The central nearest MSE was 0.0223427283. P4 random and central PSNR were 14.85870 and 14.33089 dB. Clean MSE was 2.48917578e-17. Flagged pixels and observed changes are counted in the clause table. Modality replay checks the FP32 weight hashes and conditional logits before and after image scoring.

### Wall differences

Each entry subtracts the first arm from the second. These are single-seed budget comparisons. The change in updates quantifies one source of confounding. No statistical significance is implied.

| From | To | BPB | CE16 | Acc16 | Random MSE | Updates |
|---|---|---|---|---|---|---|
| P0 | Fast | +0.1710638 | +0.1469920 | -0.0157471 | +0.0207208 | +304 |
| Fast | P1 | +0.2107701 | +0.2042647 | -0.0247803 | -0.0136180 | -38 |
| P1 | P2_1_95_cos | -0.5954766 | -0.8176767 | +0.1331787 | -0.0105969 | -687 |
| P2_1_95_cos | P2_1_95_only | +0.0472714 | +0.2387486 | -0.0539551 | +0.0251110 | -29 |
| P2_1_99_cos | P2_1_99_only | -0.1368033 | -0.0863798 | +0.0212402 | +0.0013467 | +39 |
| P2_2_95_cos | P2_2_95_only | -0.1094035 | -0.0608633 | +0.0024414 | -0.0123708 | +43 |
| P2_2_99_cos | P2_2_99_only | +0.0659014 | +0.3441351 | -0.0897217 | +0.0576082 | -77 |
| P2_1_95_only | P3_fixed | -0.0307264 | -0.1545329 | +0.0715332 | +0.0231212 | -14 |
| P3_fixed | P3_gain | +0.0481195 | +0.0680020 | -0.0012207 | -0.0139119 | -7 |
| P3_fixed | P4 | -0.2015811 | -0.0075197 | -0.0163574 | -0.0437128 | -69 |

## G3 | Pooled controller inputs

Each panel pools all 32,768 sites per layer. Minima and maxima are independent across layers. PR is the binding participation ratio. The pilot also checks effective rank at least 8, with over 20 as a stretch target. P0 and Fast share initialization. P1 and P2 share initial hidden features. P3 and P4 share the same text features at initialization.

| Init | Holes | Min erank | Min PR | Max abs corr | Peak/RMS | Max/median | Centered max/median |
|---|---|---|---|---|---|---|---|
| P0 | 16 | 10.41726599 | 2.83591872 | 0.78384699 | 2.08124131 | 1.44275312 | 1.27850315 |
| P0 | 32 | 11.45024944 | 2.99689644 | 0.77385108 | 2.12850474 | 1.41911509 | 1.25983239 |
| P1 | 16 | 44.86711787 | 35.74043566 | 0.39877200 | 1.54467607 | 1.32984528 | 1.32384935 |
| P1 | 32 | 46.50785292 | 37.82532102 | 0.40194740 | 1.56498826 | 1.32127724 | 1.27821737 |
| P4 | 16 | 44.20796544 | 33.52450073 | 0.43997993 | 1.56908258 | 1.31846274 | 1.24387692 |
| P4 | 32 | 46.25937455 | 36.64976659 | 0.36759759 | 1.58947262 | 1.32287680 | 1.21886889 |
| AR | 16 | 39.69489345 | 18.33084169 | 0.64843871 | 18.63690384 | 5.18688857 | 4.12690124 |
| AR | 32 | 23.17673603 | 9.76362364 | 0.77870833 | 19.73227044 | 6.59768779 | 6.25578230 |
| MDLM | 16 | 30.39717074 | 16.55385240 | 0.65578669 | 17.43229415 | 7.60835476 | 5.23010338 |
| MDLM | 32 | 20.49220017 | 11.23309524 | 0.68451317 | 17.08488894 | 10.79328263 | 7.34545601 |

| Wall, both panels | Min erank | Min PR | Max abs corr | Peak/RMS | Max/median | Centered max/median | Train max ratio |
|---|---|---|---|---|---|---|---|
| P0 | 1.86901851 | 1.24858782 | 0.99530802 | 7.36665815 | 1.98066428 | 2.67357275 | 8.30341927 |
| Fast | 1.81376967 | 1.22247873 | 0.99083123 | 7.82238908 | 2.38087015 | 9.61993218 | 8.37208648 |
| P1 | 11.60989739 | 6.23943851 | 0.93004280 | 1.91327023 | 1.66618369 | 3.53936881 | 2.12796980 |
| P2_1_95_cos | 17.82510584 | 8.60633452 | 0.84534343 | 2.00509004 | 1.59739390 | 1.76289621 | 2.02979087 |
| P2_1_95_only | 15.28520860 | 6.32236312 | 0.87280163 | 1.97355913 | 1.47546720 | 1.60673116 | 2.02980168 |
| P2_1_99_cos | 14.97006823 | 6.88225579 | 0.85045358 | 2.00889801 | 1.45363321 | 1.63845979 | 2.01725077 |
| P2_1_99_only | 15.99838857 | 7.50923598 | 0.86426632 | 1.95692535 | 1.38941046 | 1.77525513 | 1.97825795 |
| P2_2_95_cos | 8.53557070 | 3.69853074 | 0.96008906 | 1.91304314 | 1.54510390 | 2.53667116 | 2.18184149 |
| P2_2_95_only | 12.02824770 | 5.23433031 | 0.89073795 | 1.94877050 | 1.46981947 | 1.79616422 | 2.30379601 |
| P2_2_99_cos | 12.35232330 | 5.96595522 | 0.90139947 | 1.95878719 | 1.52949125 | 2.11268101 | 2.04667004 |
| P2_2_99_only | 12.59781004 | 5.76926405 | 0.88518556 | 1.89446180 | 1.46834241 | 2.31818951 | 2.24439347 |
| P3_fixed | 21.65163833 | 10.79641195 | 0.85498214 | 1.83402921 | 1.45043567 | 1.63142388 | 2.20917450 |
| P3_gain | 21.42352616 | 11.47796947 | 0.87408784 | 1.80026888 | 1.41101657 | 1.76588070 | 2.29879237 |
| P4 | 25.05856867 | 14.34831610 | 0.68133361 | 1.78747280 | 1.41009946 | 1.53891557 | 2.01565266 |
| AR | 4.40300190 | 2.01443209 | 0.96871037 | 55.77893252 | 14.61163341 | 10.80978879 | 133.12948291 |
| MDLM | 1.65049667 | 1.31184716 | 0.99826973 | 57.49908045 | 207.32683348 | 215.30467328 | 445.33203182 |

## G4 | Native W4 G32

All 16 wall models had 98,688 trainable scalars, 98,304 quantized and 384 preserved. Each packed payload contains 3,072 groups of 32 nibbles with FP16 scales plus 384 FP32 scalars, exactly 56,832 B. All scalar and SIMD expansions matched bitwise. Native and expanded losses also matched on eight mixed fixtures per model. Delta BPB is W4 minus FP32. Accuracy loss is FP32 minus W4. KL is FP32 to W4 in nats.

| Arm | W4 BPB | Delta BPB | KL | Acc16 loss | Acc32 loss | W4 distinct-2 | Live acc loss |
|---|---|---|---|---|---|---|---|
| P0 | 5.27052459 | -0.00684289 | 0.00350233 | -0.00134277 | -0.00457764 | 0.99166667 | 0.00244141 |
| Fast | 5.43542433 | -0.01300692 | 0.00226359 | 0.00122070 | 0.00183105 | 0.99583333 | 0.00000000 |
| P1 | 5.65410911 | -0.00509228 | 0.00257893 | 0.00146484 | -0.00146484 | 0.99427083 | 0.00048828 |
| P2_1_95_cos | 5.07670760 | 0.01298278 | 0.00714761 | 0.00561523 | 0.00537109 | 0.99218750 | 0.00000000 |
| P2_1_95_only | 5.09451563 | -0.01648057 | 0.00372983 | 0.00085449 | 0.00030518 | 0.99375000 | -0.00048828 |
| P2_1_99_cos | 4.98394452 | 0.02526043 | 0.00419310 | -0.00134277 | 0.00018311 | 0.98958333 | 0.00000000 |
| P2_1_99_only | 4.83372842 | 0.01184766 | 0.00617088 | -0.00036621 | -0.00250244 | 0.99583333 | 0.00048828 |
| P2_2_95_cos | 5.53222457 | 0.00622072 | 0.00196826 | 0.00219727 | 0.00457764 | 0.99583333 | 0.00048828 |
| P2_2_95_only | 5.42344225 | 0.00684188 | 0.00243290 | -0.00317383 | -0.00274658 | 0.99270833 | -0.00097656 |
| P2_2_99_cos | 5.61695599 | -0.00286234 | 0.00241481 | 0.00012207 | -0.00323486 | 0.99270833 | 0.00048828 |
| P2_2_99_only | 5.68097177 | -0.00474798 | 0.00191852 | 0.00036621 | 0.00091553 | 0.99062500 | 0.00146484 |
| P3_fixed | 5.11726416 | 0.03699438 | 0.00641325 | 0.00720215 | 0.00311279 | 0.99479167 | 0.00146484 |
| P3_gain | 5.11154626 | -0.01684303 | 0.01103894 | -0.00231934 | 0.00042725 | 0.99270833 | 0.00000000 |
| P4 | 4.87407517 | -0.00461354 | 0.00735583 | 0.00170898 | 0.00189209 | 0.99270833 | 0.00097656 |
| AR | 2.47339155 | 0.03737708 | 0.01949935 | 0.01367188 | 0.01263428 | 0.95625000 | 0.00048828 |
| MDLM | 5.48890700 | -0.01213403 | 0.00172734 | 0.00012207 | -0.00122070 | 0.98750000 | 0.00146484 |

## G5 | Endpoint replay

Each Tidepool row uses 512 easy and 512 hard windows. Early means exit before scan six. Coverage is certified early windows divided by early windows. Accuracy averages hidden accuracy over certified early windows. NA marks an empty denominator. Certified site counts include full-depth sites. Total flips compare exit and scan six across all 16,896 hidden sites. P4 legacy uses identical weights and inputs with the global 32 R rule. The original latch remains unchanged. The sharp rule checks all nonredundant competitors, rounds tie distances down and site tails up, and includes shell and FP margins. The fixed-gain pair constant is 16 times the codeword distance. For the bent frame, the four distinct values are 8 sqrt(7), 16 sqrt(2), 24 and 32. Beating both signs of another character makes the antipodal test redundant. The tail applies the site Q and adds 2^-18 at each remaining step, then includes the 1 + 2^-17 comparison margin.

| Arm | Easy depth | Hard depth | Easy at 2 | Early | Cert easy at 2 | Cert early | Coverage | Cert acc | Cert sites | Flips | Cert flips | Tail violations |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| P0 | 2.87304688 | 3.04101562 | 73 | 1024 | 0 | 4 | 0.00390625 | 1.00000000 | 4 | 419 | 0 | 0 |
| Fast | 2.83593750 | 3.01562500 | 85 | 1024 | 0 | 7 | 0.00683594 | 0.71428571 | 7 | 2585 | 0 | 0 |
| P1 | 3.00000000 | 3.00000000 | 0 | 1024 | 0 | 3 | 0.00292969 | 1.00000000 | 3 | 244 | 0 | 0 |
| P2_1_95_cos | 2.98828125 | 3.00000000 | 6 | 1024 | 0 | 30 | 0.02929688 | 0.86666667 | 30 | 881 | 0 | 0 |
| P2_1_95_only | 2.98437500 | 3.00000000 | 8 | 1024 | 0 | 10 | 0.00976562 | 0.70000000 | 10 | 1996 | 0 | 0 |
| P2_1_99_cos | 2.99023438 | 3.00000000 | 5 | 1024 | 0 | 19 | 0.01855469 | 0.78947368 | 19 | 351 | 0 | 0 |
| P2_1_99_only | 2.94726562 | 3.00000000 | 27 | 1024 | 0 | 36 | 0.03515625 | 0.77777778 | 36 | 2349 | 0 | 0 |
| P2_2_95_cos | 2.99609375 | 3.00000000 | 2 | 1024 | 0 | 0 | 0.00000000 | NA | 0 | 3012 | 0 | 0 |
| P2_2_95_only | 2.98632812 | 3.00000000 | 7 | 1024 | 0 | 12 | 0.01171875 | 0.25000000 | 12 | 673 | 0 | 0 |
| P2_2_99_cos | 2.99023438 | 3.00000000 | 5 | 1024 | 0 | 2 | 0.00195312 | 1.00000000 | 2 | 630 | 0 | 0 |
| P2_2_99_only | 3.00195312 | 3.00000000 | 0 | 1024 | 0 | 0 | 0.00000000 | NA | 0 | 506 | 0 | 0 |
| P3_fixed | 2.97460938 | 3.00195312 | 13 | 1024 | 0 | 34 | 0.03320312 | 0.97058824 | 34 | 1973 | 0 | 0 |
| P3_gain | 2.95507812 | 3.00000000 | 23 | 1024 | 0 | 0 | 0.00000000 | NA | 0 | 1374 | 0 | 0 |
| P4 | 2.98632812 | 3.00000000 | 7 | 1024 | 0 | 59 | 0.05761719 | 0.83050847 | 100 | 1943 | 0 | 0 |
| P4 legacy | 2.98632812 | 3.00000000 | 7 | 1024 | 0 | 31 | 0.03027344 | 0.87096774 | 31 | 1943 | 0 | 0 |

P4 full/adaptive median seconds were 0.500210/0.237917 over seven alternating pairs after warm-up. Speed ratio was 2.10246. Adaptive and reversed mean CE were 4.84615853 and 4.84311848 at 3065 scans each.

| Fixed depth | CE | Accuracy | Seconds |
|---|---|---|---|
| 2 | 4.86006577 | 0.23550415 | 0.19066188 |
| 3 | 4.84296694 | 0.24032593 | 0.23676769 |
| 4 | 4.84048443 | 0.24224854 | 0.31869950 |
| 5 | 4.84068423 | 0.24096680 | 0.44164339 |
| 6 | 4.84070676 | 0.24002075 | 0.49250521 |

## Build verification and provenance

The v2 test passed 36 checks. Additional scalar and SIMD suites passed 57 and 52. The eight-update unmodified-source fixture supplied golden gradient and weight hashes. Fast and default matched gradient, loss, weight and optimizer state every step. Each v2 finite-difference test checked 384 directions at two step sizes.

All 32,640 unordered pairs and all 256 round trips passed. Zero column sums and the exact Gram matrix 4 I establish raw and centered rank 64, condition number 1. Peak/RMS is 1, maximum off-diagonal inner product 1/8, minimum chord sqrt(7/4), and minimum correct-code gap 14 nats. The checks covered all 64 basis vectors and 1,024 random sphere inputs. FP64 batched logits matched direct dot products exactly. FP32 matched the same-order scalar transform exactly. Its maximum direct logit error was 9.42498446e-07. Maximum FP32 error against direct unit scores was 5.89061528e-08.

The FP32 16-site hot kernel took 538.1416 ns versus 6831.7598 ns for an explicit 1,024-gather RS comparator (12.70×). These are medians of seven 4,096-call loops on prearranged inputs. The original readout uses scalar coordinate loads. The comparator models a vectorized gather implementation. FWHT uses 768 butterfly operations plus 128 scalings and XOR sign changes. The production loss batches eight FP64 lanes and inference uses the scalar FP64 transform. This microbenchmark excludes transposition, CE and backward work.

- Binary SHA-256 `6e47c5a8cf506b47a3d854c19c90d1d8d730a407b9f0e2119be8ba551693404f`
- Pilot JSON SHA-256 `0fc81500ee8756b757ee659adbdc3e0bfe16c07d2700caeeeccfcd8317a5dfff`
- R3 manifest SHA-256 `b1b7a5b0ca2d14a1758ba03d1573d1621f7b2f59054f65a5709c5bae10b4653c`
- JSON and all linked checkpoints, update logs and traces reside in `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v20_pilot`. The aggregate file is `STAGE3B_TIDEPOOL_RECEIPT_S23901_V20_PILOT.json`. Source and launcher hashes, per-arm argv and exact metrics are embedded. The input audit verifies the frozen files and split. Upstream rights and provenance remain subject to the original dataset caveat.
- The workspace had no Git metadata. A no-index comparison against the saved public source replaces a repository diff. No new weight payloads were written in either project.

## P4 numerical clauses

Only wall and initialization evidence is graded here. Panel 0 is easy and panel 1 is hard for G5. Full precision is retained in JSON.

| Gate | Clause | Measured | Op | Limit | Result |
|---|---|---|---|---|---|
| G1 | input sites/s | 26552.4455 | >= | 2000 | PASS |
| G1 | rate / faster control | 1.011519773 | >= | 0.2 | PASS |
| G1 | steps | 783 | >= | 256 | PASS |
| G1 | overhead / F | 0.02399359064 | < | 0.15 | PASS |
| G1 | overhead ms | 0.8155952261 | < | 1.97 | PASS |
| G2 | BPB vs control | 4.878688703 | <= | 2.686014471 | FAIL |
| G2 | BPB vs unigram | 4.878688703 | <= | 5.38118776 | PASS |
| G2 | 16 accuracy floor | 0.3006591797 | >= | 0.2 | PASS |
| G2 | 16 accuracy vs control | 0.3006591797 | >= | 0.4861132812 | FAIL |
| G2 | 32 accuracy floor | 0.2138061523 | >= | 0.2 | PASS |
| G2 | 32 accuracy vs control | 0.2138061523 | >= | 0.3562915039 | FAIL |
| G2 | live distinct-2 | 0.9927083333 | >= | 0.86203125 | PASS |
| G2 | invalid UTF-8 | 0.6171875 | <= | 0.11375 | FAIL |
| G2 | unresolved | 0 | = | 0 | PASS |
| G3 | init 16 effective rank | 44.20796544 | >= | 8 | PASS |
| G3 | init 16 PR | 33.52450073 | >= | 8 | PASS |
| G3 | init 16 correlation | 0.4399799284 | <= | 0.995 | PASS |
| G3 | init 16 peak/RMS | 1.569082585 | <= | 9.0001 | PASS |
| G3 | init 16 max/median | 1.318462736 | <= | 6.186888565 | PASS |
| G3 | init 16 centered max/median | 1.243876925 | < | 20 | PASS |
| G3 | init 32 effective rank | 46.25937455 | >= | 8 | PASS |
| G3 | init 32 PR | 36.64976659 | >= | 8 | PASS |
| G3 | init 32 correlation | 0.3675975879 | <= | 0.995 | PASS |
| G3 | init 32 peak/RMS | 1.589472621 | <= | 9.0001 | PASS |
| G3 | init 32 max/median | 1.322876797 | <= | 7.597687787 | PASS |
| G3 | init 32 centered max/median | 1.218868889 | < | 20 | PASS |
| G3 | wall 16 effective rank | 25.05856867 | >= | 8 | PASS |
| G3 | wall 16 PR | 14.3483161 | >= | 8 | PASS |
| G3 | wall 16 correlation | 0.6795492981 | <= | 0.995 | PASS |
| G3 | wall 16 peak/RMS | 1.736987602 | <= | 9.0001 | PASS |
| G3 | wall 16 max/median | 1.364257064 | <= | 9.0001 | PASS |
| G3 | wall 16 centered max/median | 1.465887599 | < | 20 | PASS |
| G3 | wall 32 effective rank | 25.7279749 | >= | 8 | PASS |
| G3 | wall 32 PR | 15.06360975 | >= | 8 | PASS |
| G3 | wall 32 correlation | 0.6813336127 | <= | 0.995 | PASS |
| G3 | wall 32 peak/RMS | 1.787472799 | <= | 9.0001 | PASS |
| G3 | wall 32 max/median | 1.410099464 | <= | 9.0001 | PASS |
| G3 | wall 32 centered max/median | 1.538915572 | < | 20 | PASS |
| G3 | max training ratio | 2.015652655 | <= | 9.0001 | PASS |
| G4 | all payload and parity checks | 16 | = | 16 | PASS |
| G4 | KL nats | 0.007355832186 | <= | 0.03 | PASS |
| G4 | KL vs control | 0.007355832186 | <= | 0.004727340294 | FAIL |
| G4 | positive BPB loss | 0 | <= | 0.05 | PASS |
| G4 | BPB loss vs control | 0 | <= | 0.01 | PASS |
| G4 | 16 accuracy loss | 0.001708984375 | <= | 0.01 | PASS |
| G4 | 32 accuracy loss | 0.001892089844 | <= | 0.01 | PASS |
| G4 | distinct-2 | 0.9927083333 | >= | 0.9430729167 | PASS |
| G4 | live accuracy loss | 0.0009765625 | <= | 0.02 | PASS |
| G4 | unresolved | 0 | = | 0 | PASS |
| G5 | easy depth | 2.986328125 | <= | 3.6 | PASS |
| G5 | depth difference | 0.013671875 | >= | 0.5 | FAIL |
| G5 | savings | 0.5011393229 | >= | 0.25 | PASS |
| G5 | scan2_easy | 7 | >= | 128 | FAIL |
| G5 | early | 1024 | > | 0 | PASS |
| G5 | certified_fraction | 0.0576171875 | >= | 0.5 | FAIL |
| G5 | certified_scan2_easy | 0 | >= | 64 | FAIL |
| G5 | certified_accuracy | 0.8305084746 | >= | 0.5 | PASS |
| G5 | certified_flips | 0 | = | 0 | PASS |
| G5 | bound_violations | 0 | = | 0 | PASS |
| G5 | site_bound_violations | 0 | = | 0 | PASS |
| G5 | throughput_ratio | 2.10245748 | >= | 1.1 | PASS |
| G5 | 0/accuracy_loss | 0 | <= | 0.01 | PASS |
| G5 | 0/ce_increase | 0.008533736919 | <= | 0.05 | PASS |
| G5 | 0/early_accuracy_loss | 0 | <= | 0.01 | PASS |
| G5 | 0/early_ce_increase | 0.008533736919 | <= | 0.05 | PASS |
| G5 | 1/accuracy_loss | -0.0006103515625 | <= | 0.01 | PASS |
| G5 | 1/ce_increase | 0.002369809763 | <= | 0.05 | PASS |
| G5 | 1/early_accuracy_loss | -0.0006103515625 | <= | 0.01 | PASS |
| G5 | 1/early_ce_increase | 0.002369809763 | <= | 0.05 | PASS |
| G5 | total_scans | 3065 | = | 3065 | PASS |
| G5 | dense_flops | 1.716518912e+10 | = | 1.716518912e+10 | PASS |
| G5 | solve_flops | 873598560 | = | 873598560 | PASS |
| G5 | adaptive vs reverse CE | 4.846158531 | <= | 4.838118484 | FAIL |
| G6 | byte errors | 0 | = | 0 | PASS |
| G6 | clean MSE | 2.489175778e-17 | <= | 1e-12 | PASS |
| G6 | MSE vs clean | 0.03266855589 | <= | 0.04 | PASS |
| G6 | MSE vs null | 0.03266855589 | <= | 0.01808290924 | FAIL |
| G6 | MSE vs control | 0.03266855589 | <= | 0.03353391823 | PASS |
| G6 | flagged | 0 | = | 0 | PASS |
| G6 | observed_changes | 0 | = | 0 | PASS |
| G6 | modality replay | 1 | = | 1 | PASS |
