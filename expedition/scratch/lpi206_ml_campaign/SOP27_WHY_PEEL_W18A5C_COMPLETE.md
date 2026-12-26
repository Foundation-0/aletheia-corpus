# SOP-27 Why-Peel — W18-A5C Complete: Full `B + I` `3× R4` Analysis, Unconstrained `0.35–1.00` 2-Bit Audit & `T1–T4` False-Bedrock Peel

Suite `W18-A5C`, status `COMPLETE`. All numbers below are read directly from `w18a5c_results_complete.json`; no speculation, no hand-rounding beyond the stated 4-decimal display convention. Script definitions per `scripts/probe_w18a5c_fast_cached.py`.

## 0. Provenance & `3× R4` parity receipts

- Script: `probe_w18a5c_fast_cached.py`; `script_sha256` = `3f5947521a746c32be3435b7ccc2862a6626f63490ea5c9ef7c330aff0afefde` (matches on-disk SHA-256 of `scripts/probe_w18a5c_fast_cached.py`).
- Merged results file `w18a5c_results_complete.json` SHA-256 = `9bc77e74fc7668d6f090045d626a2dc950f50b42dc677b651e1ff51b450cc41c`.
- `r4_parity` (each SHA is the canonical `sort_keys` serialization of that model's full sub-JSON; independently recomputed and matching):

| Model | run r1 `-I -B` | run r2 `-I -O -B` | run r3 `-I -B -W_error` | identical |
|---|---|---|---|---|
| B | `9d20e3acdd804f89f52e8fd1fadf821e0760014e256f306467bc5ab649132abc` | `9d20e3acdd804f89f52e8fd1fadf821e0760014e256f306467bc5ab649132abc` | `9d20e3acdd804f89f52e8fd1fadf821e0760014e256f306467bc5ab649132abc` | True |
| I | `7ff0720a025a282cfe812bd35e330823dd08f605dc83920b553cdc977e863594` | `7ff0720a025a282cfe812bd35e330823dd08f605dc83920b553cdc977e863594` | `7ff0720a025a282cfe812bd35e330823dd08f605dc83920b553cdc977e863594` | True |

- Base (`B`) sub-JSON SHA-256 = `9d20e3acdd804f89f52e8fd1fadf821e0760014e256f306467bc5ab649132abc`; Instruct (`I`) sub-JSON SHA-256 = `7ff0720a025a282cfe812bd35e330823dd08f605dc83920b553cdc977e863594` — byte-identical across all 3 runs on BOTH models.
- In-suite verification (both models): `cache_from_23` and `cache_from_26` prose/arithmetic hidden **and** logits max-abs-diff = `0.0`; FP32 and quantized `down_only` shortcut hidden max-abs-diff = `0.0` (prose and arithmetic).

## 1. FP32 baselines — Base vs Instruct

| Metric | B | I |
|---|---|---|
| KL (nats) | 0.0000 | 0.0000 |
| NLL | 3.3990 | 3.4435 |
| PPL | 29.9347 | 31.2965 |
| \|\|z\|\|_2 | 1420.53 | 1394.74 |
| H(p) | 2.8118 | 2.7796 |
| max p | 0.4005 | 0.4034 |
| top1 agree | 1.0000 | 1.0000 |
| positions | 766 | 766 |
| arithmetic acc | 0.9859 | 0.9930 |
| arithmetic correct | 140/142 | 141/142 |
| mean margin | 2.8646 | 4.1468 |
| mean \|d margin\| | 0.0000 | 0.0000 |

Arithmetic 142-prompt sub-bucket breakdown (D_ADD 36, D_SUB 35, W_ADD 36, W_SUB 35):

| Panel | B acc | B correct | I acc | I correct |
|---|---|---|---|---|
| D_ADD (n=36) | 0.9444 | 34/36 | 0.9722 | 35/36 |
| D_SUB (n=35) | 1.0000 | 35/35 | 1.0000 | 35/35 |
| W_ADD (n=36) | 1.0000 | 36/36 | 1.0000 | 36/36 |
| W_SUB (n=35) | 1.0000 | 35/35 | 1.0000 | 35/35 |

## 2. Isolated `L24–27` (gate-only vs up-only, 2-bit vs 3-bit)

| Condition | M | KL (nats) | NLL | PPL | \|\|z\|\|_2 | H(p) | max p | top1 agree | dNLL | acc | correct | mean margin | \|d margin\| |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| ISO_L24_27_G2_VFP32 | B | 0.1721 | 3.5568 | 35.0494 | 1402.91 | 2.8255 | 0.4057 | 0.7533 | 0.1577 | 0.9648 | 137/142 | 2.4841 | 0.4716 |
| ISO_L24_27_G2_VFP32 | I | 0.1388 | 3.5827 | 35.9698 | 1368.29 | 2.7443 | 0.4126 | 0.7676 | 0.1392 | 0.9859 | 140/142 | 3.9337 | 0.5356 |
| ISO_L24_27_G3_VFP32 | B | 0.0311 | 3.4216 | 30.6178 | 1416.95 | 2.8032 | 0.4022 | 0.8890 | 0.0226 | 0.9789 | 139/142 | 2.9182 | 0.2007 |
| ISO_L24_27_G3_VFP32 | I | 0.0196 | 3.4473 | 31.4140 | 1392.12 | 2.7740 | 0.4052 | 0.8969 | 0.0037 | 0.9930 | 141/142 | 4.1932 | 0.2346 |
| ISO_L24_27_GFP32_V2 | B | 0.2291 | 3.5786 | 35.8234 | 1453.57 | 3.0329 | 0.3840 | 0.7546 | 0.1796 | 0.9859 | 140/142 | 3.0158 | 0.4344 |
| ISO_L24_27_GFP32_V2 | I | 0.2048 | 3.6082 | 36.9010 | 1427.87 | 2.9804 | 0.3862 | 0.7285 | 0.1647 | 0.9859 | 140/142 | 3.8608 | 0.3758 |
| ISO_L24_27_GFP32_V3 | B | 0.0269 | 3.4297 | 30.8676 | 1432.57 | 2.8344 | 0.3997 | 0.8681 | 0.0307 | 0.9789 | 139/142 | 2.9151 | 0.2913 |
| ISO_L24_27_GFP32_V3 | I | 0.0325 | 3.4736 | 32.2522 | 1412.74 | 2.8193 | 0.4016 | 0.8695 | 0.0301 | 0.9859 | 140/142 | 4.0602 | 0.2889 |

## 3. Equal-bit `E2` `L24–27`

### 3.0 bpw
| Condition | M | KL (nats) | NLL | PPL | \|\|z\|\|_2 | H(p) | max p | top1 agree | dNLL | acc | correct | mean margin | \|d margin\| |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| L24_27_G3_V3 | B | 0.0453 | 3.4301 | 30.8784 | 1427.18 | 2.8309 | 0.4025 | 0.8460 | 0.0310 | 0.9577 | 136/142 | 2.9932 | 0.4125 |
| L24_27_G3_V3 | I | 0.0475 | 3.4680 | 32.0718 | 1409.16 | 2.8047 | 0.4055 | 0.8538 | 0.0245 | 0.9789 | 139/142 | 4.1127 | 0.4031 |
| L24_27_G4_V2 | B | 0.2340 | 3.5866 | 36.1111 | 1456.36 | 3.0242 | 0.3843 | 0.7533 | 0.1876 | 0.9789 | 139/142 | 3.0377 | 0.4635 |
| L24_27_G4_V2 | I | 0.2099 | 3.6152 | 37.1597 | 1429.23 | 2.9727 | 0.3879 | 0.7154 | 0.1717 | 0.9789 | 139/142 | 3.8826 | 0.3857 |
| L24_27_G2_V4 | B | 0.1745 | 3.5624 | 35.2470 | 1407.45 | 2.8183 | 0.4076 | 0.7454 | 0.1634 | 0.9155 | 130/142 | 2.4948 | 0.5076 |
| L24_27_G2_V4 | I | 0.1414 | 3.5930 | 36.3412 | 1367.48 | 2.7412 | 0.4145 | 0.7546 | 0.1494 | 0.9577 | 136/142 | 3.7965 | 0.5938 |
| L24_27_SURG_G4_24_26_V4_25_27 | B | 0.2181 | 3.6187 | 37.2891 | 1411.00 | 2.8645 | 0.4043 | 0.7219 | 0.2197 | 0.9718 | 138/142 | 3.0470 | 0.4916 |
| L24_27_SURG_G4_24_26_V4_25_27 | I | 0.1895 | 3.6407 | 38.1187 | 1378.24 | 2.8152 | 0.4107 | 0.7089 | 0.1972 | 0.9789 | 139/142 | 3.9218 | 0.4781 |
| L24_27_INV_V4_24_26_G4_25_27 | B | 0.1918 | 3.5285 | 34.0730 | 1456.77 | 2.9857 | 0.3853 | 0.7520 | 0.1295 | 0.9789 | 139/142 | 2.6453 | 0.5224 |
| L24_27_INV_V4_24_26_G4_25_27 | I | 0.1586 | 3.5634 | 35.2835 | 1421.11 | 2.8973 | 0.3925 | 0.7441 | 0.1199 | 0.9859 | 140/142 | 3.7845 | 0.4947 |

### 4.0 bpw
| Condition | M | KL (nats) | NLL | PPL | \|\|z\|\|_2 | H(p) | max p | top1 agree | dNLL | acc | correct | mean margin | \|d margin\| |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| L24_27_G4_V4 | B | 0.0098 | 3.4090 | 30.2341 | 1429.94 | 2.8009 | 0.4030 | 0.9347 | 0.0100 | 0.9859 | 140/142 | 2.8309 | 0.1592 |
| L24_27_G4_V4 | I | 0.0101 | 3.4577 | 31.7425 | 1398.26 | 2.7734 | 0.4063 | 0.9164 | 0.0142 | 0.9859 | 140/142 | 4.0127 | 0.1933 |
| L24_27_G5_V3 | B | 0.0321 | 3.4337 | 30.9921 | 1431.58 | 2.8337 | 0.4002 | 0.8616 | 0.0347 | 0.9789 | 139/142 | 2.9199 | 0.3038 |
| L24_27_G5_V3 | I | 0.0418 | 3.4795 | 32.4426 | 1411.32 | 2.8322 | 0.4016 | 0.8577 | 0.0360 | 0.9859 | 140/142 | 4.0586 | 0.3046 |
| L24_27_G3_V5 | B | 0.0218 | 3.4085 | 30.2196 | 1412.92 | 2.8121 | 0.4018 | 0.8903 | 0.0095 | 0.9789 | 139/142 | 3.0098 | 0.2804 |
| L24_27_G3_V5 | I | 0.0199 | 3.4484 | 31.4506 | 1389.18 | 2.7738 | 0.4055 | 0.8969 | 0.0049 | 0.9930 | 141/142 | 4.2287 | 0.2656 |

## 4. `E3` — `L27` `W_down` clipping, 70 blocks, 5 selection metrics

### 4.1 Legacy grid `0.65..1.00`, 3-bit

Grid: `0.65..1.0` step 0.05 (8 points). Mean alpha and full per-block distributions (alpha x count; pin counts at grid boundaries):

| Metric | mean alpha B | dist B | pin@lo B | pin@hi B | mean alpha I | dist I | pin@lo I | pin@hi I |
|---|---|---|---|---|---|---|---|---|
| RTN_MAX | 1.0000 | 1x70 | 0 | 70 | 1.0000 | 1x70 | 0 | 70 |
| FROB_MSE | 0.8000 | 0.8x70 | 0 | 0 | 0.8000 | 0.8x70 | 0 | 0 |
| RAW_E_GRAM | 0.7886 | 0.75x18, 0.8x50, 0.85x2 | 0 | 0 | 0.7936 | 0.75x16, 0.8x47, 0.85x7 | 0 | 0 |
| GAIN_EGAMMA_GRAM | 0.7900 | 0.75x17, 0.8x50, 0.85x3 | 0 | 0 | 0.7921 | 0.75x17, 0.8x47, 0.85x6 | 0 | 0 |
| ACT_EGAMMA_CAL | 0.7529 | 0.65x8, 0.7x22, 0.75x16, 0.8x13, 0.85x5, 0.9x5, 0.95x1 | 8 | 0 | 0.7457 | 0.65x10, 0.7x21, 0.75x20, 0.8x7, 0.85x8, 0.9x4 | 10 | 0 |

Pairwise block-difference counts (B / I):

| Pair | B | I |
|---|---|---|
| FROB_MSE_vs_ACT_EGAMMA_CAL | 57 | 63 |
| FROB_MSE_vs_GAIN_EGAMMA_GRAM | 20 | 23 |
| FROB_MSE_vs_RAW_E_GRAM | 20 | 23 |
| GAIN_EGAMMA_GRAM_vs_ACT_EGAMMA_CAL | 54 | 62 |
| RAW_E_GRAM_vs_ACT_EGAMMA_CAL | 53 | 61 |
| RAW_E_GRAM_vs_GAIN_EGAMMA_GRAM | 20 | 20 |
| RTN_MAX_vs_ACT_EGAMMA_CAL | 70 | 70 |
| RTN_MAX_vs_FROB_MSE | 70 | 70 |
| RTN_MAX_vs_GAIN_EGAMMA_GRAM | 70 | 70 |
| RTN_MAX_vs_RAW_E_GRAM | 70 | 70 |

| Condition | M | KL (nats) | NLL | PPL | \|\|z\|\|_2 | H(p) | max p | top1 agree | dNLL | acc | correct | mean margin | \|d margin\| |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| RTN_MAX | B | 0.0458 | 3.4039 | 30.0809 | 1417.84 | 2.9204 | 0.3818 | 0.8695 | 0.0049 | 0.9789 | 139/142 | 2.9750 | 0.2940 |
| RTN_MAX | I | 0.0486 | 3.4468 | 31.4001 | 1402.55 | 2.9034 | 0.3844 | 0.8486 | 0.0033 | 0.9859 | 140/142 | 4.1584 | 0.2779 |
| FROB_MSE | B | 0.0333 | 3.3868 | 29.5725 | 1360.82 | 2.9453 | 0.3819 | 0.8864 | -0.0122 | 0.9789 | 139/142 | 2.7444 | 0.2581 |
| FROB_MSE | I | 0.0355 | 3.4312 | 30.9122 | 1333.44 | 2.9426 | 0.3798 | 0.8734 | -0.0124 | 0.9930 | 141/142 | 4.1011 | 0.3312 |
| RAW_E_GRAM | B | 0.0344 | 3.3921 | 29.7276 | 1360.82 | 2.9377 | 0.3831 | 0.8786 | -0.0069 | 0.9859 | 140/142 | 2.7024 | 0.2707 |
| RAW_E_GRAM | I | 0.0359 | 3.4373 | 31.1017 | 1328.66 | 2.9220 | 0.3823 | 0.8747 | -0.0062 | 0.9930 | 141/142 | 3.9519 | 0.3658 |
| GAIN_EGAMMA_GRAM | B | 0.0372 | 3.3880 | 29.6055 | 1361.71 | 2.9485 | 0.3816 | 0.8708 | -0.0111 | 0.9859 | 140/142 | 2.7605 | 0.2737 |
| GAIN_EGAMMA_GRAM | I | 0.0387 | 3.4313 | 30.9170 | 1337.37 | 2.9457 | 0.3787 | 0.8577 | -0.0122 | 0.9930 | 141/142 | 4.1232 | 0.3219 |
| ACT_EGAMMA_CAL | B | 0.0500 | 3.3666 | 28.9793 | 1343.06 | 3.0158 | 0.3718 | 0.8525 | -0.0324 | 0.9789 | 139/142 | 2.8016 | 0.1572 |
| ACT_EGAMMA_CAL | I | 0.0469 | 3.4190 | 30.5398 | 1305.66 | 3.0150 | 0.3730 | 0.8695 | -0.0245 | 0.9859 | 140/142 | 4.0671 | 0.2360 |

### 4.2 Legacy grid `0.65..1.00`, 2-bit

Grid: `0.65..1.0` step 0.05 (8 points). Mean alpha and full per-block distributions (alpha x count; pin counts at grid boundaries):

| Metric | mean alpha B | dist B | pin@lo B | pin@hi B | mean alpha I | dist I | pin@lo I | pin@hi I |
|---|---|---|---|---|---|---|---|---|
| RTN_MAX | 1.0000 | 1x70 | 0 | 70 | 1.0000 | 1x70 | 0 | 70 |
| FROB_MSE | 0.6500 | 0.65x70 | 70 | 0 | 0.6500 | 0.65x70 | 70 | 0 |
| RAW_E_GRAM | 0.6500 | 0.65x70 | 70 | 0 | 0.6500 | 0.65x70 | 70 | 0 |
| GAIN_EGAMMA_GRAM | 0.6500 | 0.65x70 | 70 | 0 | 0.6500 | 0.65x70 | 70 | 0 |
| ACT_EGAMMA_CAL | 0.6564 | 0.65x63, 0.7x5, 0.75x2 | 63 | 0 | 0.6536 | 0.65x66, 0.7x3, 0.75x1 | 66 | 0 |

Pairwise block-difference counts (B / I):

| Pair | B | I |
|---|---|---|
| FROB_MSE_vs_ACT_EGAMMA_CAL | 7 | 4 |
| FROB_MSE_vs_GAIN_EGAMMA_GRAM | 0 | 0 |
| FROB_MSE_vs_RAW_E_GRAM | 0 | 0 |
| GAIN_EGAMMA_GRAM_vs_ACT_EGAMMA_CAL | 7 | 4 |
| RAW_E_GRAM_vs_ACT_EGAMMA_CAL | 7 | 4 |
| RAW_E_GRAM_vs_GAIN_EGAMMA_GRAM | 0 | 0 |
| RTN_MAX_vs_ACT_EGAMMA_CAL | 70 | 70 |
| RTN_MAX_vs_FROB_MSE | 70 | 70 |
| RTN_MAX_vs_GAIN_EGAMMA_GRAM | 70 | 70 |
| RTN_MAX_vs_RAW_E_GRAM | 70 | 70 |

| Condition | M | KL (nats) | NLL | PPL | \|\|z\|\|_2 | H(p) | max p | top1 agree | dNLL | acc | correct | mean margin | \|d margin\| |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| RTN_MAX | B | 0.6176 | 3.7924 | 44.3613 | 1521.28 | 3.4317 | 0.3377 | 0.5157 | 0.3933 | 0.8169 | 116/142 | 2.1914 | 0.8455 |
| RTN_MAX | I | 0.6362 | 3.8426 | 46.6451 | 1526.14 | 3.4656 | 0.3314 | 0.4752 | 0.3991 | 0.9366 | 133/142 | 3.0964 | 1.1276 |
| FROB_MSE | B | 0.1523 | 3.4698 | 32.1306 | 1308.31 | 3.0777 | 0.3655 | 0.7467 | 0.0708 | 0.9296 | 132/142 | 2.6411 | 0.4475 |
| FROB_MSE | I | 0.1498 | 3.5104 | 33.4620 | 1277.21 | 3.0969 | 0.3640 | 0.7272 | 0.0669 | 0.9718 | 138/142 | 3.8554 | 0.4752 |
| RAW_E_GRAM | B | 0.1523 | 3.4698 | 32.1306 | 1308.31 | 3.0777 | 0.3655 | 0.7467 | 0.0708 | 0.9296 | 132/142 | 2.6411 | 0.4475 |
| RAW_E_GRAM | I | 0.1498 | 3.5104 | 33.4620 | 1277.21 | 3.0969 | 0.3640 | 0.7272 | 0.0669 | 0.9718 | 138/142 | 3.8554 | 0.4752 |
| GAIN_EGAMMA_GRAM | B | 0.1523 | 3.4698 | 32.1306 | 1308.31 | 3.0777 | 0.3655 | 0.7467 | 0.0708 | 0.9296 | 132/142 | 2.6411 | 0.4475 |
| GAIN_EGAMMA_GRAM | I | 0.1498 | 3.5104 | 33.4620 | 1277.21 | 3.0969 | 0.3640 | 0.7272 | 0.0669 | 0.9718 | 138/142 | 3.8554 | 0.4752 |
| ACT_EGAMMA_CAL | B | 0.1471 | 3.4669 | 32.0372 | 1309.73 | 3.0659 | 0.3663 | 0.7585 | 0.0679 | 0.9296 | 132/142 | 2.6666 | 0.4409 |
| ACT_EGAMMA_CAL | I | 0.1546 | 3.5065 | 33.3300 | 1281.51 | 3.1131 | 0.3622 | 0.7298 | 0.0630 | 0.9718 | 138/142 | 3.8756 | 0.4712 |

### 4.3 Extended unconstrained grid `0.35..1.00`, 2-bit

Grid: `0.35..1.0` step 0.05 (14 points). Mean alpha and full per-block distributions (alpha x count; pin counts at grid boundaries):

| Metric | mean alpha B | dist B | pin@lo B | pin@hi B | mean alpha I | dist I | pin@lo I | pin@hi I |
|---|---|---|---|---|---|---|---|---|
| RTN_MAX | 1.0000 | 1x70 | 0 | 70 | 1.0000 | 1x70 | 0 | 70 |
| FROB_MSE | 0.5986 | 0.55x2, 0.6x68 | 0 | 0 | 0.5986 | 0.55x2, 0.6x68 | 0 | 0 |
| RAW_E_GRAM | 0.5736 | 0.55x38, 0.6x31, 0.65x1 | 0 | 0 | 0.5757 | 0.55x35, 0.6x34, 0.65x1 | 0 | 0 |
| GAIN_EGAMMA_GRAM | 0.5821 | 0.55x28, 0.6x39, 0.65x3 | 0 | 0 | 0.5793 | 0.55x32, 0.6x35, 0.65x3 | 0 | 0 |
| ACT_EGAMMA_CAL | 0.5321 | 0.4x3, 0.45x13, 0.5x12, 0.55x23, 0.6x16, 0.65x3 | 0 | 0 | 0.5214 | 0.35x1, 0.4x2, 0.45x18, 0.5x16, 0.55x14, 0.6x16, 0.65x3 | 1 | 0 |

Pairwise block-difference counts (B / I):

| Pair | B | I |
|---|---|---|
| FROB_MSE_vs_ACT_EGAMMA_CAL | 53 | 54 |
| FROB_MSE_vs_GAIN_EGAMMA_GRAM | 31 | 35 |
| FROB_MSE_vs_RAW_E_GRAM | 37 | 34 |
| GAIN_EGAMMA_GRAM_vs_ACT_EGAMMA_CAL | 49 | 53 |
| RAW_E_GRAM_vs_ACT_EGAMMA_CAL | 47 | 52 |
| RAW_E_GRAM_vs_GAIN_EGAMMA_GRAM | 17 | 15 |
| RTN_MAX_vs_ACT_EGAMMA_CAL | 70 | 70 |
| RTN_MAX_vs_FROB_MSE | 70 | 70 |
| RTN_MAX_vs_GAIN_EGAMMA_GRAM | 70 | 70 |
| RTN_MAX_vs_RAW_E_GRAM | 70 | 70 |

| Condition | M | KL (nats) | NLL | PPL | \|\|z\|\|_2 | H(p) | max p | top1 agree | dNLL | acc | correct | mean margin | \|d margin\| |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| RTN_MAX | B | 0.6176 | 3.7924 | 44.3613 | 1521.28 | 3.4317 | 0.3377 | 0.5157 | 0.3933 | 0.8169 | 116/142 | 2.1914 | 0.8455 |
| RTN_MAX | I | 0.6362 | 3.8426 | 46.6451 | 1526.14 | 3.4656 | 0.3314 | 0.4752 | 0.3991 | 0.9366 | 133/142 | 3.0964 | 1.1276 |
| FROB_MSE | B | 0.1269 | 3.4604 | 31.8304 | 1274.73 | 3.0203 | 0.3713 | 0.7598 | 0.0614 | 0.9507 | 135/142 | 2.6469 | 0.3904 |
| FROB_MSE | I | 0.1394 | 3.5111 | 33.4834 | 1245.19 | 3.0837 | 0.3622 | 0.7402 | 0.0675 | 0.9789 | 139/142 | 3.8246 | 0.4651 |
| RAW_E_GRAM | B | 0.1286 | 3.4658 | 32.0010 | 1267.32 | 2.9751 | 0.3770 | 0.7363 | 0.0668 | 0.9648 | 137/142 | 2.9269 | 0.4229 |
| RAW_E_GRAM | I | 0.1254 | 3.5060 | 33.3134 | 1236.08 | 3.0262 | 0.3674 | 0.7389 | 0.0625 | 0.9789 | 139/142 | 3.9119 | 0.4761 |
| GAIN_EGAMMA_GRAM | B | 0.1399 | 3.4739 | 32.2621 | 1273.64 | 3.0064 | 0.3735 | 0.7402 | 0.0749 | 0.9648 | 137/142 | 2.8235 | 0.3551 |
| GAIN_EGAMMA_GRAM | I | 0.1471 | 3.5179 | 33.7131 | 1242.28 | 3.0757 | 0.3630 | 0.7337 | 0.0744 | 0.9789 | 139/142 | 3.9386 | 0.4134 |
| ACT_EGAMMA_CAL | B | 0.1671 | 3.4741 | 32.2698 | 1221.34 | 3.0796 | 0.3664 | 0.6997 | 0.0751 | 0.9789 | 139/142 | 3.1283 | 0.4843 |
| ACT_EGAMMA_CAL | I | 0.1539 | 3.5101 | 33.4513 | 1177.68 | 3.1051 | 0.3651 | 0.7102 | 0.0666 | 0.9930 | 141/142 | 4.0995 | 0.5716 |

## 5. Core scientific answers (strictly from the JSON)

### Q1. Does Instruct replicate Base on the double dissociation, equal-bit E2, and E3 clipping?

**Double dissociation `ISO_G2` vs `ISO_V2` (prose KL):**
- B: gate-2bit KL = 0.1721 vs up-2bit KL = 0.2291 → up-2bit is more damaging to prose on B. Arithmetic: gate-2bit acc = 0.9648 (137/142), up-2bit acc = 0.9859 (140/142); mean margin gate = 2.4841, up = 3.0158.
- I: gate-2bit KL = 0.1388 vs up-2bit KL = 0.2048 → up-2bit is more damaging to prose on I. Arithmetic: gate-2bit acc = 0.9859 (140/142), up-2bit acc = 0.9859 (140/142); mean margin gate = 3.9337, up = 3.8608.
- **Agreement:** prose-KL ordering (up-2bit worse than gate-2bit) replicates on both B and I. **Divergence:** arithmetic — on B, up-2bit preserves arithmetic better (140 vs 137 correct, margin 3.0158 vs 2.4841); on I, accuracy ties (140/140) and the margin ordering flips (gate 3.9337 > up 3.8608). So the arithmetic side of the dissociation is only partially replicated.

**Equal-bit E2 (`G4_V2` vs `G3_V3` vs `G2_V4`, prose KL):**
- B: G4_V2 = 0.2340, G3_V3 = 0.0453, G2_V4 = 0.1745 → identical ordering on both models: G3_V3 best, G4_V2 worst. Arithmetic correct on B: G4_V2 = 139/142, G3_V3 = 136/142, G2_V4 = 130/142 (G2_V4 worst on arithmetic on both models).
- I: G4_V2 = 0.2099, G3_V3 = 0.0475, G2_V4 = 0.1414 → identical ordering on both models: G3_V3 best, G4_V2 worst. Arithmetic correct on I: G4_V2 = 139/142, G3_V3 = 139/142, G2_V4 = 136/142 (G2_V4 worst on arithmetic on both models).
- **Agreement: full replication** of the prose ordering and of G2_V4 being worst for arithmetic.

**`INV` vs `SURG`:**
- B: INV KL = 0.1918 vs SURG KL = 0.2181; arithmetic correct INV = 139/142 vs SURG = 138/142 → INV better on both metrics on both models.
- I: INV KL = 0.1586 vs SURG KL = 0.1895; arithmetic correct INV = 140/142 vs SURG = 139/142 → INV better on both metrics on both models.
- **Agreement: full replication; no inversion flip between B and I.**

**E3 `L27 W_down` clipping:** both models show the same qualitative pattern in every grid (RTN_MAX worst in 2-bit; loss-based metrics far better; ACT_EGAMMA_CAL best arithmetic in the extended grid). Exact per-condition numbers are in sections 4.1–4.3; the B↔I differences are quantitative (e.g. legacy-2b ACT pins 63/70 blocks at 0.65 on B vs 66/70 on I), not qualitative.

### Q2. Unconstrained `0.35–1.00` 2-bit `L27 W_down` breakthrough

**B:** true optimal mean alpha (extended 2-bit): RTN_MAX = 1.0000 (70/70 at 1.0); FROB_MSE = 0.5986; RAW_E_GRAM = 0.5736; GAIN_EGAMMA_GRAM = 0.5821; ACT_EGAMMA_CAL = 0.5321. Blocks pinned at the 0.35 floor: ACT_EGAMMA_CAL 0, FROB_MSE 0, GAIN_EGAMMA_GRAM 0, RAW_E_GRAM 0, RTN_MAX 0 — no metric pins any block at 0.35.
- vs RTN_MAX (same grid): KL 0.6176 → 0.1269 (FROB_MSE, −0.4907 nats, 4.87x lower); PPL 44.3613 → 31.8304; arithmetic best 139/142 (ACT_EGAMMA_CAL) vs RTN_MAX 116/142.
- vs the 0.65 wall (legacy 2-bit best): wall KL = 0.1471 (ACT_EGAMMA_CAL) → extended 0.1269 (−0.0202 nats further); wall PPL best = 32.0372 → extended best PPL = 31.8304; wall arithmetic best = 132/142 → extended 139/142.
- Honest caveat: on B, extended ACT_EGAMMA_CAL has *higher* KL than legacy ACT (0.1671 vs 0.1471) — ACT trades prose KL for arithmetic; the KL-optimal extended metric is FROB_MSE.

**I:** true optimal mean alpha (extended 2-bit): RTN_MAX = 1.0000 (70/70 at 1.0); FROB_MSE = 0.5986; RAW_E_GRAM = 0.5757; GAIN_EGAMMA_GRAM = 0.5793; ACT_EGAMMA_CAL = 0.5214. Blocks pinned at the 0.35 floor: ACT_EGAMMA_CAL 1, FROB_MSE 0, GAIN_EGAMMA_GRAM 0, RAW_E_GRAM 0, RTN_MAX 0 — only ACT_EGAMMA_CAL pins 1 block at 0.35; all other metrics pin none.
- vs RTN_MAX (same grid): KL 0.6362 → 0.1254 (RAW_E_GRAM, −0.5108 nats, 5.07x lower); PPL 46.6451 → 33.3134; arithmetic best 141/142 (ACT_EGAMMA_CAL) vs RTN_MAX 133/142.
- vs the 0.65 wall (legacy 2-bit best): wall KL = 0.1498 (FROB_MSE) → extended 0.1254 (−0.0245 nats further); wall PPL best = 33.3300 → extended best PPL = 33.3134; wall arithmetic best = 138/142 → extended 141/142.
- Honest caveat: on I, extended ACT_EGAMMA_CAL KL (0.1539) is slightly *lower* than legacy ACT (0.1546), but ACT is still not the KL-optimal extended metric — ACT trades prose KL for arithmetic; the KL-optimal extended metric is RAW_E_GRAM.

**Do the four loss metrics finally separate?** Yes. On the legacy 2-bit grid, FROB_MSE = RAW_E_GRAM = GAIN_EGAMMA_GRAM were byte-identical (70/70 blocks pinned at 0.65, pairwise difference count 0 on both B and I). On the extended grid every pairwise difference count is nonzero (B: 17–53 blocks; I: 15–54 blocks) and the mean alphas differ (B: 0.5321 / 0.5736 / 0.5821 / 0.5986; I: 0.5214 / 0.5757 / 0.5793 / 0.5986 for ACT / RAW / GAIN / FROB). The separation is real, not a grid artifact.

### Q3. `2^{-2b}` bit-convexity barrier check (prose KL vs arithmetic sensitivity)

Sensitivity = growth factor when dropping one bit (3-bit → 2-bit) in the isolated L24–27 conditions; arithmetic sensitivity uses mean |d margin|. Theoretical barrier: prose KL should grow ~4x per bit (2^{-2b} convexity) while arithmetic grows slower; threshold ratio (1/4 + 4)/2 = **2.125x**.

| Slice | Model | KL growth (2b/3b) | Arith \|d margin\| growth | Ratio (KL/arith) | > 2.125? |
|---|---|---|---|---|---|
| gate G3→G2 | B | 5.527x | 2.350x | 2.352x | yes |
| up V3→V2 | B | 8.505x | 1.491x | 5.703x | yes |
| gate G3→G2 | I | 7.072x | 2.283x | 3.098x | yes |
| up V3→V2 | I | 6.309x | 1.301x | 4.850x | yes |

All four ratios exceed 2.125x on both B and I, and every prose-KL growth factor itself exceeds 4x (5.53–8.50x) while arithmetic grows only 1.30–2.35x. The bit-convexity barrier holds on both models: prose KL is disproportionately bit-sensitive relative to arithmetic.

### Q4. `ACT_EGAMMA_CAL` NLL-vs-KL paradox verdict

| Model / condition | KL | NLL | PPL | \|\|z\|\|_2 | H(p) | max p |
|---|---|---|---|---|---|---|
| B FP32 | 0.0000 | 3.3990 | 29.9347 | 1420.53 | 2.8118 | 0.4005 |
| B ACT 3-bit legacy | 0.0500 | 3.3666 | 28.9793 | 1343.06 | 3.0158 | 0.3718 |
| B ACT 2-bit extended | 0.1671 | 3.4741 | 32.2698 | 1221.34 | 3.0796 | 0.3664 |
| I FP32 | 0.0000 | 3.4435 | 31.2965 | 1394.74 | 2.7796 | 0.4034 |
| I ACT 3-bit legacy | 0.0469 | 3.4190 | 30.5398 | 1305.66 | 3.0150 | 0.3730 |
| I ACT 2-bit extended | 0.1539 | 3.5101 | 33.4513 | 1177.68 | 3.1051 | 0.3651 |

- B 3-bit legacy ACT_EGAMMA_CAL: KL = 0.0500 > 0 (distribution shifted away from FP32) yet NLL = 3.3666 < FP32 3.3990 (dNLL = -0.0324) and PPL = 28.9793 < FP32 29.9347. Diagnostics: ||z||_2 shrinks 5.45% (1420.53 → 1343.06), H(p) rises 7.25% (2.8118 → 3.0158), max p falls (0.4005 → 0.3718).
- I 3-bit legacy ACT_EGAMMA_CAL: KL = 0.0469 > 0 (distribution shifted away from FP32) yet NLL = 3.4190 < FP32 3.4435 (dNLL = -0.0245) and PPL = 30.5398 < FP32 31.2965. Diagnostics: ||z||_2 shrinks 6.39% (1394.74 → 1305.66), H(p) rises 8.47% (2.7796 → 3.0150), max p falls (0.4034 → 0.3730).

**Verdict: confirmed on both B and I.** Below-FP32 PPL at positive KL is logit-norm / temperature damping: moderate ||z||_2 shrinkage raises entropy and smooths the tail, lowering test NLL while the distribution moves away from FP32 (KL > 0). The effect is regime-specific: in the extended 2-bit grid the shrinkage goes too far (||z||_2 = 1221.34 on B, 1177.68 on I) and NLL rises back above FP32 (B 3.4741, I 3.5101) while KL stays positive — over-damping no longer helps NLL. FROB_MSE 3-bit shows the same paradox more mildly (B dNLL = -0.0122, I dNLL = -0.0124).

### Q5. Mandatory SOP-27 `T1–T4` False-Bedrock Sieve

- **T1 — prototype/grid-wall bug split:** CONFIRMED and PEELED. On the legacy 2-bit grid (floor 0.65), FROB_MSE, RAW_E_GRAM and GAIN_EGAMMA_GRAM each pin 70/70 blocks at 0.65 on both B and I, yielding byte-identical matrices (pairwise difference count 0) — a grid-wall artifact, not a metric equivalence. Freeing the grid to 0.35–1.00 drops mean alpha to 0.5736–0.5986, removes all 0.35 pins on B (1 pin remains on I ACT), and produces nonzero pairwise differences (15–54 blocks). ACT_EGAMMA_CAL never fully pinned even at the wall (63/70 on B, 66/70 on I at 0.65).
- **T2 — basis/metric swap across Frob / E-Gram / EΓ-Gram / Act-EΓ:** REAL, not a bug. On legacy 3-bit the four metrics give distinct alphas (FROB_MSE flat 0.80 on all 70 blocks; GAIN 0.7900; RAW 0.7886; ACT 0.7529 with a spread 0.65–0.95) and distinct KL (B: 0.0333 / 0.0344 / 0.0372 / 0.0500; I: 0.0355 / 0.0359 / 0.0387 / 0.0469). ACT_EGAMMA_CAL is the outlier basis: highest KL, lowest ||z||_2 (B 1343.06 vs ~1361 for the others). On extended 2-bit all four separate further (pairwise differences 15–54 blocks). Metric choice is consequential and must be reported per-metric.
- **T3 — dual/inversion flip `INV` vs `SURG` & Base vs Instruct:** NO FLIP. INV beats SURG on KL on both models (B 0.1918 vs 0.2181; I 0.1586 vs 0.1895) and on arithmetic correct (B 139 vs 138; I 140 vs 139). B and I replicate each other on this axis; the hypothesized inversion flip does not occur.
- **T4 — explicit certified bedrock vs open boundary:** Certified bedrock = FP32 baselines on both models; 3× R4 byte-identical parity (B `9d20e3ac…32abc`, I `7ff0720a…63594`); all in-suite cache and down-shortcut verifications exactly 0.0. Open boundary = (a) the extended grid still pins 1 block at 0.35 for I ACT_EGAMMA_CAL, so the floor is not proven fully unconstrained there; (b) every 2-bit condition remains above FP32 PPL on both models (best 2-bit PPL: B 31.8304 FROB, I 33.3134 RAW, vs FP32 29.9347 / 31.2965); (c) only 3-bit loss-based clipping dips below FP32 PPL (ACT/FROB/GAIN/RAW on both models). Notably, I extended-2b ACT_EGAMMA_CAL restores FP32 arithmetic accuracy exactly (141/142), while B reaches only 139/142 vs FP32 140/142.
