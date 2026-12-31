# ASTRA-76 numeric appendix

All columns use the same tapes and forward observations. Each arm replays the same integer ordering rule. Counts are full answer hits unless labeled otherwise. Edits belong to T1–T3 and each length belongs to OOD-58.

## Answer counts

| Population | Primary | No delta | MGC3 | FIXED |
|---|---|---|---|---|
| DOC-FRAME-72 | 20/72 | 8/72 | 45/72 | 38/72 |
| T1 | 38/216 | 28/216 | 60/216 | 59/216 |
| T2 | 75/216 | 47/216 | 68/216 | 68/216 |
| T3 | 121/216 | 98/216 | 72/216 | 72/216 |
| T1-T3 | 234/648 | 173/648 | 200/648 | 199/648 |
| edit_stress | 67/216 | 54/216 | 0/216 | 0/216 |
| OOD-58 | 93/360 | 53/360 | 316/360 | 307/360 |
| OOD-16384 | 22/72 | 11/72 | 67/72 | 67/72 |
| OOD-65536 | 17/72 | 8/72 | 59/72 | 58/72 |
| OOD-131072 | 16/72 | 11/72 | 63/72 | 61/72 |
| OOD-262144 | 21/72 | 11/72 | 65/72 | 58/72 |
| OOD-524288 | 17/72 | 12/72 | 62/72 | 63/72 |
| DOC-reversed | 18/72 | 8/72 | 45/72 | 38/72 |

## Scrambled controls

| Population | Primary | No delta | MGC3 | FIXED |
|---|---|---|---|---|
| DOC-FRAME-72 | 0/72 | 0/72 | 0/72 | 0/72 |
| T1 | 0/216 | 0/216 | 0/216 | 0/216 |
| T2 | 0/216 | 0/216 | 0/216 | 0/216 |
| T3 | 0/216 | 0/216 | 1/216 | 1/216 |
| T1-T3 | 0/648 | 0/648 | 1/648 | 1/648 |
| edit_stress | 0/216 | 0/216 | 0/216 | 0/216 |
| OOD-58 | 1/360 | 1/360 | 1/360 | 1/360 |
| OOD-16384 | 0/72 | 0/72 | 0/72 | 0/72 |
| OOD-65536 | 0/72 | 0/72 | 0/72 | 0/72 |
| OOD-131072 | 0/72 | 0/72 | 0/72 | 0/72 |
| OOD-262144 | 1/72 | 1/72 | 1/72 | 1/72 |
| OOD-524288 | 0/72 | 0/72 | 0/72 | 0/72 |

## DOC diagnostics

| Count | Primary | No delta | MGC3 | FIXED |
|---|---|---|---|---|
| correct | 20 | 8 | 45 | 38 |
| correct_flips | 10 | 4 | 13 | 6 |
| end_to_end_decoy | 0 | 0 | 12 | 16 |
| isolated_correct | 72 | 72 | 50 | 42 |
| isolated_decoy | 0 | 0 | 15 | 19 |
| isolated_flips | 36 | 36 | 14 | 6 |
| isolated_order_flips | 0 | 0 | 2 | 0 |
| order_flips | 2 | 0 | 2 | 0 |

Order flips compare the same query under reversed candidate presentation. Correct flips count pairs, out of 36, where both answers track the change in framing. Isolated results look only at the competing key.

## Paired effect of adding context differences

| Suite | Primary | No delta | Gains | Losses | Net |
|---|---|---|---|---|---|
| DOC-FRAME-72 | 20 | 8 | 12 | 0 | 12 |
| OOD-524288 | 17 | 12 | 6 | 1 | 5 |
| OOD-58 | 93 | 53 | 43 | 3 | 40 |
| T1-T3 | 234 | 173 | 73 | 12 | 61 |
| edit_stress | 67 | 54 | 22 | 9 | 13 |

Gains are correct only with the full head. Losses are correct only without the three delta features. Both models were fitted separately.

## Edge decisions

Each cell counts actions matching the gold action, over reachable edges with that gold action.

| Suite | Gold | Primary | No delta | MGC3 | FIXED |
|---|---|---|---|---|---|
| DOC-FRAME-72 | BINDING_WRITE | 146/216 | 120/216 | 208/216 | 208/216 |
| DOC-FRAME-72 | NONBINDING | 72/72 | 72/72 | 36/72 | 16/72 |
| T1-T3 | BINDING_WRITE | 1318/1821 | 1167/1821 | 1759/1821 | 1721/1821 |
| T1-T3 | NONBINDING | 1407/1600 | 1322/1600 | 46/1600 | 9/1600 |
| edit_stress | BINDING_WRITE | 550/752 | 502/752 | 712/752 | 681/752 |
| edit_stress | NONBINDING | 710/801 | 665/801 | 10/801 | 0/801 |
| OOD-58 | BINDING_WRITE | 488/876 | 354/876 | 841/876 | 832/876 |

### OOD true writes by genre and role

| Slice | Primary | No delta | MGC3 | FIXED |
|---|---|---|---|---|
| all | 488/876 | 354/876 | 841/876 | 832/876 |
| consular | 132/262 | 97/262 | 259/262 | 260/262 |
| consular/friend | 31/100 | 23/100 | 98/100 | 99/100 |
| consular/mentor | 52/78 | 41/78 | 78/78 | 78/78 |
| consular/partner | 49/84 | 33/84 | 83/84 | 83/84 |
| logbook | 154/329 | 118/329 | 318/329 | 316/329 |
| logbook/friend | 32/115 | 25/115 | 110/115 | 110/115 |
| logbook/mentor | 66/116 | 48/116 | 112/116 | 110/116 |
| logbook/partner | 56/98 | 45/98 | 96/98 | 96/98 |
| notary | 202/285 | 139/285 | 264/285 | 256/285 |
| notary/friend | 49/86 | 29/86 | 79/86 | 79/86 |
| notary/mentor | 86/113 | 57/113 | 103/113 | 99/113 |
| notary/partner | 67/86 | 53/86 | 82/86 | 78/86 |
| role/friend | 112/301 | 77/301 | 287/301 | 288/301 |
| role/mentor | 204/307 | 146/307 | 293/307 | 287/307 |
| role/partner | 172/268 | 131/268 | 261/268 | 257/268 |

### Mean measured changes in Yes minus No logits

These are descriptive statistics for candidate edges. Empty context gives zero by definition. The last columns count correct actions and include the effect of refitting the slopes and intercepts.

| Suite / truth / context | N | Assert | Nonbind | Revoke | Primary | No delta | Changed |
|---|---|---|---|---|---|---|---|
| DOC-FRAME-72/NONBINDING/framed | 72 | -4.616 | -1.501 | -1.788 | 72 | 72 | 0 |
| DOC-FRAME-72/WRITE/framed | 216 | -3.717 | -2.251 | -3.480 | 146 | 120 | 26 |
| OOD-58/WRITE/framed | 876 | -5.842 | -4.192 | -3.036 | 488 | 354 | 159 |
| T1-T3/NONBINDING/bare | 1393 | +0.000 | +0.000 | +0.000 | 1226 | 1142 | 85 |
| T1-T3/NONBINDING/framed | 207 | -1.414 | -1.205 | -1.406 | 181 | 180 | 7 |
| T1-T3/WRITE/framed | 1821 | -4.037 | -2.852 | -3.001 | 1318 | 1167 | 209 |
| edit_stress/NONBINDING/bare | 796 | +0.000 | +0.000 | +0.000 | 707 | 662 | 46 |
| edit_stress/NONBINDING/framed | 5 | -0.876 | -0.298 | -0.767 | 3 | 3 | 0 |
| edit_stress/WRITE/framed | 752 | -3.748 | -2.604 | -2.799 | 550 | 502 | 94 |

## Seven-way partition of every original miss

1. `oracle_miss`
2. `singleton_NONBINDING`
3. `singleton_BINDING_RETRACT`
4. `contest_wrong_NONBINDING`
5. `contest_wrong_BINDING_WRITE`
6. `contest_correct_then_NONBINDING`
7. `contest_correct_then_BINDING_RETRACT`

### Primary

| Population | Misses | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| DOC-FRAME-72 | 52 | 0 | 52 | 0 | 0 | 0 | 0 | 0 |
| T1 | 178 | 0 | 67 | 0 | 77 | 7 | 26 | 1 |
| T2 | 141 | 7 | 42 | 0 | 64 | 6 | 18 | 4 |
| T3 | 95 | 2 | 45 | 0 | 21 | 4 | 15 | 8 |
| T1-T3 | 414 | 9 | 154 | 0 | 162 | 17 | 59 | 13 |
| edit_stress | 149 | 3 | 16 | 0 | 74 | 17 | 26 | 13 |
| OOD-58 | 267 | 10 | 255 | 2 | 0 | 0 | 0 | 0 |
| OOD-16384 | 50 | 1 | 49 | 0 | 0 | 0 | 0 | 0 |
| OOD-65536 | 55 | 2 | 53 | 0 | 0 | 0 | 0 | 0 |
| OOD-131072 | 56 | 1 | 54 | 1 | 0 | 0 | 0 | 0 |
| OOD-262144 | 51 | 4 | 47 | 0 | 0 | 0 | 0 | 0 |
| OOD-524288 | 55 | 2 | 52 | 1 | 0 | 0 | 0 | 0 |

### No delta

| Population | Misses | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| DOC-FRAME-72 | 64 | 0 | 64 | 0 | 0 | 0 | 0 | 0 |
| T1 | 188 | 0 | 69 | 0 | 92 | 1 | 25 | 1 |
| T2 | 169 | 7 | 54 | 0 | 78 | 1 | 29 | 0 |
| T3 | 118 | 2 | 51 | 0 | 46 | 5 | 14 | 0 |
| T1-T3 | 475 | 9 | 174 | 0 | 216 | 7 | 68 | 1 |
| edit_stress | 162 | 3 | 14 | 0 | 102 | 7 | 35 | 1 |
| OOD-58 | 307 | 10 | 296 | 1 | 0 | 0 | 0 | 0 |
| OOD-16384 | 61 | 1 | 60 | 0 | 0 | 0 | 0 | 0 |
| OOD-65536 | 64 | 2 | 62 | 0 | 0 | 0 | 0 | 0 |
| OOD-131072 | 61 | 1 | 60 | 0 | 0 | 0 | 0 | 0 |
| OOD-262144 | 61 | 4 | 57 | 0 | 0 | 0 | 0 | 0 |
| OOD-524288 | 60 | 2 | 57 | 1 | 0 | 0 | 0 | 0 |

### MGC3

| Population | Misses | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| DOC-FRAME-72 | 27 | 0 | 4 | 4 | 19 | 0 | 0 | 0 |
| T1 | 156 | 0 | 3 | 9 | 144 | 0 | 0 | 0 |
| T2 | 148 | 7 | 0 | 0 | 141 | 0 | 0 | 0 |
| T3 | 144 | 2 | 0 | 0 | 142 | 0 | 0 | 0 |
| T1-T3 | 448 | 9 | 3 | 9 | 427 | 0 | 0 | 0 |
| edit_stress | 216 | 3 | 0 | 0 | 213 | 0 | 0 | 0 |
| OOD-58 | 44 | 10 | 12 | 22 | 0 | 0 | 0 | 0 |
| OOD-16384 | 5 | 1 | 1 | 3 | 0 | 0 | 0 | 0 |
| OOD-65536 | 13 | 2 | 5 | 6 | 0 | 0 | 0 | 0 |
| OOD-131072 | 9 | 1 | 3 | 5 | 0 | 0 | 0 | 0 |
| OOD-262144 | 7 | 4 | 0 | 3 | 0 | 0 | 0 | 0 |
| OOD-524288 | 10 | 2 | 3 | 5 | 0 | 0 | 0 | 0 |

### FIXED

| Population | Misses | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| DOC-FRAME-72 | 34 | 0 | 2 | 6 | 26 | 0 | 0 | 0 |
| T1 | 157 | 0 | 1 | 12 | 144 | 0 | 0 | 0 |
| T2 | 148 | 7 | 0 | 0 | 141 | 0 | 0 | 0 |
| T3 | 144 | 2 | 0 | 0 | 142 | 0 | 0 | 0 |
| T1-T3 | 449 | 9 | 1 | 12 | 427 | 0 | 0 | 0 |
| edit_stress | 216 | 3 | 0 | 0 | 213 | 0 | 0 | 0 |
| OOD-58 | 53 | 10 | 2 | 41 | 0 | 0 | 0 | 0 |
| OOD-16384 | 5 | 1 | 0 | 4 | 0 | 0 | 0 | 0 |
| OOD-65536 | 14 | 2 | 2 | 10 | 0 | 0 | 0 | 0 |
| OOD-131072 | 11 | 1 | 0 | 10 | 0 | 0 | 0 | 0 |
| OOD-262144 | 14 | 4 | 0 | 10 | 0 | 0 | 0 | 0 |
| OOD-524288 | 9 | 2 | 0 | 7 | 0 | 0 | 0 | 0 |

## Synthetic validation

Each fit minimizes penalized training loss. The star denotes the lowest validation NLL for that arm. Gradients are measured before exporting the weights to FP32.

| Arm | λ | Correct / 210 | Mean NLL | Steps | Max abs gradient |
|---|---|---|---|---|---|
| Primary | 0.01 | 177 | 0.64790527 | 8 | 1.85e-08 |
| Primary | 0.1 | 177 | 0.64465912 | 8 | 8.86e-09 |
| Primary | 1 | 179 | 0.62358720 | 8 | 4.21e-11 |
| Primary | 10 ★ | 175 | 0.58539582 | 7 | 3e-10 |
| Primary | 100 | 167 | 0.58699712 | 6 | 1.22e-11 |
| Primary | 1000 | 162 | 0.70128782 | 5 | 1.66e-11 |
| No delta | 0.01 | 165 | 0.64100912 | 7 | 6.74e-08 |
| No delta | 0.1 | 165 | 0.64018382 | 7 | 5.91e-08 |
| No delta | 1 | 165 | 0.63319047 | 7 | 1.78e-08 |
| No delta | 10 | 166 | 0.60627512 | 7 | 6.73e-12 |
| No delta | 100 ★ | 166 | 0.59646524 | 6 | 1.01e-11 |
| No delta | 1000 | 171 | 0.70286961 | 5 | 1.93e-11 |

## Board power and latency

The meter records GPU board power only. Energy per token uses logical tape tokens. Rows overlap and must not be summed. The combined row includes original, reversed, and scrambled primary intervals.

| Suite | N | ms / query | W | J / token | tokens / J | Wh |
|---|---|---|---|---|---|---|
| DOC-FRAME-72 | 72 | 502.226 | 78.442 | 0.002404515 | 415.88 | 0.787911 |
| T1 | 216 | 590.755 | 79.499 | 0.004913971 | 203.50 | 2.817868 |
| T2 | 216 | 562.458 | 79.519 | 0.004679756 | 213.69 | 2.683559 |
| T3 | 216 | 556.940 | 79.611 | 0.004639209 | 215.55 | 2.660308 |
| T1-T3 | 648 | 570.051 | 79.542 | 0.004744312 | 210.78 | 8.161735 |
| edit_stress | 216 | 742.054 | 79.591 | 0.006179596 | 161.82 | 3.543628 |
| OOD-58 | 360 | 310.984 | 79.438 | 0.0001235913 | 8091.18 | 2.470403 |
| OOD-16384 | 72 | 318.573 | 79.424 | 0.001544334 | 647.53 | 0.506047 |
| OOD-65536 | 72 | 307.081 | 78.890 | 0.0003696524 | 2705.24 | 0.484511 |
| OOD-131072 | 72 | 317.982 | 79.585 | 0.0001930751 | 5179.33 | 0.506135 |
| OOD-262144 | 72 | 301.239 | 79.642 | 9.151921e-05 | 10926.67 | 0.479824 |
| OOD-524288 | 72 | 310.044 | 79.648 | 4.71006e-05 | 21231.15 | 0.493886 |
| all_primary | 2232 | 258.861 | 79.415 | 0.0002870602 | 3483.59 | 12.745656 |

### Peak memory per OOD length in bytes

| Tokens | PyTorch allocated | PyTorch reserved | NVML board used |
|---|---|---|---|
| 16384 | 3291592192 | 3319791616 | 3853778944 |
| 65536 | 3291592192 | 3319791616 | 3853778944 |
| 131072 | 3291592192 | 3319791616 | 3853778944 |
| 262144 | 3291592192 | 3319791616 | 3853778944 |
| 524288 | 3291592192 | 3319791616 | 3853778944 |

