# CrystalSpinor-0 Stage-1B report

**PARTIAL**

Device cuda. Seeds [101, 202, 303].
L2 uses L1's FFN and token-local Ewald projections, with the bank cleared per token.
Both Q1.15 modes share linear and sphere quantization. They differ at recurrent writes.
Q1.15 uses strict dyadic stores with widened floating-point arithmetic between them.

## Track E

- E0 passed True
- E1 passed True
- E2 passed True
- E3 passed True
- E4 passed True

## Track L

| Arm | Seed | Parameters | Updates T1/T2/T3 | T1 1x/4x BPB | Recall / decoy (fraction) | OOD T3 K=4/8/12 (fraction) |
|---|---:|---:|---|---|---|---|
| L1 | 101 | 815,304 | 7/7/7 | 4.6034 / 4.6029 | 0.1875 / 0.1875 | 0.2500 / 0.2500 / 0.2500 |
| L2 | 101 | 815,304 | 8/8/8 | 4.5700 / 4.5693 | 0.1250 / 0.1250 | 0.2500 / 0.2500 / 0.2500 |
| L3 | 101 | 815,808 | 146/146/146 | 3.3431 / 3.5380 | 0.6875 / 0.1250 | 0.2500 / 0.2500 / 0.2812 |
| L4 | 101 | 815,612 | 7/7/7 | 4.6385 / 4.6385 | 0.0625 / 0.0625 | 0.2500 / 0.2500 / 0.2500 |
| L5 | 101 | 815,304 | 7/7/7 | 4.5969 / 4.5965 | 0.1250 / 0.1250 | 0.2500 / 0.2500 / 0.2500 |
| L1 | 202 | 815,304 | 7/7/7 | 4.5725 / 4.5716 | 0.0000 / 0.0000 | 0.5000 / 0.5000 / 0.5000 |
| L2 | 202 | 815,304 | 8/8/8 | 4.5225 / 4.5222 | 0.0000 / 0.0000 | 0.5000 / 0.5000 / 0.5000 |
| L3 | 202 | 815,808 | 145/145/145 | 3.2538 / 3.3956 | 0.1875 / 0.1875 | 0.2188 / 0.2500 / 0.2188 |
| L4 | 202 | 815,612 | 7/7/7 | 4.5945 / 4.5944 | 0.0000 / 0.0000 | 0.3750 / 0.3750 / 0.3750 |
| L5 | 202 | 815,304 | 7/7/7 | 4.5679 / 4.5661 | 0.0000 / 0.0000 | 0.5000 / 0.5000 / 0.5000 |
| L1 | 303 | 815,304 | 7/7/7 | 4.7147 / 4.7128 | 0.0000 / 0.0000 | 0.4688 / 0.4688 / 0.4688 |
| L2 | 303 | 815,304 | 8/8/8 | 4.6666 / 4.6636 | 0.0000 / 0.0000 | 0.4375 / 0.4375 / 0.4375 |
| L3 | 303 | 815,808 | 146/146/146 | 3.2781 / 3.7108 | 0.3125 / 0.1250 | 0.3750 / 0.2500 / 0.2188 |
| L4 | 303 | 815,612 | 7/7/7 | 4.7311 / 4.7309 | 0.0000 / 0.0000 | 0.3750 / 0.3750 / 0.3750 |
| L5 | 303 | 815,304 | 7/7/7 | 4.7120 / 4.7077 | 0.0000 / 0.0000 | 0.4375 / 0.4375 / 0.4375 |

## Precision and calibration

- L1 / 101 Q1.15 nearest − truncate BPB {'128': 6.535340732582995e-06, '256': 9.97499375010591e-06, '512': 3.0956877155041695e-05}
- L2 / 101 Q1.15 nearest − truncate BPB {'128': -3.0956877150600803e-06, '256': -2.7517224134854246e-06, '512': -1.0318959047239673e-06}
- L3 / 101 Q1.15 nearest − truncate BPB {'128': 0.0, '256': 0.0, '512': 0.0}
- L4 / 101 Q1.15 nearest − truncate BPB {'128': 2.4077571127989472e-06, '256': 1.0318959056121457e-06, '512': 4.815514223821538e-06}
- L5 / 101 Q1.15 nearest − truncate BPB {'128': -1.8918091594599673e-05, '256': -3.7148252586050035e-05, '512': -5.193876056086566e-05}
- L1 / 202 Q1.15 nearest − truncate BPB {'128': 1.8574126293025017e-05, '256': 6.4665476724457e-05, '512': 8.667925603500493e-05}
- L2 / 202 Q1.15 nearest − truncate BPB {'128': 1.7198265087614573e-06, '256': 1.3758612071868015e-06, '512': 3.4396530157465577e-07}
- L3 / 202 Q1.15 nearest − truncate BPB {'128': 0.0, '256': 0.0, '512': 0.0}
- L4 / 202 Q1.15 nearest − truncate BPB {'128': 6.879306034157651e-06, '256': 2.2701709913697243e-05, '512': 6.948099094827853e-05}
- L5 / 202 Q1.15 nearest − truncate BPB {'128': 2.407757111910769e-06, '256': 9.287063146956598e-06, '512': 1.5822403879539593e-05}
- L1 / 303 Q1.15 nearest − truncate BPB {'128': 7.945598469838444e-05, '256': 9.527838857792403e-05, '512': -0.000154440420474522}
- L2 / 303 Q1.15 nearest − truncate BPB {'128': -1.3758612071868015e-06, '256': -6.879306031493115e-07, '512': -3.0956877159482588e-06}
- L3 / 303 Q1.15 nearest − truncate BPB {'128': 0.0, '256': 0.0, '512': 0.0}
- L4 / 303 Q1.15 nearest − truncate BPB {'128': -1.2382750862016678e-05, '256': -1.685429978515174e-05, '512': -3.4740495474139266e-05}
- L5 / 303 Q1.15 nearest − truncate BPB {'128': -2.751722413840696e-05, '256': -3.302066896537781e-05, '512': -5.056289935367886e-05}
- L4 seed 101 held-out Lyapunov matches 0/3 on a 21-point calibration grid.
- L4 seed 202 held-out Lyapunov matches 0/3 on a 21-point calibration grid.
- L4 seed 303 held-out Lyapunov matches 0/3 on a 21-point calibration grid.

## Screening gates

- G1 precision FAIL
- G2 recall FAIL
- G3 bytes FAIL
- G4 phase NOT_EVALUATED
- G5 exit FAIL

## GPU telemetry and teardown

NVML samples 2655, energy 43898.18267682992 J, peak board memory 729.0 MiB.
Post-exit teardown verified True.

## Verified run details

Worker status **PARTIAL**. L1 warmup 2,650.88/80,000 tok/s. 12/15 rows below 300 total updates.
Preflight host guard passed with 2 MiB board memory, zero GPU compute processes and 25,372,880 KiB available RAM. The guard held the sole heavy slot during execution.

The exact FP32 comparison cells and step counts are recorded in the [receipt](../CRYSTALSPINOR_V0_STAGE1B_RECEIPT.md). The [verdict JSON](STAGE1B_VERDICT.json) contains every emitted metric, checkpoint path, fit candidate, held-out result, quantization audit and gate.

**Warmup throughput, input tokens/s.** {'L1': 2650.8767846805495, 'L2': 2994.289808192147, 'L3': 50659.2786905579, 'L4': 2489.854346554659, 'L5': 2630.4830029170175}
**Phase wall time, seconds.** {'warmup': 30.763720601000387, 'track_e': 1.5135175759996855, 'track_l': 504.8573503430007, 'eval': 126.84388994099936, 'teardown': 0.444313759000579}

**Track E.** E0 PASS · E1 PASS · E2 PASS · E3 PASS · E4 PASS

- E0 bit-exact rollback True, whole/stream logit max error 1.1920928955078125e-06 (threshold 1e-05), decision equality True, allocated carry 16392 B, Q1.15 grid-equivalent carry — B.
- E1 bit-exact rollback True, whole/stream logit max error 9.015202522277832e-07 (threshold 1e-05), decision equality True, allocated carry 409608 B, Q1.15 grid-equivalent carry — B.
- E2 static-key bit equality True and read-before-write control detected True.
- E3 bit-exact rollback True, whole/stream logit max error 0.0005499124526977539 (threshold 0.01), decision equality True, allocated carry 409608 B, Q1.15 grid-equivalent carry 204808 B.
- E4 nearest-even → `[-2, -1, 0, 1, 2]`, truncate → `[0, 0, 0, 0, 0]`. Max PCS residual 0.39999998 / 0.80000001 LSB (Δ -0.40000004 LSB). Moving-field γ=0 errors at 8/32/128 steps [0.0025255181552122554, 0.00016149979472106048, 1.0152700851267142e-05].

### Per-seed screening inputs

G1 precision compares each quantized mode with FP32 on the same L1 samples. Values are the largest increases in BPB and decreases in accuracy over the scored cases, in nearest-even / truncate / W4A8 order. G2 recall uses L1 single / L1 four / L2 single / L1 decoy at K=4. G3 shows L1 minus L3 at 128 bytes and L3 minus L1 at 512 bytes. These measurements come from the observed update counts.

| Seed | G1 max BPB loss | G1 max loss (pp) | G2 accuracy | G3 BPB gaps | G4 L1−L4 T3 OOD K12 / L4−L1 512 BPB | G5 L1−L5 OOD K12 / L1 K12−K4 (pp) |
|---:|---|---|---|---|---|---|
| 101 | -4.815514223821538e-06 / -1.4102577370778135e-05 / -0.002411540730397732 | 0.0000 / 0.0000 / 6.2500 | 18.75% / 0% / 12.5% / 18.75% | 1.2603294534282652 / -1.0649182939690194 | 0.00 / 0.035601784589808894 | 0.00 / 0.00 |
| 202 | 4.815514223821538e-06 / -1.6510334482688904e-05 / 0.006174865096578053 | 0 / 0 / 0 | 0% / 6.25% / 0% / 0% | 1.3187244427022229 / -1.1760049838490234 | 12.500 / 0.022775318488459817 | 0.0 / 0.0 |
| 303 | -3.4396530175229145e-06 / 0.00014928094094823763 / -0.004370079158424467 | 0 / 0 / 6.25000 | 0% / 18.75% / 0% / 0% | 1.4365593878367822 / -1.002046940258405 | 9.37500 / 0.01802137405331017 | 3.12500 / 0.00000 |

### Q1.15 inner recurrence

BPB and residual deltas are signed nearest-even minus truncate. PCS and Ewald maximum residuals are in LSB, shown as nearest-even / truncate / difference. Learned sticking counts are nearest-even code 1 / code 2 / truncate code 1 / code 2 / sampled rates, evaluated on the live rates from each trajectory. The L3 Transformer has no PCS or Ewald recurrent stores.

| Arm | Seed | Δ BPB at 128 / 256 / 512 | PCS residual / Δ | Ewald residual / Δ | Sticking, nearest run | Sticking, truncate run |
|---|---:|---|---|---|---|---|
| L1 | 101 | 6.535340732582995e-06 / 9.97499375010591e-06 / 3.0956877155041695e-05 | 0.5 / 0.9999923706054688 / -0.49999237060546875 | 7030.6015625 / 7010.84375 / 19.7578125 | 6541942 / 1459713 / 0 / 0 / 26214400 | 6538495 / 1457924 / 0 / 0 / 26214400 |
| L1 | 202 | 1.8574126293025017e-05 / 6.4665476724457e-05 / 8.667925603500493e-05 | 0.5 / 0.9999885559082031 / -0.4999885559082031 | 9565.8359375 / 9566.0078125 / -0.171875 | 8821440 / 1522273 / 0 / 0 / 26214400 | 8812754 / 1520515 / 0 / 0 / 26214400 |
| L1 | 303 | 7.945598469838444e-05 / 9.527838857792403e-05 / -0.000154440420474522 | 0.5 / 0.9999847412109375 / -0.4999847412109375 | 6279.82421875 / 6279.1640625 / 0.66015625 | 11049342 / 1907311 / 0 / 0 / 26214400 | 11036426 / 1905062 / 0 / 0 / 26214400 |
| L2 | 101 | -3.0956877150600803e-06 / -2.7517224134854246e-06 / -1.0318959047239673e-06 | 0.5 / 0.9999923706054688 / -0.49999237060546875 | — / — / — | 7468981 / 1459251 / 0 / 0 / 26214400 | 7468963 / 1459244 / 0 / 0 / 26214400 |
| L2 | 202 | 1.7198265087614573e-06 / 1.3758612071868015e-06 / 3.4396530157465577e-07 | 0.5 / 0.9999923706054688 / -0.49999237060546875 | — / — / — | 6038485 / 1084307 / 0 / 0 / 26214400 | 6038481 / 1084310 / 0 / 0 / 26214400 |
| L2 | 303 | -1.3758612071868015e-06 / -6.879306031493115e-07 / -3.0956877159482588e-06 | 0.5 / 0.9999923706054688 / -0.49999237060546875 | — / — / — | 7651425 / 2029664 / 0 / 0 / 26214400 | 7651394 / 2029671 / 0 / 0 / 26214400 |
| L3 | 101 | 0.0 / 0.0 / 0.0 | — / — / — | — / — / — | — / — / — / — / — | — / — / — / — / — |
| L3 | 202 | 0.0 / 0.0 / 0.0 | — / — / — | — / — / — | — / — / — / — / — | — / — / — / — / — |
| L3 | 303 | 0.0 / 0.0 / 0.0 | — / — / — | — / — / — | — / — / — / — / — | — / — / — / — / — |
| L4 | 101 | 2.4077571127989472e-06 / 1.0318959056121457e-06 / 4.815514223821538e-06 | 0.5 / 10636.44140625 / -10635.94140625 | 7695.60546875 / 7672.734375 / 22.87109375 | 15238 / 869 / 0 / 0 / 26214400 | 15408 / 872 / 0 / 0 / 26214400 |
| L4 | 202 | 6.879306034157651e-06 / 2.2701709913697243e-05 / 6.948099094827853e-05 | 11096.95703125 / 11791.2265625 / -694.26953125 | 6293.27734375 / 6300.7578125 / -7.48046875 | 5077 / 498 / 0 / 0 / 26214400 | 5016 / 495 / 0 / 0 / 26214400 |
| L4 | 303 | -1.2382750862016678e-05 / -1.685429978515174e-05 / -3.4740495474139266e-05 | 11975.58984375 / 11988.78515625 / -13.1953125 | 5998.18359375 / 5993.07421875 / 5.109375 | 194 / 11 / 0 / 0 / 26214400 | 191 / 12 / 0 / 0 / 26214400 |
| L5 | 101 | -1.8918091594599673e-05 / -3.7148252586050035e-05 / -5.193876056086566e-05 | 0.615234375 / 0.9999847412109375 / -0.3847503662109375 | 8135.6484375 / 8138.3125 / -2.6640625 | 7167014 / 1544363 / 0 / 0 / 26214400 | 7162494 / 1543072 / 0 / 0 / 26214400 |
| L5 | 202 | 2.407757111910769e-06 / 9.287063146956598e-06 / 1.5822403879539593e-05 | 0.73046875 / 0.9999923706054688 / -0.26952362060546875 | 9856.64453125 / 9852.08984375 / 4.5546875 | 9904562 / 1456462 / 0 / 0 / 26214400 | 9897122 / 1453472 / 0 / 0 / 26214400 |
| L5 | 303 | -2.751722413840696e-05 / -3.302066896537781e-05 / -5.056289935367886e-05 | 0.5 / 0.9999923706054688 / -0.49999237060546875 | 6796.51953125 / 6796.48828125 / 0.03125 | 9416539 / 1490638 / 0 / 0 / 26214400 | 9414103 / 1489183 / 0 / 0 / 26214400 |

**Pow2 linear stores.** Max residual 0.5 LSB, 0 saturations and 0 nonfinite values among 47,130,120,696 audited values.
- linear_bias max 0.5 LSB, 0 saturated, 0 nonfinite, 48888 values across 24 mode/arm/seed audits.
- linear_input max 0.5 LSB, 0 saturated, 0 nonfinite, 26548346880 values across 30 mode/arm/seed audits.
- linear_output max 0.5 LSB, 0 saturated, 0 nonfinite, 20558807040 values across 30 mode/arm/seed audits.
- linear_weight max 0.5 LSB, 0 saturated, 0 nonfinite, 22917888 values across 30 mode/arm/seed audits.

Saturation counts track pre-store values outside the representable interval.

| Rounding | Boundary | Peak pre-store magnitude | Max residual (LSB) | Saturated | Nonfinite | Values |
|---|---|---:|---:|---:|---:|---:|
| nearest-even | ewald_store | 1.3008009195327759 | 9856.64453125 | 13324155 | 0 | 22649241600 |
| nearest-even | linear_bias | 1.653493881225586 | 0.5 | 0 | 0 | 24444 |
| nearest-even | linear_input | 212.81385803222656 | 0.5 | 0 | 0 | 13274173440 |
| nearest-even | linear_output | 81.02239990234375 | 0.5 | 0 | 0 | 10279403520 |
| nearest-even | linear_weight | 0.3531056046485901 | 0.5 | 0 | 0 | 11458944 |
| nearest-even | pcs_store | 1.3654659986495972 | 11975.58984375 | 230 | 532 | 1258291200 |
| nearest-even | sphere_anchor | 0.9999980330467224 | 0.5 | 1015 | 0 | 108527616 |
| nearest-even | sphere_ewald_out | 1.0 | 1.0 | 125795 | 0 | 943718400 |
| nearest-even | sphere_ewald_value | 1.0 | 1.0 | 14311 | 0 | 943718400 |
| nearest-even | sphere_exit | 1.0000146627426147 | 1.48046875 | 1013 | 0 | 139751424 |
| nearest-even | sphere_mixer | 1.0 | 1.0 | 28538 | 0 | 1935360000 |
| nearest-even | sphere_pcs | 1.0000001192092896 | 1.00390625 | 13472 | 0 | 943718400 |
| nearest-even | sphere_workspace | 1.0 | 1.0 | 12906 | 0 | 943718400 |
| truncate | ewald_store | 1.3006619215011597 | 9852.08984375 | 13200270 | 0 | 22649241600 |
| truncate | linear_bias | 1.653493881225586 | 0.5 | 0 | 0 | 24444 |
| truncate | linear_input | 212.81385803222656 | 0.5 | 0 | 0 | 13274173440 |
| truncate | linear_output | 81.02239990234375 | 0.5 | 0 | 0 | 10279403520 |
| truncate | linear_weight | 0.3531056046485901 | 0.5 | 0 | 0 | 11458944 |
| truncate | pcs_store | 1.3658686876296997 | 11988.78515625 | 626 | 1876 | 1258291200 |
| truncate | sphere_anchor | 0.9999980330467224 | 0.5 | 1015 | 0 | 108527616 |
| truncate | sphere_ewald_out | 1.0 | 1.0 | 125204 | 0 | 943718400 |
| truncate | sphere_ewald_value | 1.0 | 1.0 | 14244 | 0 | 943718400 |
| truncate | sphere_exit | 1.000014305114746 | 1.46875 | 980 | 0 | 139751424 |
| truncate | sphere_mixer | 1.0 | 1.0 | 28385 | 0 | 1935360000 |
| truncate | sphere_pcs | 1.0000001192092896 | 1.0 | 14747 | 0 | 943718400 |
| truncate | sphere_workspace | 1.0 | 1.0 | 12913 | 0 | 943718400 |

### Lyapunov calibration and exit placement

L4 21-point calibration covered 3/3 seeds. Among 9 measured held-out pairs, 0 met the absolute 0.02 tolerance and 0 met that tolerance with both rates negative. Nine held-out pairs were scheduled.

| Seed | Task | Fit L1 λ | Selected settings | Held-out L1 λ | Held-out L4 λ | Absolute gap | Contractive match | 2.5× finite L1 / L4 |
|---:|---|---:|---|---:|---:|---:|---|---|
| 101 | T1 | -2.406864008650315 | dt=1.414213562373095 / alpha_scale=2.82842712474619 | -2.4115995626436293 | -2.867958125751491 | 0.4563585631078615 | False | True / True |
| 101 | T2 | -2.406864008650315 | dt=1.414213562373095 / alpha_scale=2.82842712474619 | -2.4802201687150944 | -2.8620773182105026 | 0.38185714949540817 | False | True / True |
| 101 | T3 | -2.406864008650315 | dt=1.414213562373095 / alpha_scale=2.82842712474619 | -2.2479460075759214 | -2.877886707118848 | 0.6299406995429266 | False | True / True |
| 202 | T1 | -2.0292337869038173 | dt=1.681792830507429 / alpha_scale=3.363585661014858 | -2.1749019156659086 | -2.8598984256713185 | 0.6849965100054098 | False | True / True |
| 202 | T2 | -2.0292337869038173 | dt=1.681792830507429 / alpha_scale=3.363585661014858 | -2.297102844881696 | -2.8546622700500093 | 0.5575594251683134 | False | True / True |
| 202 | T3 | -2.0292337869038173 | dt=1.681792830507429 / alpha_scale=3.363585661014858 | -2.127811634904482 | -2.8753685484300546 | 0.7475569135255724 | False | True / True |
| 303 | T1 | -1.891714618792955 | dt=2.8284271247461903 / alpha_scale=5.656854249492381 | -1.4893237555398804 | -2.8589815602355575 | 1.369657804695677 | False | True / True |
| 303 | T2 | -1.891714618792955 | dt=2.8284271247461903 / alpha_scale=5.656854249492381 | -1.9327683851612958 | -2.858709123368369 | 0.9259407382070732 | False | True / True |
| 303 | T3 | -1.891714618792955 | dt=2.8284271247461903 / alpha_scale=5.656854249492381 | -1.8064223149072993 | -2.8774920018446783 | 1.071069686937379 | False | True / True |

L1 − L5 T3 OOD K12 / ID K4 deltas in percentage points by seed (101 0.00/0.000 · 202 0.0/0.00 · 303 3.12500/-3.12500).

### Board telemetry and teardown

66.090480 W mean, 80.020000 W peak, 43898.182677 J (12.19393963 Wh), 729 MiB peak VRAM, 667.367 s supervised GPU wall time (664.213 s NVML sample span, 2655 samples).
PyTorch 0 B allocated / 0 B reserved, post-exit `nvidia-smi` 2 MiB and 0 compute PIDs. Independent repeat 2 MiB / 0 compute PIDs. Stage-1 SHA-256 matched.
PyTorch measured peaks 249580544 B allocated and 528482304 B reserved.

### Matrix coverage

15/15 arm/seed rows and 900/900 evaluation cells were recorded across all four modes and registered cases/depths.
