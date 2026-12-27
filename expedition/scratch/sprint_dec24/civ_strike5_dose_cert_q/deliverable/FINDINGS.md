# DoseCert-Q findings

These are synthetic ODE results. All decimal endpoints below are exact rationals.
Concentrations are in mg/L except glucose, which is in mg/dL. Time is in hours.

## Saturable phenytoin
- With Vd = 50 L, Km = 4 and Vmax = 1/3 mg/(L h), 300 mg/day gives 12 at equilibrium.
- Raising constant input to 400 mg/day predicts 12 × 400/300 = 16 by proportional scaling.
- The nonlinear model gives [19.9443, 19.9445] at 119 h and [20.0554, 20.0556] at 121 h.
- It reaches 20 at exactly 120 h and grows without bound if that input continues.
- Separate maintenance box, 300 mg per 24 h at hour 12 ± 1. The phase interval [13.5, 16.5]
  returns to [13.5238, 16.4827] and all cycles stay in [10.36, 19.81].

## Vancomycin over 24 h
All three use two 1000 mg infusions over 2 h each. MIC = 1 mg/L. AUC units are mg h/L.

| Renal k10 (1/h) | AUC24 | Central peak | Central trough | AUC test |
| --- | --- | --- | --- | --- |
| [0.13, 0.17] | [430.06, 545.66] | [37.58, 39.74] | [7.88, 12.57] | Within [400, 600] |
| 0.15 nominal | [480.56, 497.22] | [38.53, 38.72] | [10.27, 10.32] | Within [400, 600] |
| 0.08 lower corner | [674.70, 691.17] | [44.90, 45.13] | [14.75, 15] | Above 600 |

## Competitive metabolism and glucose
- Over 72 h with inhibitor input [0.49, 0.51], reducing drug 1 input to 0.5 mg/(L h)
  keeps C1 in [10.15, 12.88] and C2 in [0, 12.62]. At 0.75, C1 ends in [24.2095, 24.6576].
- With uncertain meal input, normalized bolus [1, 1.1] keeps G in [89.47, 108.38] for 6 h.
  Bolus [4, 4.2] gives G in [58.29, 62.81] at 2 h, strictly below 70.

## Independent replay
- ACCEPT for 9/9. Mutations killed 58/58 with zero false accepts and zero crashes.
- All three R4 modes emitted identical JSON including the final newline.
- SHA-256 `a7a8de94dc7e6eb6731bbb1a649351d04efb3acf98171c93ae37fc42916c0ad5`
- SHA256SUMS covers 15 files, excluding the manifest itself.
