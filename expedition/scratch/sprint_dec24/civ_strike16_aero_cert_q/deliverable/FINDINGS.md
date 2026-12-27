# AeroCert-Q results

All verdicts apply to the stated model. State of charge is a fraction of full capacity.

## 1. Static thrust and voltage sag
At 25 kg, charge 3/8 and resistance 23/200 ohm, static surplus is 3671/3924 or (91775/981)%.
The calculation without sag predicts final charge 5452151/16056320. Vertical yaw-locked recovery becomes impossible by 2569753/32768 m.

The baseline cannot sustain 34 V when the flare starts at 2943/256 m. The escape lands with at least 396143884811/1099511627776 charge.
Separate locked hover at 3/20 ohm gives discriminant at most -12460945896385/73014444032 V².

## 2. Survival cliffs
At half charge, the forward escape lands at 2357/16384 ohm and fails at 2359/16384 ohm. Relative width is 2/2359 or (200/2359)%.
All 10 pairs have relative width at most 3/1157 < 1/256. Cutting thrust on electrical failure implies impact at least 3 m/s.

## 3. Reserve across the uncertainty box
All 256 cells pass, including their interiors and 729 distinct corners. Charge savings certified per cell range from 21/512 to 19/256.
Relative savings bounds range from 138/1043 to 117/562, or (13800/1043)% to (5850/281)%.
The escape needs at most 905/2048 across the box. The baseline needs more than 261/512. The gap exceeds 139/2048.

## 4. Necessary power at touchdown
Let P = 52663567124632693974213701/21858196082811796979712 W, the electrical power floor for all admissible trims at nominal mass and density.
At half charge, maximum power transfer gives R <= 2025/(4P). The cutoff tightens this to R <= 374/P ohm.

The escape reaches (2357P/6127616) of that ceiling, above 92%. The box reaches P/2992 of the nominal ceiling, above 80%.
At 23/200 ohm, initial charge must be at least 319447643687830644634665523/1486357333631202194620416000. The escape succeeds at 1157/4096.

## Verification
The pinned and unpinned passes make 1,102,672 and 1,102,668 checks respectively, totalling 2,205,340 per mode.
Both reject 298/298 mutations (100%), including 290 re-signed cases and 29 engine faults. All 9 verifier fault probes, 8 direct guards and 4 dependency checks pass.
All three Python modes match byte for byte. SHA256SUMS covers 10 files.
