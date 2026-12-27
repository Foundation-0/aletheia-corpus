# GeoCert-Q results

The model follows a geothermal well pair for 3,650 days. Energy and power below are electrical, after pumping. Percentage lower bounds are truncated down.

## 1. A pressure check misses slip

At 45 kg/s the constant viscosity screen gives an upper bound on Coulomb failure stress of −2601/2048 MPa. Positive stress means slip in this model. Coupled stress stays negative through day 198621/128, becomes positive by day 1614547/1024 and ends at or above 1369/1024 MPa.

Cooling adds [4125/2048, 8281/4096] MPa at the end. The change in fault pressure from viscosity adds [607/1024, 1225/2048] MPa. With viscosity alone, stress stays at or below −43/64 MPa.

## 2. Slip brackets

Each row changes one input. Width is the absolute difference divided by the larger endpoint. All widths stay below 1/256 even using the smaller denominator.

| Input | Safe | Slip | Width |
| --- | --- | --- | --- |
| Friction | 1231/2048 | 615/1024 | 1/1231 |
| Injection (kg/s) | 7861/256 | 126019/4096 | 243/126019 |
| Permeability factor | 2107/2048 | 2099/2048 | 8/2107 |

## 3. Output across 128 closed cells

The cells cover 100% of the box, with volume 3/78125. Against 83/4 kg/s, the active taper gains at least 49,974 MWh and 2623/5000 (52.46%) in every cell. Its continuous output is at least 969/1024 MW.

The balanced taper keeps reservoir overpressure at or below zero. It delivers at least 1823/2048 MW and gains at least 40,552 MWh and 4257/10000 (42.57%). All three plans keep stress at or below −217/4096 MPa, injection pressure at or below 33655/4096 MPa and production temperature at or above 307355/2048 °C.

## 4. Limits on all admissible schedules

The adverse, nominal and favourable ceilings are 173,052, 189,039 and 204,339 MWh. At those points the active plan reaches at least 36922/43263 (85.34%), 159103/189039 (84.16%) and 166831/204339 (81.64%) of the respective ceilings.

Across the box the active and balanced plans reach at least 145219/204339 (71.06%) and 135796/204339 (66.45%) of the uniform ceiling. Against the ceiling on guaranteed output, the fractions are 145219/173052 (83.91%) and 33949/43263 (78.47%).

## Verification
The pinned run passed 1,676,401 checks over 117 trajectories, 47,272 steps, 1,134,528 face tests and 66 dual bounds covering 6,102 rectangles. The suite detected 281/281 cases pinned and 281/281 unpinned (100% each).
All three Python modes reproduced identical files and reports. SHA256SUMS covers 12 files.
