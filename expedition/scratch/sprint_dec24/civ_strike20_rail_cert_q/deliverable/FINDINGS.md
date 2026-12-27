# RailCert-Q findings

A 200 m train approaches 250 m of slippery rail at 40 m/s. Its front starts 447 m behind the lead train's rear. A constant-deceleration calculation predicts 167565599/1215477 m of clearance, about 138 m. With full regeneration, the follower hits the lead train.

## 1. Why more regeneration can lengthen a stop
On a 1/2 ohm feeder with no nearby load, the line trips between 73/64 and 149/128 s. The air brake waits 3/2 s and builds over 1 s. With patch friction 3/50, the follower needs at least 17843/16 m to stop. Its projected clearance is at most -61451623/2160848 m.

Capping electrical injection at 25130000/29 W and blending in friction keeps at least 305/8 m between the trains. The trip costs at least 1065/16 m on the same track.

## 2. Where clearance crosses 10 m

| Variable | Fails | Clears | Relative width |
|---|---|---|---|
| Patch friction, capped | 9749/204800 | 9779/204800 | 30/9779 |
| Initial gap in metres, full regeneration | 971/2 | 486 | 1/972 |
| Feeder resistance in ohms, 4 MW load | 351/2048 | 175/1024 | 1/351 |

Friction and gap give continuous crossings. Both gap runs trip. Only resistance switches the trip on, taking clearance from above 38 m to below -42 m at the two endpoints. Dividing each difference by the larger endpoint gives a width below 1/256.

## 3. Coordinated braking across 128 cells

The controller uses at most 9/10 of available adhesion, never trips and stops within 17639/16 m. The fixed-obstacle rule gives at least 2304000/20999 trains per hour at line speed. The fractions are lower bounds in every cell. Percentages give conservative decimal equivalents.

| Uncoordinated baseline | Throughput gain | Net cycle energy saved |
|---|---|---|
| Uniform patch braking | 511/1991 (25.66%) | 67930725/201792904 (33.66%) |
| Full regeneration with trip | 247/9228 (2.67%) | 83797233/162746000 (51.48%) |

## 4. Necessary headway and brake heat
The minimum headway required for a whole cell has a lower bound ranging from 16451/640 to 1903/64 s (about 25.70 to 29.73 s). The controller reaches fractions of these throughput ceilings from 17851/19754 to 17519/19028 (about 90.37% to 92.07%).

At 220 t, friction 1/20 and grade parameter 1/125, stopping within 17639/16 m without a neighbour costs at least 6891496933403/62504000 kJ in brake heat (over 58% of initial kinetic energy). The coordinated controller costs at most 7525863321/125008 kJ.

With a 4 MW neighbour and 3/5 ohm feeder, even stops within 5% of the shortest possible stop dissipate at least 4595260680533/250016000 kJ (over 9.66%). These bounds use the passive braking model in `README.md`.
