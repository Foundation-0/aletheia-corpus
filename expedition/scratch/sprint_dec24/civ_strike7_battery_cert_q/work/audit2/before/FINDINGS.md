# BatteryCert-Q findings

All results concern a lumped cell model with illustrative parameters. The independent checker verified every figure in the first three sections.

**Linear model misses a runaway** (cooling cut to 0.2 W/K, 11 W abuse heat, 35 C ambient)
- Linearized peak: at most 359.817 K (86.67 C) for all time, so the linear model reports safe.
- Nonlinear model: past 363.15 K by 18.74 h and past 523.15 K by 28.75 h.
- From 430 K on, cooling at forty times the degraded level cannot stop it. Heating is at least 0.098 K/s, and at least 138 K/s on reaching 523.15 K.

**Safe basin and cooling outage**
- Ambient 15 to 40 C, cooling 6 to 10 W/K, heat 0 to 200 W, start up to 80 C: the cell stays at or below 80 C for all time, 10 K under onset.
- Critical outage (60 W, 35 C ambient): every outage up to 7,440.5 s recovers and every outage from 7,445.5 s runs away. Width 5 s, or 0.067%.
- Recoverable outages can peak at up to 420.86 K, which damages the cell. The longest outage certified to stay below onset is 4,741 s.

**Four-cell pack**
- Thin gap, 8 W/K, mildest corner: cell 2 passes onset by 115 s and 523.15 K by 332 s.
- Barrier, 0.15 to 0.20 W/K, worst case over the box: cells 2 to 4 stay below 341.20 K for all time. Margin to 358.15 K is 16.95 K.
- Stress case, up to 0.27 W/K: below 356.57 K, margin 1.58 K. This is 35% conductance reserve.
- The firewall proof allows any release schedule for cell 1 with total up to 3.6 MJ.

**Verification**
- Checker: 5/5 certificates and the baseline-to-barrier comparison accepted, about 5 s CPU.
- Mutations: 147/147 killed in 260 checker runs, 0 false accepts, 0 crashes, about 16 s CPU.
- Every statement edit was also rejected with digest checks disabled.
- Identical output in three interpreter modes, SHA-256
  `ea2fbc5d30c65c066864230c2d4d103c5d84e03e21a436654de57ce2070363da`.
- Self-review found one checker gap: an onset-free time ending inside a step left part of that step unchecked. It is fixed and has its own mutation.

**Main limits:** simplified kinetics, no venting or fire, no gradients inside a cell, and exact data for the outage bracket. See `THEOREMS.md`, sections 7 and 8.
