# [Hone PR #12](https://github.com/Moissanite-Labs/hone/pull/12) · `d6428a68f82ea59f8f32054d3d0567335cdf1523`

|Task · arm|Params|FLOPs at 64|µs at 64|ID %|16|32|64|Shuffled ID / OOD|OOD by seed 17 / 29 / 43|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|A · CoT|30,516|5,096,608|11,011.352|100|100|100|97.14|26.76 / 25.00|98.96 / 99.48 / 98.70|
|A · Direct|30,516|5,918,139|421.135|23.96|26.82|21.09|28.39|24.28 / 26.65|24.74 / 23.70 / 27.86|
|A · GRU|30,764|4,270,000|998.257|25.39|23.70|24.22|25.52|25.33 / 26.74|24.74 / 23.18 / 25.52|
|A · Slots|29,884|3,803,392|1,737.663|100|100|100|100|25.46 / 27.00|100 / 100 / 100|
|A+ · CoT|30,516|11,923,360|12,007.646|8.33|14.32|15.36|21.09|25.46 / 26.04|17.97 / 14.06 / 18.75|
|A+ · Direct|30,516|14,137,531|589.012|23.83|27.34|20.31|28.12|23.76 / 26.30|25.00 / 23.70 / 27.08|
|A+ · GRU|30,764|8,015,280|1,758.283|25.59|25.26|24.74|25.78|24.93 / 26.56|24.48 / 25.00 / 26.30|
|A+ · Slots|29,884|3,803,392|1,761.493|100|100|100|100|25.46 / 27.00|100 / 100 / 100|
|B · CoT|30,516|5,096,608|11,199.246|100|100|100|88.80|23.57 / 24.74|100 / 89.32 / 99.48|
|B · Direct|30,516|5,918,139|442.461|26.76|23.18|26.56|26.04|24.54 / 24.05|24.74 / 26.30 / 24.74|
|B · GRU|30,764|4,270,000|1,038.021|28.65|26.56|24.22|28.65|24.61 / 24.13|25.78 / 26.04 / 27.60|
|B · Slots|29,884|3,838,144|3,351.370|100|100|100|100|24.54 / 24.05|100 / 100 / 100|
|C · CoT|30,516|16,033,280|11,496.401|100|100|100|100|33.98 / 24.65|100 / 100 / 100|
|C · Direct|30,516|12,957,787|548.672|27.47|23.96|25.26|21.88|25.13 / 24.22|25.52 / 21.88 / 23.70|
|C · GRU|30,764|7,547,120|1,659.317|40.04|29.17|22.14|25.00|26.04 / 24.48|25.26 / 24.48 / 26.56|
|C · Slots|29,884|3,803,392|1,743.571|100|22.92|26.30|21.88|25.46 / 24.13|23.18 / 23.18 / 24.74|

Each seed has 128 draws per depth. ID averages 2/4/6/8 and OOD averages 16/32/64. A+ adds 64 conflicting writes. Costs use dense reference FLOPs and median warmed batch-one CPU time per example.
- **Gate 1 failed overall.** A+ WIN at 100% vs 16.93% CoT and 25.26% GRU, 6.38× faster than CoT. Clean A and B miss the ten-point margin over CoT at +0.95 and +3.73 points despite 6.19× and 3.88× speedups.
- **Gate 2 OBSTRUCTION · D* = 9.** Tied through eight. At nine, CoT scored 100% vs slots 62.76% (143 vs 0 exclusive hits). The first discarded word forces a collision for this eight-word store with no prefix reread.
- **Null.** Chance is 25%. Short C shuffled CoT reached 33.98% with a start-word shortcut. Independently permuted ID targets gave 25.98%.
- **Gate 3 PASS.** CPU Inductor captured A+, B and C with zero breaks and max error 2.38 × 10⁻⁷. Seed 17 replayed exactly.
- **Verification.** 12/12 pytest in each of `-I -B`, `-I -O -B` and `-I -B -W error`. Lean 103/103. Study, compilation, null replay and three pytest runs took 101.54 s, peak sampled RSS 1,056,848 KiB.
- **audit-check --safety-scan --include-host-hygiene PASS.** Zero secrets, host paths, caches and bare asserts. WEIGHTS=0.
- **GitHub CI passed** on the recorded commit for both [CPU](https://github.com/Moissanite-Labs/hone/actions/runs/49011465782) and [Lean](https://github.com/Moissanite-Labs/hone/actions/runs/49011465857).
