# Step 0B · RTX 3080 Laptop GPU · sm_86 · 2026-12-26 · H4=0
**STEP0B_CP_ASYNC_STATIC=FAIL** · Keep deployment halted. Both numerical tests failed despite 404 strict pairs.
One warp copied 2 KiB into SMEM and consumed the full tile in registers. SASS confirmed literal waits 0–7 and zero runtime dispatch.
The original 222 probes retain logical B=8,12,16. At eight pending groups K=7 suffices. Before a ninth issue it waits until at most seven groups remain.
Each distinct kernel had 100 discarded launches and 31 shuffled samples. Identical fit programs 16 and 19 share one median. All 186 blind kernels are distinct.
The unmodified judge fit only the original 36 rows. The C++ verifier accepted all 444 schedules. L=a+b is the hold time.

|Arm|Ports|P,a,b,L|Tick, overhead in cycles|Median %|p90 %|p95 %|Max %|Reversals/pairs|
|---|---|---|---|---|---|---|---|---|
|Static FAIL|separate|1,6,1,7|52.958731580121, 17.161148486566|6.895668174|14.149420083|16.640747497|18.266187486|1/404|
|Full fence control FAIL|shared|1,5,1,6|57.845032594982, 45.297006352544|9.515926204|18.856258422|21.695597689|22.200632091|4/335|

## Silicon speedups and failure isolation
Linear beat both baselines in [all 294 cells](speedups.csv) covering every N=16–64 and B=2–7. The planner used Step 0's fixed separate P=1,a=4,b=1.
Median speedups were **3.122661× linear over naive**, **1.452367× linear over batched fence**, and **2.103519× batched fence over naive**.
At N=64 B=4, linear, batched and naive took 6,698 / 9,851 / 20,725 cycles. At B=7 they took 5,552 / 8,578 / 20,724.
At N=80 B=6 the model favored batch 6 (ID 144) over lag 3 (145), 151 vs 164 ticks. Measured 9,204 vs 8,924 cycles reversed it by **3.137606%**.
[Separate controls](isolation/contrast.csv) reproduced a 3.23% loss. At fixed 512 B sink, widening reads from 512 B to 2 KiB changed batch from 31.30% faster to 1.92% slower.
The full sink and partial last batch pushed the loss past 3%. Complete batches at N=78 and 84 lost only 1.61% and 1.51%.
Copy throughput plateaued by depth 6. N=64 lag 6/7/8/9 took 4,506/4,505/4,490/4,468 cycles. At depth 8 a 512 B sink took 4,403, then 512 B reads cut it to 2,315.
Worst ID 188 had lag 6 at N=96. Doubling B from 6 to 12 reduced predicted ticks from 117 to 102 while both measured 6,630 cycles.
Median relative MAD was 0.0341%. Clocks were unlocked. No hardware counters identify a specific stall. See [method](METHOD.md) and [exact scores](exact_scores.json).

## Exact primary fit and replay
The exact static tick and overhead are T/D and C/D cycles.
```
T=3026925438954424082102226229305247157155345483665365273619390990466260228809832781120613573343484684634057849610454106157331214521550023950872641487880173068256591402748365215279066593600
C=980867844938335328688498856951791989011507255986141834535448676258862058113753812805824814712748017036912658253457266145506854973118234775287033417907516749520593591920536984434410922400
D=57156305459751801476292326036726469521328682493522346130557945229968639075688694318911482589577694238749941399162031056371776138245392532680425733380011766241934512402662363220190481889
```
R4 matched 3/3 stdout files, each exit 1. SHA-256 `47578bcf38e2a9df682d883b48e92d226eea71816e29f2d2d43a477e248d3f51`
Both guarded runs returned `EXIT_VRAM_MIB=2`.
