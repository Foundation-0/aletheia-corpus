# Step 0 · RTX 3080 Laptop GPU · 2026-12-26 · H4=0
**STEP0_CP_ASYNC=FAIL · STEP0_PCIE=PASS · KILL_GATE_TRIPPED / MODEL_MISMATCH on CP**
Keep CP deployment halted. PCIe passed both numerical tests under the measured conditions.
GPU sm_86, 48 SMs, asyncEngineCount=2, 8192 MiB, 32 shared banks × 4 B, CUDA 13.4, driver 615.78.08.
CUDA clock attribute 1,245 MHz. Driver denied clock locks. Active Gen4 ×8 samples showed 1,245–1,725 MHz SM and 6,001 MHz memory.
Each path used 100 discarded runs, 31 shuffled rounds, 36 fit and 186 blind probes. No N or B scaling.
The unmodified judge and C++ verifier checked all five arms. Errors below are percentages. Reversals count strict predictions overturned by >3%.
P,a,b,L use L=a+b (hold), with no independent L in the spec. Tick and overhead use cycles for CP and ns for PCIe. Exact fractions are in exact_scores.json.

|Path|Ports P,a,b,L|Tick + overhead|Median|p90|p95|Max|Reversals/pairs|
|---|---|---|---|---|---|---|---|
|CP counter FAIL|shared 1,1,1,2|199.549814 + 500.848143|8.269436|10.551000|27.882200|28.179275|0/0|
|CP fence FAIL|shared 1,2,1,3|151.929816 + 364.406460|6.483674|14.309787|15.706002|16.110337|5/164|
|PCIe dual PASS|separate 1,1,1,2|89735.157157 + 0|4.571542|5.650720|6.354567|7.195650|0/372|
|PCIe serial PASS|shared 1,1,1,2|85630.079001 + 0|1.827028|2.698091|2.950713|3.194133|0/0|
|H2D only PASS|shared 1,1,1,2|84621.779282 + 1464.038292|0.026446|0.062608|0.073302|0.087504|0/0|

## SOP-25 · What changed the timing
CP used one warp, 512 B per tile and a synchronous SMEM checksum as W. The model ties all orders at 2N ticks. Zero comparable pairs gives no ranking evidence.
The resident control took 50.82% of counter time by median. Per-op dispatch and the consumer remain in the clock interval.
Over B=2–8 and N=16–64 step 8, rolling wait k achieved 0.755630× vs same-order fence and 0.758719× vs batched fence.
At N=64 B=4, sequential fence, batched fence, linear counter and pool counter cost 27,551 / 21,068 / 28,565 / 28,296 cycles.
Matched N=64 loops isolated immediate wait k at 3.602404× over wait 0. Runtime k dispatch cost 2.164926× vs immediate k (median B=2–8).
At B=9, pre-issue wait 7 bypasses steady-state W dispatch. Lag time fell from 26,106 cycles at B=8 to 20,328 at B=9. This is an implementation threshold.
Native strides 31/33/62/66 took 23.096/23.096/25.096/25.096 cycles per dependent load. Odd controls 31/33/63/67 took 23.096.
Software XOR sent all four windows to one bank, costing 85.201 cycles or 3.689049× odd, matching native stride 32. Adding one to 31 or 33 gives an even pitch.
Pinned PCIe used 1 MiB tiles. Dual graphs preserve dependencies but allow independent issues to race. Serial enforces one stream and cannot establish physical half duplex.
Serial/dual median was 1.756810× across holdouts. At N=64 B=8, batching beat alternating by 1.049882× serial and 1.000559× H2D only.
For P=a=b=1, serial B=1 vs B=2 took 11.143808 vs 11.169408 ms. One buffer sufficed at serial rate, consistent with ceil(P(a+b)/2).
Dual B=1 vs B=2 took 11.143584 vs 6.160384 ms. Halving buffers did not preserve duplex throughput. The shared a=4,b=1 control gave 1.000668× at B=3 vs B=5.
See METHOD.md, predictions.csv, reversals.csv and SHA256SUMS. R4 passed byte comparison in all three modes with expected gate exit 1.
R4 stdout SHA-256 a4a414fe7c2b1588baadf95e831fc6188268006cc49cd5b8ca6444a14a633e9c · EXIT_VRAM_MIB=2
