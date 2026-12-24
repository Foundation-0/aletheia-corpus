# Astra W3C · Hone-X v2 × E8-15 · 11 Dec 2026
Local `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3c-honex-scale` · e18d6b502f7c2e7c0a7e4c7bc31cf0811a4c25a7 · [Results](../../astra-w3c-honex-scale/RESULTS.md)
**Law 4.** Base Hone-X beats RoPE on average BPB. Stationary effectively ties on prose and wins code. E8-15 reverses both wins. Overwrites break exact recall.
CPU, T=128, seeds 17/61/103, 716,800 exposures per fit. Each main model has 421,680 params and 1,686,720 FP32 bytes. Forward MACs H/R 421,920/421,344.

|Mean test BPB ↓|RoPE|Dynamic v2|Stationary v2|Hone-XE|
|---|---:|---:|---:|---:|
|Shakespeare 60,288 B|2.718451|2.556936|2.555947|4.062850|
|Code 94,208 B|2.209946|2.026914|2.017287|3.723623|

Shakespeare H−R narrows from −0.173326 at 32-byte resets to −0.161514 at 128. Code split 134/12/8 disjoint files. Excluding two generated tables, H/R 2.599720/2.757870 BPB.
Seed 17 at **139,536 B each**, text/code BPB. XE 3.506028/2.953497, INT8 RoPE 2.801191/2.410630, INT8 H 2.689393/2.276496, INT2 H 3.084651/2.588570.
Fixed-shape H INT8 414,480 B, INT2 145,176 B. E8 penalty +0.951571/+0.909245, ternary interaction +0.012835/+0.023918 BPB. Readout drives loss.
Final hits /768 ordered RoPE / S4 / S8 / S16 / S32. ⁎ Only 15 keys initialized. K*=4/8/16/32 costs 4/8/16/32 B or 1/2/4/8 B packed after initialization.

|K|L16|L64|L256|L1024|
|---:|---:|---:|---:|---:|
|4|766/768/768/768/768|268/768/768/768/768|224/768/768/768/768|193/768/768/768/768|
|8|759/502/768/768/768|321/496/768/768/768|287/484/768/768/768|204/489/768/768/768|
|16|767/354/507/768/768⁎|413/338/477/768/768|345/342/472/768/768|256/347/490/768/768|
|32|758/350/465/621/768⁎|701/281/351/473/768|394/245/333/458/768|278/256/314/463/768|

Forced aliases score 0/768 overloaded vs 768/768 full. Dyck-2 D4/8/12/16 L1024 membership /768. S4 768/392/388/384, RoPE 384 each, full ring 768 each with explicit stack prior and S+2 B.
C11 -O3 -march=native, median tok/s, 8 trials. Four threads run independent streams. Shared i9-11900H, substantial timing variation.

|Streams · model|16|32|64|128|256|512|1024|2048|4096|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1 · Hone-XE|12105.9|12210.3|11579.9|11098.3|12322.3|11737.3|11580.4|11381.0|11154.4|
|1 · INT8 RoPE|53053.5|50600.3|49700.3|40487.6|35585.2|24142.7|15680.8|8332.2|5067.2|
|4 · Hone-XE|36631.9|33962.2|35764.2|35701.3|35099.9|34568.9|35133.0|33499.7|36685.2|
|4 · INT8 RoPE|172692.6|154445.7|132063.6|133473.4|101841.9|77805.4|50609.1|29997.7|16356.9|

XE first leads at 2048, reaching 2.201×/2.243× at 4096. XE adds 250,888 B shared and 56 B/stream. RoPE adds 272L B KV and 5L scratch. RoPE wins nested closers 3.858508 vs H 4.349437.
CUDA masked. Peak trainer RSS 340,376 KiB per process, launcher carryover up to 365,640 KiB. No Lean/Lake or remote actions. 3 isolated checks, R5 and UBSan passed. C/Python bitwise parity 4,194,304 logits.
SHA-256 `RESULTS.md` `1cd3c73993310279473481b5e5b4de5ebda74faff77f3366f275a891bb5bee85` · `SHA256SUMS` `5f247083b3cce195e00b89292a5094fbaa75a5615476f1b222f3ce732842b138`
