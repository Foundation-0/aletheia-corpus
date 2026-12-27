# Certified sparse decode on the RTX 3080 Laptop
**Lower wall time and joules than SDPA** on 6/6 clustered and 5/6 model replays. Against dense Triton the counts are 5/6 and 0/6.
Grouped model replays kept every block. Any measured gain there comes from kernel differences or run variation.
BF16, grouped GQA, 64-token blocks, τ=18, window 128. CUDA graph wall time per layer and decode token.
S = PyTorch SDPA (FLASH_ATTENTION), D = dense Triton, W = WD-CSD with BOS. Ratios above 1 favor W.
Cold rebuilds the full index every step. W refreshes the last block, screens, compacts, decodes and merges.

|Cache|T|Pruned %|S / D / W ms|S/W ×|D/W ×|S / D / W J per step|Energy S/W · D/W ×|Cold ms|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|cluster|1024|75.000000|0.0218896 / 0.011759 / 0.0124378|1.760|0.945|0.00150573 / 0.000935821 / 0.000664525|2.266 · 1.408|0.024635|
|cluster|2048|84.375000|0.0402027 / 0.0298944 / 0.0134288|2.994|2.226|0.00321166 / 0.00232514 / 0.000809147|3.969 · 2.874|0.041486|
|cluster|4096|90.625000|0.0640098 / 0.0575775 / 0.0187872|3.407|3.065|0.00512763 / 0.00460537 / 0.00115165|4.452 · 3.999|0.073628|
|cluster|8192|92.968750|0.123865 / 0.103879 / 0.0245606|5.043|4.229|0.00988895 / 0.00829644 / 0.00186823|5.293 · 4.441|0.126389|
|cluster|16384|93.750000|0.208048 / 0.195406 / 0.0387|5.376|5.049|0.0165538 / 0.0155865 / 0.00300632|5.506 · 5.185|0.233703|
|cluster|32768|94.335938|0.40204 / 0.378022 / 0.0598674|6.716|6.314|0.03212 / 0.0298096 / 0.00478357|6.715 · 6.232|0.441755|
|Qwen 0.5B|4096|0.000000|0.0167196 / 0.0114974 / 0.0183475|0.911|0.627|0.00121178 / 0.000890175 / 0.00123903|0.978 · 0.718|0.026220|
|Qwen 0.5B|8192|0.000000|0.0287456 / 0.017305 / 0.0251954|1.141|0.687|0.002239 / 0.00138061 / 0.0018945|1.182 · 0.729|0.039407|
|Qwen 0.5B|16384|0.000000|0.0447149 / 0.0289921 / 0.0387791|1.153|0.748|0.00349279 / 0.00231358 / 0.00308948|1.131 · 0.749|0.066024|
|Qwen 1.5B|4096|0.000000|0.0282435 / 0.0185585 / 0.0279072|1.012|0.665|0.00213552 / 0.00148017 / 0.00194734|1.097 · 0.760|0.042576|
|Qwen 1.5B|8192|0.000000|0.0441793 / 0.0309526 / 0.0414935|1.065|0.746|0.00351957 / 0.00247261 / 0.00320653|1.098 · 0.771|0.071143|
|Qwen 1.5B|16384|0.000000|0.0754006 / 0.0543612 / 0.0732116|1.030|0.743|0.00600721 / 0.00425845 / 0.00582928|1.031 · 0.731|0.125326|

### WikiText-2, 32 teacher-forced targets per prefix, all layers
BOS on and off had identical fidelity and pruning. Neither policy dropped block zero.

|Qwen2.5|T|Pruned %|Mean relative L2|Cosine|Max logit Δ|KL nats|Top-1 %|PPL S → W|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|0.5B|4096|0.00000|0.000562428|0.999999800|0.375|0.000763837|100|15.9681 → 15.9588|
|0.5B|8192|0.00000|0.000531083|0.999999822|0.34766|0.00101791|96.875|16.9901 → 17.1713|
|0.5B|16384|0.00000|0.000380846|0.999999893|0.4375|0.000922378|93.75|26.2268 → 26.2800|
|1.5B|4096|0.00000|0.000501847|0.999999850|0.26562|0.000788874|96.875|13.4012 → 13.3755|
|1.5B|8192|0.00000|0.000524048|0.999999833|0.34375|0.000902309|100|8.0840 → 7.9933|
|1.5B|16384|0.00000|0.000335571|0.999999927|0.4375|0.000928005|100|12.2857 → 12.3614|

NVML returned 3–4 distinct wattages per interval despite frequent polling. See METHODS.md for scope and sensor limits.
Even exact per-head block maxima allow only 1.47–5.13% removal at this margin on final queries. Per-head screening pruned at most 0.00890% over scored tokens.
The first four tokens averaged 30.07% mass. Forcing their removal gave 0.590 mean relative L2 across replay layers.
8K/16K/32K needle and opposite-centroid recall was 192/192 (100%). Window hits 0, top-centroid hits 0. Gaussian controls kept all blocks.
FP64 audit passed 100% of 2,176,864 head-block bounds and 13,640 head outputs over 1002 calls. CPU rational digest matched 3/3.
The proof bounds truncation. Total-error checks add a separately tested numerical budget. Arithmetic alone can change predictions.
100 Hz NVML, gross board energy, one interval per arm. UNCONTROLLED_LAPTOP_NOT_CLAIMED. Small ratios near 1 are inconclusive.
POST_EXIT_VRAM_MIB = 2 (<50). SHA256SUMS covers 14 files, excluding itself.
