# Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4 | RTX 3080 Laptop 8 GiB
Text only, 7,518,069,034 stored parameters, 5,631,805,476 bytes, 5.99282124 bpw. CUDA tested, Metal untested. Local staging only.
All 379 projections use H₆₄ IH-4 at 4.25 bpw. Of these, 343 run and 36 are dormant K/V matrices. Layers 24–41 share K/V from 22 and 23. All 338 small tensors match source.

|128 greedy steps after prefill|tok/s|Peak board / allocated MiB|NVML W|J/tok|tok/J|Wh|Hz|Chat PPL|Top-1 vs BF16|KL from BF16 (nats)|P1 / P2 / P3 / P4 / P5|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
|BF16 streamed|3.249265|6281 / 5926.9092|38.625700|11.887518|0.084122|0.42266732|100.000|79.64655876|100%|0.00000000|42 / 7 / pass / No / Jun (5/5)|
|IH-4 resident|30.695324|2931 / 2665.2881|79.246627|2.581717|0.387339|0.09179437|100.001|98.16254449|191/255 (74.9020%)|0.34211513|42 / 7 / pass / No / Jun (5/5)|

UNCONTROLLED_LAPTOP_NOT_CLAIMED. 100 Hz NVML, 50 ms nvidia-smi polling and torch.cuda.max_memory_allocated during decode. BF16 streams 18 blocks. Both use CPU PLE.
All 255 shifted chat targets scored. Both P3 loops executed against trial division for −2 through 257. Zero nonfinite logits and zero triple repeats in either arm.
4/5 exact token matches. P3 differed only in indentation, 8 spaces BF16 vs 12 packed on line one. Independent FP32 unpack also chose 12 spaces with either W8 or BF16 embeddings and head, implicating IH-4 quantization.
BF16 matched the upstream conditional text path. Independent dense unpack gave chat PPL 97.94472998 and 251/255 top-1 matches vs fused. Full-arm peak board / allocated MiB was 6281 / 5940.0762 BF16 and 2943 / 2687.0723 packed.

|SQNR dB|Min|Median|Mean|Max|
|---|---:|---:|---:|---:|
|All IH-4|22.21768641|22.35938091|22.36513913|22.56227282|
|42 down, raw LUT4|16.48734387|19.28760157|19.08258182|20.13329124|
|42 down, H₆₄ IH-4|22.35067265|22.36133867|22.36301608|22.39589768|
|Gain, both codec and rotation changed|2.21738141|3.07080915|3.28043426|5.90855382|

W8 full-table SQNR / after BF16 cast in dB, embed_tokens 39.86455133 / 39.67228285, embed_tokens_per_layer 38.24457623 / 38.17884850. All lookups exact vs W8 reference. PLE table uses 0 MiB VRAM.
R4 ×3 passed, 13 shapes at M ∈ {1,2,5,17} including tiled PLE. FP32 max absolute error 1.71661376953e-05, min cosine 0.9999999999998381. BF16 min cosine 0.9999922109740975. Graph logits matched eager exactly on all 128 steps.

|EXP-3 predictor, 42 layers|Raw LUT4 ρ / p|H₆₄ IH-4 ρ / p|Gain ρ / p|
|---|---:|---:|---:|
|Mean column max/RMS|-0.77084515 / 0.00049975|+0.65399887 / 0.00049975|+0.77246576 / 0.00049975|
|Mean row max/RMS|-0.96288793 / 0.00049975|+0.82902520 / 0.00049975|+0.96175350 / 0.00049975|
|Excess kurtosis|-0.85803419 / 0.00049975|+0.80358156 / 0.00049975|+0.86224779 / 0.00049975|
|Global max/RMS|-0.01499068 / 0.92653673|+0.02422818 / 0.87356322|+0.01839397 / 0.91004498|
|s1/s2|-0.52110850 / 0.00249875|+0.53342517 / 0.00149925|+0.52678065 / 0.00249875|
|s1/median spectrum|-0.67020501 / 0.00049975|+0.65075764 / 0.00049975|+0.67571510 / 0.00049975|

Two-sided Spearman tests with 2,000 shared permutations, seed 20261226, +1 correction, unadjusted p. Mean row max/RMS ranked raw SQNR most strongly. Worst raw layer 21, H₆₄ maximum relative singular-value change 3.07262034283e-11 across all 2,560 values.
Cleanup across successful runs, torch.cuda.memory_allocated() = 0 bytes and nvidia-smi ≤2 MiB after exit. WEIGHTS=0 added in expedition. 1,336 matching paths predated this run.
- model.safetensors SHA-256 `e018cda0e2a955a26eef800cf4dee4f100f85b68404ec10829fb6cdbf5bfbbff`
- gemma4_spheremap.py SHA-256 `8ecbae143074e8b725ead0a6647343526fa355599076fc592394d0edea0de658`
