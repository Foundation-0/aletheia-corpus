# Wave 2B | Qwen3-0.6B BD3-LM

Preregistration SHA-256 `1578946aa0fbaf9f86d7347663b95c5eadb66ef88cfcfedf9abeaf607340655a` (PROMPT_W21_WAVE2B_QWEN3_BD3LM.md).
Pinned upstream [dllm-hub/Qwen3-0.6B-diffusion-bd3lm-v0.1](https://huggingface.co/dllm-hub/Qwen3-0.6B-diffusion-bd3lm-v0.1/tree/60f77bba67ba94231c16f5fb29bc66c500b038f1), commit `60f77bba67ba94231c16f5fb29bc66c500b038f1`, Apache-2.0.
Pinned BF16 file 1,503,300,328 bytes. See `wave2b_bd3lm/upstream.sha256`.

**2/3 kill gates pass. WITHHELD (PARTIAL/FRAGILE).**

| Gate | Verdict | Observations |
|---|---|---|
| KG-BD3-1 | FAIL | PC file 477197280, KL 0.00885530429/0.0145854746/0.0243266066, 50% Rand/PC 2.03874503x |
| KG-BD3-2 | PASS | Wall speedup 5.1482035x, D2 ratio 1.03173147, pad rate 0%, score 4/10 vs 4/10 |
| KG-BD3-3 | PASS | FP32/packed 1.26924242x, RSS saved 66.4083123%, KL 3.22217946e-11, 64/64 top-1, 10/10 identical generation traces |

The gate table uses the original strict inequalities, decimal MB, and all preregistered criteria together. Pending evidence cannot earn a pass.

## 1. MDLM vs BD3-LM layer tomography

Wave 1B-2 MDLM at c8d24a3f4adaeef46881b450e1bf7d1005203bd7 used the same two calibration chats, gold+EOS and all-32-mask variants. Energy is the top 31 of 3,072 down-projection input channel energies divided by all channel energy. RMS spike is sqrt(max/median channel energy). KL is full-vocabulary FP32 to single-layer W4 G32 (all seven matrices), pooled over 64 calibration mask sites, in millinats. BD3-LM uses its own staircase attention while MDLM uses bidirectional attention. The original Base recipe uses activation-weighted scale fitting.

|Layer|MDLM E %|MDLM RMS x|MDLM KL mnat|BD3 E %|BD3 RMS x|BD3 KL mnat|
|---:|---:|---:|---:|---:|---:|---:|
|0|30.929267|18.3145|0.4124616|34.106326|22.8064|1.7101066|
|1|41.940039|27.5222|0.2423292|46.165109|48.1029|0.7669847|
|2|99.995154|6942.3164|2.2298366|99.995643|7256.3315|1.3708305|
|3|44.219068|40.5557|0.2300803|48.335209|43.9030|0.4676867|
|4|45.409209|29.9257|0.1678570|41.954550|24.9444|0.1696457|
|5|36.132616|22.5878|0.2557734|38.414010|27.7700|1.1367349|
|6|48.435661|49.9115|0.2253452|32.249472|29.8646|0.4437504|
|7|75.612295|115.4663|0.3623760|80.586207|132.8489|0.8075039|
|8|31.497714|16.7969|0.2790447|34.661844|24.5352|1.3542645|
|9|28.290567|19.7846|0.5421900|25.134847|14.7049|1.0486409|
|10|36.864507|45.4569|0.4643980|50.626624|73.8417|0.3861016|
|11|42.777103|60.0068|1.0800019|21.587485|23.3031|1.6731940|
|12|17.478475|13.7872|1.2086078|17.054421|17.2487|2.7123078|
|13|12.647788|10.9147|0.4018499|10.856099|8.9179|0.5732905|
|14|22.409625|19.8340|1.2044215|27.160963|31.5155|0.8093381|
|15|23.050843|17.3277|0.6899339|21.425210|21.0614|0.6506605|
|16|22.942935|23.9669|0.5146247|23.984720|21.6328|1.1668736|
|17|32.078639|21.6088|1.4410440|43.259802|55.8916|1.3468623|
|18|29.520303|27.9496|0.7743828|26.284802|19.5474|1.0634804|
|19|24.594574|19.1582|0.9511555|23.884173|20.8365|1.4773730|
|20|28.394774|35.7613|1.2216303|25.340751|17.5364|1.5812673|
|21|28.240347|28.3359|0.6477398|33.509821|32.8344|1.0135618|
|22|37.039086|37.8651|1.0442168|35.114560|30.4735|1.0670851|
|23|48.695901|55.3216|1.0533140|41.775829|35.0658|1.3450341|
|24|37.689134|52.1606|0.7228585|37.144950|49.2926|0.8675628|
|25|51.669186|56.7963|0.9479679|50.798637|62.8359|0.9700781|
|26|55.277121|74.3524|1.5495118|53.152639|70.6139|1.3880261|
|27|88.677388|302.0924|7.5746661|90.180290|312.6032|9.6365130|

Protected layer IDs by descending sensitivity (k=10): `[27, 12, 0, 11, 20, 19, 26, 2, 8, 17]`. Uniform random seed 2102 control: `[9, 22, 16, 3, 14, 27, 18, 25, 23, 13]`.
Layer 2 energy 99.995643% and RMS 7256.3315x. Layer 27 energy 90.180290% and RMS 312.6032x. The concentration and quantization sensitivity jointly support recurrent outlier structure, but do not establish a causal value-brake mechanism.
Layerwise Spearman energy correlation across checkpoints is 0.834154. Energy versus sensitivity within MDLM is 0.055282 and within BD3-LM is -0.094143. The two control selections overlap on layers [27].
Layer 27 has 9.0460x the median single-layer KL and accounts for 24.7060% of the sum of single-layer KL scores. Layer 2 is the energy maximum while layer 27 is the KL maximum in both models.

Method correction before any held-out inference: the initial uniform-diagonal fit was replaced by the recovered Wave 1B-2 activation-weighted fit and both protected arms were rebuilt. Initial scan and size receipts are retained as exploratory files. The updated protocol and both hashes are in `wave2b_bd3lm`.

## 2. Matched-size KL and H128 reversal

The primary held-out set is the 12 short and 10 long Wave 1B-2 text/code probes, pooled by masked site across both sets. Calibration has two separate original chats plus two new independent code/prose examples. The same fixed nested mask positions are used for each arm. All arms have a W8 G128 tied embedding/head and BF16 norms, with W8 G128 on the ten protected blocks. PC uses W4 G32 GPTQ with empirical Gram ridge 0.15 times mean diagonal and diagonally weighted signed scale optimization. H128 applies the normalized Sylvester rotation to both Gram axes and W4 columns, then expands quantized weights back to the input basis for evaluation. Random uses naive signed asymmetric-range RTN. All scales FP16.

|Arm|File bytes|Payload bytes|BF16 ratio|20% KL|50% KL|80% KL|
|---|---:|---:|---:|---:|---:|---:|
|PCWSC-VB|477197280|477140992|3.15027011|0.00885530429|0.0145854746|0.0243266066|
|H128-PCWSC-VB|477197280|477140992|3.15027011|0.00764191455|0.0158877814|0.0200806364|
|RandProt-Q4|477197280|477140992|3.15027011|0.0181396507|0.0297360639|0.0436150824|

Exact file byte equality: True.

|Arm / subset|20% KL|50% KL|80% KL|
|---|---:|---:|---:|
|PCWSC-VB / short|0.0118254505|0.0182953294|0.0288121751|
|PCWSC-VB / long|0.00835565352|0.0139718145|0.0236122772|
|H128-PCWSC-VB / short|0.0106499902|0.0251013394|0.0222401347|
|H128-PCWSC-VB / long|0.00713588312|0.0143637342|0.0197367351|
|RandProt-Q4 / short|0.00875940888|0.0291742499|0.0391621454|
|RandProt-Q4 / long|0.0197176353|0.0298289955|0.0443242152|

|Subset|20% sites|50% sites|80% sites|
|---|---:|---:|---:|
|short|18|44|68|
|long|107|266|427|
|all|125|310|495|

The largest single-probe contribution to pooled KL at each rate is recorded below.

|Arm|Mask rate|Probe|Mean KL (nats)|Fraction of total KL|
|---|---:|---|---:|---:|
|PCWSC-VB|20%|long 9|0.0258355767|25.6742%|
|PCWSC-VB|50%|long 9|0.0409983358|25.3888%|
|PCWSC-VB|80%|long 6|0.0317370099|11.3331%|
|H128-PCWSC-VB|20%|long 9|0.0201936565|23.2539%|
|H128-PCWSC-VB|50%|long 9|0.0337091875|19.1638%|
|H128-PCWSC-VB|80%|long 4|0.0270462043|13.3327%|
|RandProt-Q4|20%|long 9|0.0815070659|39.5411%|
|RandProt-Q4|50%|long 9|0.068975321|20.9511%|
|RandProt-Q4|80%|long 4|0.0641829853|14.5671%|

H128/PCWSC KL ratios at 20/50/80%: 0.862975941, 1.08928793, 0.825459825x. Wave 2A observed 2.3123x, 2.9013x, 1.8744x. The all-three-rate H128 reversal does not replicate.
Unrotated PCWSC wins 23/66 paired probe-rate cells. The rotation changes grouped codebook error and its alignment with the empirical activation Gram, so its benefit can vary across masking levels.

## 3. 10-prompt end-to-end decoding

Pinned upstream Qwen3 architecture retains head_dim=128, 16 query heads and 8 KV heads, q/k RMS normalization, SiLU gate, RoPE theta=1e6 and tied head. Its modeling code accepts a 4D mask, and the pinned README provides staircase masks and per-block cached-prefix decoding. This experiment uses that exact staircase construction (valid token and block constraints, cumulative position IDs), cached-prefix inputs and a fresh deep copy of the cache for each forward. A partial prompt block follows the README behavior, including its frozen prefix cache. Stock greedy low-confidence commits one token per step with early EOS. PACT uses the frozen entropy/margin rule in protocol.md and the same 64-token cap, block alignment and EOS rule. Prefix cache forwards count toward NFE. Times include all decoding and prefix processing, exclude load/tokenization/grading.

Executable code is graded against five tests per function using a namespace sandbox. Factual answers require case-sensitive exact text after trimming whitespace. D2 is pooled distinct within-output token bigrams divided by total bigrams after EOS truncation and special token removal. Pad and unresolved masks are separate, measured over raw allocated output slots before EOS truncation.

|Weights + sampler|NFE|Wall s|Speedup|Python /5|Facts /5|D2|Pad %|Mask %|Slots|Commit attempts|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|Native FP32 / Stock|345|115.020439|1|4|0|0.736507937|0|26.9662921|445|325|
|Packed PCWSC-VB / PACT|184|22.341859|5.1482035|4|0|0.759878419|0|12.3595506|445|390|
|Packed RandProt-Q4 / PACT|177|20.969870|5.48503334|5|0|0.740853659|0|13.258427|445|386|
|Packed PCWSC-VB / A1-Random|184|20.411555|5.63506511|1|0|0.76119403|0|12.3595506|445|390|
|Expanded PCWSC-VB / PACT|184|57.025321|2.01700642|4|0|0.759878419|0|12.3595506|445|390|

A1 quota replay matches per-step schedules on 10/10 prompts. A1 keeps the prescribed replay budget following its own EOS where possible.

|Task |Native FP32 / Stock|Packed PCWSC-VB / PACT|Packed RandProt-Q4 / PACT|Packed PCWSC-VB / A1-Random|Expanded PCWSC-VB / PACT|
|---|---:|---:|---:|---:|---:|
|clamp|PASS|PASS|PASS|FAIL|PASS|
|count_even|PASS|PASS|PASS|FAIL|PASS|
|unique|PASS|PASS|PASS|FAIL|PASS|
|palindrome|FAIL|FAIL|PASS|PASS|FAIL|
|gcd|PASS|PASS|PASS|FAIL|PASS|
|Tokyo|FAIL|FAIL|FAIL|FAIL|FAIL|
|Mars|FAIL|FAIL|FAIL|FAIL|FAIL|
|Au|FAIL|FAIL|FAIL|FAIL|FAIL|
|43|FAIL|FAIL|FAIL|FAIL|FAIL|
|9|FAIL|FAIL|FAIL|FAIL|FAIL|

## 4. Matched AVX-512 M-tiled forward

Intel i9-11900H, CPU cores 0-3, four threads. C++20 kernel from Wave 2A uses 128x16/32 panels, interleaved groups, FP32 FMA and unrestricted M tails. Qwen3 linears are replaced with tiled packed storage while upstream attention, normalization and cache semantics are retained. Separate fresh processes, one warmup then five forwards. Peak RSS is Linux ru_maxrss including model loading and repacking.

|Mode|Median ms|Peak RSS KiB|KL vs expanded|Top-1 agreement|Max abs logit delta|
|---|---:|---:|---:|---:|---:|
|FP32_native|393.638666|5247572|N/A|N/A|N/A|
|BF16_native|983.964960|2128932|N/A|N/A|N/A|
|PCWSC-VB_expanded|414.993970|3671380|N/A|N/A|N/A|
|PCWSC-VB_packed|310.136707|1762748|3.22217946e-11|64/64|4.57763672e-05|

Forward probe comprises 94 input tokens and 64 prediction sites. Native BF16/packed latency ratio is 3.17268139x.

Packed-to-expanded bit-identical generation token IDs and commit traces: 10/10 (compared 10 prompts). Numeric logits use a tolerance through the KL and top-1 gates.

## 5. Operational verification and root causes

Guard path requested in the prompt is absent. The installed K-06 guard at [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py was used with the same 12 GiB minimum, 900-second timeout and CPU-only environment. Model and tokenizer files reside in the standard HF cache. A tmpfs quota interrupted the FP32 reference-logit writes. The complete inference sweep succeeded after relocating temporary working files to the HF cache, and those working files were removed after verification.

KG-BD3-1. 50% Rand/PC 2.03874503x < 3. The uniform random selection also protects layer 27, the largest single-layer sensitivity, which limits the contrast attributable to protection. The random control changes both protection and quantization, so the ratio cannot identify their separate effects. The H128 rotation preserves the dense map and changes quantization grouping and therefore GPTQ errors.

KG-BD3-2. Actual wall speedup 5.1482035x. PACT attempts 390 site commits in 184 forwards including prefixes, compared with 325 in 345 stock forwards. Literal pad rate is 0%. The unresolved-mask rate is 12.3595506% for PACT and 26.9662921% for stock. EOS can terminate a block before every mask is filled, so the additional mask rate column is essential to interpreting pad and quality.
All five exact factual tasks failed in both primary arms. The stock sampler selected EOS before any visible answer on each of these prompts. PACT filled some sites concurrently but did not produce any exact expected answer. Four executable Python tasks passed in both arms, with the palindrome function-name mismatch causing the fifth failure. The formal gate compares against this weak baseline.
Counting unresolved masks together with literal pad tokens would yield 12.359551% for PCWSC-VB PACT, above the 5% threshold. The reported gate uses the frozen literal pad-token metric.
RandProt-Q4 PACT scored 5/10, and the exactly quota-replayed random-position control scored 1/10. The small panel supports a benefit of confidence-based commit order while the quantization control itself remains competitive.

KG-BD3-3. Measured FP32/packed speedup 1.26924242x and RSS reduction 66.4083123%. The packed implementation decodes each panel once per M tile and keeps activations FP32. The full-generation parity run exercises cache reuse and varying block sizes in addition to the fixed 94-token forward.

Local Python AST bare asserts: 0.
- kernel_native: {"cases": 104, "max_error": 0.000152587890625, "hadamard_roundtrip": 7.152557373046875e-07}
- kernel_portable: {"cases": 104, "max_error": 0.000152587890625, "hadamard_roundtrip": 7.152557373046875e-07}
- r4_status: Local grading replay PASS under -I -B, -I -O -B and -I -B -W error (byte-identical JSON). Release R4 not applicable.
- cleanup_status: {"temporary_files_removed": 29, "created_weight_files_in_expedition": 0, "upstream_cache_retained": true}

Release staging: WITHHELD (PARTIAL/FRAGILE). No release directory created and no upload. Release R4 and SHA256SUMS verification not applicable.

Raw measurements, per-site KL, token traces, timings, hashes, frozen inputs, and scripts are under `scratch/lpi206_ml_campaign/wave2b_bd3lm/`.
