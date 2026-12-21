# Wave 2A | open-dcoder-0.5B AVX-512 and local staging
**KG-ODC-1 PASS | KG-ODC-2 PASS | KG-ODC-3 PASS**

KG-ODC-1 reused PCWSC-VB at 414,046,648 B vs 1,260,367,448 B BF16 (3.04402x including duplicate tied weights).
KL at 20/50/80% was 0.000247780 / 0.001170676 / 0.006192241. Rand/PC at 50/80% was 104.7841x / 5.1848x.
KG-ODC-2 reused FP32 PACT at 2.33666x Stock-64 and 3/10 vs 1/10 Stock and 2/10 random. Expanded PC PACT scored 3/10.

## KG-ODC-3 matched CPU run
i9-11900H cores 0-3, 4 threads, 86 sites, 64 predictions, one warmup then median of five. Fresh Linux ru_maxrss includes loading and tiling.
W4 G32 and W8 G128 decode once per 128 x 32 panel. FP32 FMA across eight rows, then six at the tail. No row padding or fast-math.

|Run|FP32 ms|BF16 ms|Expanded ms|Packed ms|FP32 / packed|BF16 / packed|RSS saved|
|---|---:|---:|---:|---:|---:|---:|---:|
|Prior|380.023021018|810.872195056|382.349269930|322.547380812|1.1781929x|2.5139630x|62.627830%|
|Current|320.125722094|770.940111950|319.623223972|240.325473016|1.3320507x|3.2079001x|62.654509%|

Packed peak fell from 1,408,436 to 1,407,320 KiB (1.441096 GB). Current FP32 / BF16 / expanded peaks were 3,768,380 / 1,979,748 / 4,010,252 KiB.
Both runs had KL(expanded || packed) = 2.73290353836994e-11 nats and 64/64 top-1 matches. Current max logit error was 0.00013256072998046875.
The two runs had different baseline latencies. Each speedup uses its own matched baselines.

## Live packed PACT
At tau 0.4 and T 0.2, 3/10 passed (palindrome, GCD, first unique character). All ten token sequences matched expanded PC.
276 NFE, 103.955267305 s vs saved FP32 Stock-64 at 640 NFE, 259.611853710 s (2.4973420x).
Sampling only, excluding load, tokenization and grading. Packed used four threads and saved Stock used eight in a different session.
Reported the repeat after verification overlapped the first run. Both packed runs gave identical traces.
D2 0.841269841 vs Stock 0.842677931 (0.998329x). Pad 10/650 (1.538462%).

## Local release
`[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/`
Pinned config and tokenizer files verified against d0d86d5b99960c05258bb1f8265dd91564dbac67. No BF16 checkpoint or compiled library staged.
R4 PASS for -I -B, -I -O -B and -I -B -W error. Identical gate audits, packed probe and full staged --packed --sampler pact output. AST bare asserts 0.
Native and portable OpenMP builds passed 104 matrix tests each and 64/64 probe matches on x86. ARM hardware untested.
sha256sum -c SHA256SUMS PASS (14/14 payload files). BENCHMARK_RECEIPT.json includes tomography, quantization, task results and trials.
Expedition WEIGHTS=0 added. No upload. Regenerate checksums after the coordinator adds the README.
