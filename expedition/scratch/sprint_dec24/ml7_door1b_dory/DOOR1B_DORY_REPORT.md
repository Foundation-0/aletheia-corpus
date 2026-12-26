# Door 1B · Dory 2.0-4B · PARTIAL

D1B_CROSS_DAMP cut pooled KL by 34.052% vs W4_RTN. NLL changed by -0.013546 pooled and -0.006512 prose.

KG-D1B-1 PASS · KG-D1B-2 PASS · KG-D1B-3 FAIL · KG-D1B-4 PASS

## Why the gate failed

D1B_O_DAMP reduced KL by 33.890% and changed NLL by -0.017719 pooled and -0.008001 prose against W4_RTN. Against uniform O, its pooled KL difference was -0.001228 and its NLL difference was -0.001633.

D1B_CROSS_DAMP reduced KL by 34.052% and changed NLL by -0.013546 pooled and -0.006512 prose against W4_RTN. Against uniform O, its pooled KL difference was -0.001411 and its NLL difference was +0.002540.

Cross reduced KL relative to O by 0.000183. Cross spent 10,320 rows on QKV and moved 6,107 upgrades out of the loop relative to O. The observed residual-stream allocation pattern is consistent with high value for O, but whole-arm comparisons cannot isolate the causal effect of loop multiplicity.

Clipping alone cut KL by 11.740% but changed NLL by +0.007730 pooled and +0.016029 prose. With the same clipping, corrected W_in reached 0.093845 KL and 2.306252 NLL. The derivative correction restores the local sensitivity formula. It does not guarantee that its ranking minimizes end-to-end loss.

|Candidate|Pooled KL wins / 8|Pooled NLL wins / 8|Holm permutation KL / 8|Holm permutation NLL / 8|Holm sign KL / 8|Holm sign NLL / 8|
|---|---:|---:|---:|---:|---:|---:|
|D1B_O_DAMP|8|8|7|1|7|1|
|D1B_CROSS_DAMP|8|5|8|1|6|1|

Cross lost the pooled NLL comparison to uniform O and seeds 577 and 2459. O had lower mean KL and NLL than every null, yet its permutation comparison with uniform O gave Holm-adjusted p = 0.14013671875 for KL and 0.3779296875 for NLL. Neither candidate passed KG-D1B-3, even considering permutation tests alone. All 168 generations reached EOS and scored correctly. This ceiling limits the ability of GEN_12 to distinguish the methods.

For twelve non-tied blocks, ten wins give a one-sided sign p of 79/4096. Even the first Holm cutoff over five seeds is 0.01, so ten wins cannot clear that first comparison. Five random masks share the same twelve contexts. They are not sixty independent samples.

## Evaluation

CAL uses 128 content tokens from each of eight original prose and eight STEM documents. EVAL contains 1,343 prose and 1,336 STEM targets, six independent contexts per domain. No eight-token span was shared among the original texts or with the earlier calibration, evaluation and task texts. The twelve generation questions are fresh. Data and template hashes are in the JSON.

Each evaluation block starts at BOS with cleared state. Scores are token-weighted means in nats, computed from full-vocabulary FP32 log probabilities. KL is forward KL from BF16. Top-1 measures agreement with BF16. GEN counts exact integer answers, allowing a single boxed integer, after the thinking delimiter and with native EOS. All arms used the cached Jinja template with thinking and medium effort enabled, greedy decoding and a 1,024-token ceiling. Only questions and a common formatting instruction entered the template.

|Arm|NLL|Prose|STEM|KL|Prose|STEM|Top-1 %|Prose %|STEM %|EOS|GEN|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|BF16_REF|2.257843|2.736128|1.777051|0.000000|0.000000|0.000000|100.000|100.000|100.000|12|12/12|
|W4_RTN|2.307334|2.786562|1.825594|0.112961|0.129010|0.096828|83.725|81.162|86.302|12|12/12|
|D1B_O_DAMP|2.289615|2.778561|1.798106|0.074679|0.088055|0.061234|86.338|84.438|88.249|12|12/12|
|D1B_CROSS_DAMP|2.293788|2.780051|1.804977|0.074496|0.086480|0.062449|86.562|84.661|88.473|12|12/12|
|D1B_CROSS_DAMP_KV8|2.293393|2.779981|1.804257|0.074311|0.086242|0.062316|86.338|84.363|88.323|12|12/12|
|D1B_CLIP_ONLY|2.315064|2.802592|1.824982|0.099700|0.114024|0.085301|84.658|82.278|87.051|12|12/12|
|NULL_UNIF_O|2.291248|2.781125|1.798804|0.075907|0.087395|0.064358|86.599|84.289|88.922|12|12/12|
|NULL_WIN_FIXED|2.306252|2.789796|1.820175|0.093845|0.106049|0.081578|84.658|81.981|87.350|12|12/12|
|NULL_RAND_O_319|2.306188|2.792951|1.816875|0.090398|0.105999|0.074715|85.442|83.246|87.650|12|12/12|
|NULL_RAND_O_577|2.293216|2.778830|1.805057|0.089360|0.101714|0.076942|85.330|83.619|87.051|12|12/12|
|NULL_RAND_O_1231|2.300975|2.785924|1.813485|0.087396|0.100557|0.074165|85.256|83.321|87.201|12|12/12|
|NULL_RAND_O_2459|2.293504|2.783854|1.800586|0.080653|0.094924|0.066307|85.442|83.619|87.275|12|12/12|
|NULL_RAND_O_4903|2.302655|2.787650|1.815118|0.093260|0.107723|0.078722|85.069|82.576|87.575|12|12/12|
|NULL_ISO_CLIP|2.353267|2.830208|1.873827|0.147211|0.161737|0.132609|82.120|79.523|84.731|12|12/12|

BF16 ran first and scored 12/12. Its completions used 55–98 tokens. The primary selection rule was minimum pooled KL among O and cross, with pooled NLL as tie-breaker. This comparison uses a single held-out suite for selection and testing, so the null tests are conditional on that selection.

The KV8 arm uses the mask and weight scales of D1B_CROSS_DAMP. GQA keys and values use signed int8 groups of 32 with FP16 scales in a separate cache per visit. Its pooled KL moved by -0.000185 and NLL by -0.000394 vs that parent. The aggregate cache quantization MSE was 7.885288e-05, including padded positions.

## Allocation and calibration

All 231 mixer projections use symmetric g128 RTN with caps 7 or 31. Embeddings, output head, conditioning, seam, norms and convolution keep their checkpoint values. The experiment stores integer codes in byte containers and restores BF16 for multiplication. Bit budgets count incremental weight payload. No packed checkpoint or deployment speedup is claimed. Clipping changes the existing scale, costing zero extra scale bits. Reconstruction remains lossy.

Both precisions search 1.00 down to 0.84 in steps of 0.02. Dense groups use the visit-summed second moment per calibration token plus its channel mean. Down uses a unit weight per visit. GDP gates keep RTN. The isotropic null clips even GDP gates, so its comparison also includes that gate-policy difference. O rows use mean squared post-gates. The corrected input pullback sums 4a times the squared gated down-column norm divided by residual mean square plus epsilon, normalized by the token count. Each score multiplies the pullback by diagonal squared-error savings from W4 to W6 and divides by twice the input width. QKV and down use unit pullbacks.

Mixed arms each spend 217,055,232 bits, or 0.25 bpw relative to W_in. If d rows have width 12,288 and n have width 3,072, the two required equalities are n + 4d = 35,328 and n + d = 35,328. Hence d = 0. All four families were scored. The primary cross mask enforces both equalities. The separate bit-only greedy ranking selected 8 down rows and 35304 total rows. It would trade 32 standard-width rows for 8 wide rows, a net deficit of 24. This is a mask audit only. Uniform O uses the top scores within fixed quotas of 1,218 or 1,219 per layer. The five random masks sample without replacement from all 89,088 O rows.

Looped W6 rows out of 35,328 were 33,675 (95.32%) for O and 27,568 (78.03%) for cross.

|Arm|Pre 0–13|Loop 14–37|Post 38–51|Loop %|O|QKV|W_in|W_down|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|D1B_O_DAMP|0|33675|1653|95.32|35328|0|0|0|
|D1B_CROSS_DAMP|1|27568|7759|78.03|24658|10320|350|0|
|D1B_CROSS_DAMP_KV8|1|27568|7759|78.03|24658|10320|350|0|
|NULL_UNIF_O|9750|17052|8526|48.27|35328|0|0|0|
|NULL_WIN_FIXED|44|35258|26|99.80|0|0|35328|0|
|NULL_RAND_O_319|9727|17104|8497|48.41|35328|0|0|0|
|NULL_RAND_O_577|9742|17012|8574|48.15|35328|0|0|0|
|NULL_RAND_O_1231|9641|17199|8488|48.68|35328|0|0|0|
|NULL_RAND_O_2459|9732|17075|8521|48.33|35328|0|0|0|
|NULL_RAND_O_4903|9874|17000|8454|48.12|35328|0|0|0|

## Paired null tests

Random wins by pooled mean were 5/5 KL and 3/5 NLL. Holm over five seeds passed 5/5 KL and 0/5 NLL permutations.

One-sided tests favor lower error. Each sign test drops tied blocks. Permutations flip whole block differences weighted by target count over all 4,096 assignments, including ties. Holm adjustment is separate per endpoint and test. The JSON includes both the five-seed family and the family of all eight nulls. For a conservative gate I required strict mean wins and both adjusted tests below 0.05 across all eight. Using only the five-seed correction also fails for NLL. The table shows null minus candidate and exact one-sided p-values. H8 and H5 give Holm-adjusted sign / permutation pairs.

|Null|Metric|Difference|Wins|Sign p|Permutation p|H8|H5|
|---|---|---:|---:|---:|---:|---|---|
|NULL_ISO_CLIP|kl|+0.07271533|12|0.000244140625|0.000244140625|0.001953125 / 0.001953125|–|
|NULL_ISO_CLIP|nll|+0.05947922|11|0.003173828125|0.0009765625|0.025390625 / 0.0078125|–|
|NULL_UNIF_O|kl|+0.00141070|9|0.072998046875|0.048583984375|0.14599609375 / 0.048583984375|–|
|NULL_UNIF_O|nll|-0.00253980|7|0.38720703125|0.67431640625|1.0 / 1.0|–|
|NULL_WIN_FIXED|kl|+0.01934954|12|0.000244140625|0.000244140625|0.001953125 / 0.001953125|–|
|NULL_WIN_FIXED|nll|+0.01246458|9|0.072998046875|0.05712890625|0.510986328125 / 0.39990234375|–|
|NULL_RAND_O_319|kl|+0.01590211|11|0.003173828125|0.000732421875|0.0126953125 / 0.002197265625|0.009521484375 / 0.00146484375|
|NULL_RAND_O_319|nll|+0.01240019|9|0.072998046875|0.084228515625|0.510986328125 / 0.50537109375|0.364990234375 / 0.421142578125|
|NULL_RAND_O_577|kl|+0.01486448|12|0.000244140625|0.000244140625|0.001953125 / 0.001953125|0.001220703125 / 0.001220703125|
|NULL_RAND_O_577|nll|-0.00057192|7|0.38720703125|0.542236328125|1.0 / 1.0|0.7744140625 / 1.0|
|NULL_RAND_O_1231|kl|+0.01289960|11|0.003173828125|0.00048828125|0.0126953125 / 0.001953125|0.009521484375 / 0.00146484375|
|NULL_RAND_O_1231|nll|+0.00718705|8|0.19384765625|0.150146484375|0.775390625 / 0.6005859375|0.58154296875 / 0.450439453125|
|NULL_RAND_O_2459|kl|+0.00615708|9|0.072998046875|0.00732421875|0.14599609375 / 0.0146484375|0.072998046875 / 0.00732421875|
|NULL_RAND_O_2459|nll|-0.00028328|5|0.80615234375|0.531494140625|1.0 / 1.0|0.80615234375 / 1.0|
|NULL_RAND_O_4903|kl|+0.01876422|12|0.000244140625|0.000244140625|0.001953125 / 0.001953125|0.001220703125 / 0.001220703125|
|NULL_RAND_O_4903|nll|+0.00886711|9|0.072998046875|0.111328125|0.510986328125 / 0.556640625|0.364990234375 / 0.4453125|

## Contingency

No sweep ran. At 147.6 s, the selected KL cut was 34.052% and prose ΔNLL was -0.006512. The trigger requires ≥25% cut, a missed KL threshold or prose win, and elapsed time below 750 s.

## Reproduction

R4 3/3, zero bare asserts or self-test stderr. Peak allocated/reserved 4.969/5.127 GiB. Device peak 5463 MiB sampled, exit 0 B allocated, idle 2 MiB.
The NVIDIA GeForce RTX 3080 Laptop GPU run used Torch 2.15.0+cu132, snapshot `d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be`, and 2321 device samples at a requested 200 ms interval. The GPU phase ran for 464.4 s through the last arm. The JSON records individual completions, block means, layer counts, mask and scale hashes, and the GDP recurrence check. Run from a copy of the output directory to preserve the recorded results.

~~~bash
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
py="$HOME/.venvs/aletheia-gpu/bin/python3"
guard="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
python3 -I -B "$guard" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$py" -I -B door1b_dory_close.py
python3 -I -B "$guard" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$py" -I -B door1b_dory_close.py --finalize
~~~
