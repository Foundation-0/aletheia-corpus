# LPI-325c · One guarded RTX 3080 Laptop GPU pass

**Overall FAIL.** The synthetic stack cleared the latency and energy gate. Qwen quality collapsed even at full ternary coverage. At K=14, R=8 the router lost to all 100 random masks on both metrics. No tested budget achieved the joint quality and 3× speed target on the 196 Qwen projections.

|Locked gate|Verdict|Evidence|
|---|---|---|
|KG-325c-1 · anti-null|FAIL|PPL 207,171.998 against 14,999.369 mean null and 77,703.440 Full. Dense FP16 gave 15.299260.|
|KG-325c-2 · wall and EDP|PASS|Worst Fixed or Adaptive wall gain 3.7226× and EDP gain 13.9620×. See the separate numerical miss below.|
|KG-325c-3 · graceful degradation|FAIL|5 transitions in the synthetic stress cycle, limit 2. Cool PPL changed by +61.7053%, limit +10%.|
|KG-325c-4 · safety and replay|PASS|24/24 planted faults caught, three identical modes, 0 B at exit and 2.0 MiB after exit.|

**Part A numerical condition FAIL.** Worst isolated Triton relative L2 was 0.000215081731. Against an independent, unrounded FP32 chain, 80/480 Triton layer outputs reached or exceeded 0.001. Peak error was 0.00120740023. The native single-MMA change therefore only partially satisfies the requested repair. The gate 2 verdict uses its preregistered timing and EDP conditions.

## Held-out language quality

The cached base checkpoint Qwen/Qwen2.5-1.5B at `8faed761d45a263340a0528343f099c05c9a4323` was converted from BF16 storage to FP16. All 28 layers contributed Q, K, V, O, gate, up and down. These 196 matrices contain 1,310,195,712 of 1,543,714,304 unique parameters (84.87294%). The tied embedding and vocabulary head, biases and RMSNorm scales stayed dense. This tests post-training quantization of a dense model.

Salesforce/wikitext `wikitext-2-raw-v1` at `b08601e04326c79dfdd32d625aee71d232d685c3` supplied the first 2,048 train inputs and 1,024 test targets. The tokenizer reads double-newline-joined rows with no extra special tokens. Each 256-token causal window resets attention and positions. Every input predicts the next token, including the last input in each window. No 256-token sequence overlaps. These are prefix estimates on four test contexts. They do not estimate uncertainty over a full corpus. The replay stores exact token IDs, dataset blob IDs, per-matrix hashes, gains and per-chunk scores.

The dense forward used grouped-query causal SDPA, Qwen rotary embeddings, RMSNorm, SwiGLU and the tied head. Train-only RMS sorts columns into 64 equal contiguous groups in the reordered input. A single scale per matrix uses five alternating threshold and mean updates. Four 2-bit planes per byte encode −1, 0, +1 as 0, 1, 2. Every packed matrix passed an exact round trip. A randomized rank-16 SVD of the RMS-weighted residual uses eight oversampling vectors and two power iterations. Undoing the RMS scaling gives U, with singular values absorbed into V. R=4 and R=8 use leading columns. The gain is gamma times the square root of the train-second-moment-weighted mean squared ternary column norm per strip. Top K uses that gain times the input norm independently for each token.

Quality inference decoded the packed matrices, applied the input masks and used FP32 accumulation with FP16 outputs. The separate timing path reads the packed bytes directly. KL is D_KL(Dense ‖ candidate) in nats per target over all 151,936 logits. PPL is exp(mean target NLL). The dense reference gave 15.29926032 PPL and zero self-KL. Full 64/8 gave 77703.43991225 PPL and 8.40633392 KL. Its active and shuffled masks give identical scores.

### Paired-budget randomization tests

Each draw independently ranks the 64 strips by uniform random scores per token and projection. Seed = 325000000 + 1000 × draw + 7 × layer + projection. Draw 1 is shared across K. Normal and cool are tested separately, so the cool-fraction difference within each comparison is zero. Null summaries average individual PPLs and KLs. Reduction is 100 × (1 − active / null mean).


|K/R|Metric|Active|Null mean|Null min|Null max|Reduction %|Wins|p|Holm p|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|14/8|PPL|207171.99811491|14999.36943831|14073.63151067|16159.50577163|-1281.20472|0/100|1.0|1.0|
|14/8|KL|9.51777434|6.91614831|6.85046732|6.96876991|-37.61669|0/100|1.0|1.0|
|10/4|PPL|335008.14336256|20907.40512673|19711.76552270|22814.78881760|-1502.34205|0/100|1.0|1.0|
|10/4|KL|9.98457766|7.23804653|7.17092681|7.31777686|-37.94575|0/100|1.0|1.0|

The exact one-sided rank among the observed route and 100 sampled permutations is (1 + number of nulls no worse) / 101, counting ties against Active. This is a finite randomization test over the sampled orderings. Holm covers the PPL and KL endpoints within a budget. Even 100 wins would give 1/101 raw and at least 2/101 adjusted for the smaller p, above the locked 0.01. The observed p-values are 1 under either convention. Normal missed both reductions (30% and 50%) and the Full guard (+166.61882% PPL, KL above 0.15). Cool missed its 30% reduction.

## Real projection frontier

The same dense test activations feed every timed budget, with a separate real input for each matrix. One CUDA graph replays 196 independent linear projections, excluding bias, nonlinearities, attention and the head. Dense uses FP16 cuBLAS. The active path includes channel permutation, scoring, sorting, residual projection and a packed Triton GEMV per token with a token-specific mask. A common batch-wide mask would change the operator. There are 24 channels per hidden strip and 140 per intermediate strip. The measured ratios describe the projection workload only. Quality runs the full causal model and propagates all perturbations.

Wall includes graph replay and synchronization. After a 2.05 s dense warm-up per batch, there were 16 dense observations, one untimed priming replay at each K and eight timed replays per requested point (three at other integer K). Rank-8 K order was seeded and shuffled. No per-step A/B claim is made for these separate Dense and routed shape timings. Each of the 196 operators at each B and R was compared at K=14 against the decoded operator on matched inputs. Worst relative L2 was 0.000234078325 over 1,764 comparisons.

**K∗ does not exist on this measured domain.** At R=8 the first K strictly below 1.05 × Full (81588.611908 PPL) is 26. The complete qualifying set is 26–48, 50–51, 54–56 and 64. No K falls below 1.05 × Dense (16.064223). No K reaches 3× at any batch. Both alternative ranks also miss. The lowest R=8 PPL is 19271.010659 at K=40, still 1259.60× Dense. The fastest measured gains, all at K=1, are 1.59384 / 1.57524 / 1.29376× for B=1 / 8 / 32. This nonmonotone curve rules out inferring a single threshold from just two points.

The skipped percentage counts omitted input strips. The dense residual remains active. Null 1 is the same matched draw throughout. The 100-draw means are above. Speed is Dense wall / Active wall for the full set of 196 matrices.


![Perplexity and projection speed for all 64 rank-8 budgets](frontier_v3.svg)

|K/R|Skipped %|PPL|KL|Null 1 PPL|Null 1 KL|× B1|× B8|× B32|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|10/4|84.3750|335008.143363|9.984578|20266.432497|7.206535|1.29114|1.07629|0.54448|
|10/8|84.3750|255269.140128|9.720250|15761.356980|6.977335|1.28595|1.04168|0.54344|
|14/8|78.1250|207171.998115|9.517774|14644.997601|6.899481|1.18386|0.91208|0.43129|
|14/16|78.1250|276608.897265|9.794470|16856.887734|7.060599|1.17490|0.90363|0.41465|
|24/8|62.5000|105594.603626|8.843072|15231.047726|6.937479|0.98759|0.68755|0.28126|
|32/8|50.0000|46292.131502|8.056020|18298.628565|7.171889|0.87243|0.56854|0.22623|
|48/8|25.0000|78862.770190|8.496309|21125.539823|7.304554|0.70717|0.42194|0.15565|
|64/8|0.0000|77703.439912|8.406334|77703.439912|8.406334|0.59527|0.34138|0.12011|

### Real FP16 and packed times by shape at K=14, R=8

|B|Input × output|Matrices|Dense ms|Active ms|Speed ×|
|---|---:|---:|---:|---:|---:|
|1|All|196|8.160884|6.893435|1.18386|
|1|1536 × 256|56|0.240026|1.781452|0.13474|
|1|1536 × 1536|56|0.992490|1.809570|0.54847|
|1|1536 × 8960|56|4.415620|1.858158|2.37634|
|1|8960 × 1536|28|2.382202|1.449312|1.64368|
|8|All|196|9.057598|9.930676|0.91208|
|8|1536 × 256|56|0.400664|1.778012|0.22534|
|8|1536 × 1536|56|0.889914|1.939191|0.45891|
|8|1536 × 8960|56|4.998385|4.113837|1.21502|
|8|8960 × 1536|28|2.708097|2.277130|1.18926|
|32|All|196|10.276079|23.826295|0.43129|
|32|1536 × 256|56|0.375470|1.878114|0.19992|
|32|1536 × 1536|56|1.190158|3.188014|0.37332|
|32|1536 × 8960|56|5.434607|12.170249|0.44655|
|32|8960 × 1536|28|3.287575|6.489308|0.50661|

Shape groups use separate captures and are timed independently. The all-matrix timings are direct observations.

### Complete integer sweep, R=8

B=1 nondominated Active points by lower PPL and lower wall across all measured ranks are 1/8, 17/8, 18/8, 26/8, 27/8, 28/8, 30/8, 34/8, 36/8, 38/8, 39/8, 40/8.

B=8 nondominated Active points by lower PPL and lower wall across all measured ranks are 1/8, 17/8, 18/8, 26/8, 27/8, 28/8, 30/8, 34/8, 36/8, 38/8, 39/8, 40/8.

B=32 nondominated Active points by lower PPL and lower wall across all measured ranks are 1/8, 17/8, 18/8, 26/8, 27/8, 28/8, 30/8, 34/8, 36/8, 38/8, 39/8, 40/8.

|K/R|Skipped %|PPL|KL|Null 1 PPL|Null 1 KL|× B1|× B8|× B32|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|1/8|98.4375|118634.441968|8.986118|26774.694448|7.479357|1.59384|1.57524|1.29376|
|2/8|96.8750|225119.326684|9.619399|24915.211391|7.409469|1.55391|1.48629|1.09960|
|3/8|95.3125|1222461.748923|11.283578|23287.461941|7.340209|1.51512|1.33744|0.97820|
|4/8|93.7500|1089705.041034|11.168006|21788.270204|7.272636|1.47949|1.25774|0.88275|
|5/8|92.1875|1420126.044466|11.443626|20217.462527|7.207031|1.44055|1.31580|0.81357|
|6/8|90.6250|971265.151165|11.061196|19112.621914|7.147541|1.40845|1.21898|0.72885|
|7/8|89.0625|406888.930201|10.193245|18010.861187|7.097352|1.37706|1.12026|0.67502|
|8/8|87.5000|357640.659403|10.070611|17061.655427|7.047563|1.34532|1.15600|0.62810|
|9/8|85.9375|308450.801072|9.909197|15977.120311|6.997293|1.30503|1.03924|0.56458|
|10/8|84.3750|255269.140128|9.720250|15761.356980|6.977335|1.28595|1.04168|0.54344|
|11/8|82.8125|310224.934917|9.901942|15455.211318|6.956618|1.25855|0.98220|0.51256|
|12/8|81.2500|237631.289315|9.661460|14801.493869|6.914558|1.23286|0.99085|0.47749|
|13/8|79.6875|219028.630087|9.561528|14607.367746|6.906517|1.20725|0.91845|0.45811|
|14/8|78.1250|207171.998115|9.517774|14644.997601|6.899481|1.18386|0.91208|0.43129|
|15/8|76.5625|148079.201926|9.177703|14090.764615|6.875114|1.16095|0.86177|0.40911|
|16/8|75.0000|132541.066580|9.075344|13917.406213|6.859735|1.13909|0.83065|0.38919|
|17/8|73.4375|103560.465489|8.814172|14285.196220|6.867691|1.11715|0.83843|0.37640|
|18/8|71.8750|88955.565719|8.703431|14233.246023|6.868745|1.09673|0.82922|0.35668|
|19/8|70.3125|109726.888574|8.874008|14518.541825|6.893716|1.07730|0.77322|0.34168|
|20/8|68.7500|114265.196227|8.931865|14749.554357|6.904815|1.05858|0.75244|0.33048|
|21/8|67.1875|138792.867505|9.118584|14949.001937|6.923777|1.03905|0.72168|0.31345|
|22/8|65.6250|146582.391116|9.178529|14949.891211|6.929840|1.02102|0.71867|0.30765|
|23/8|64.0625|142765.331033|9.192627|15128.086795|6.943737|1.00435|0.70839|0.29174|
|24/8|62.5000|105594.603626|8.843072|15231.047726|6.937479|0.98759|0.68755|0.28126|
|25/8|60.9375|124994.986775|9.043530|15246.232579|6.938490|0.97152|0.66221|0.27235|
|26/8|59.3750|76169.849485|8.554953|15438.590716|6.961388|0.95598|0.66460|0.26614|
|27/8|57.8125|66961.558792|8.445598|16175.774387|7.003696|0.94097|0.64483|0.25804|
|28/8|56.2500|59027.327947|8.287217|17039.528667|7.070547|0.92690|0.61076|0.25068|
|29/8|54.6875|60234.792110|8.295597|17180.237692|7.085282|0.91176|0.60447|0.24322|
|30/8|53.1250|40631.173015|7.925900|18145.609947|7.139816|0.89830|0.60338|0.23413|
|31/8|51.5625|63592.526589|8.347783|17247.799990|7.109361|0.88525|0.57242|0.22779|
|32/8|50.0000|46292.131502|8.056020|18298.628565|7.171889|0.87243|0.56854|0.22623|
|33/8|48.4375|59092.374963|8.266114|18044.513430|7.161422|0.85943|0.55763|0.21552|
|34/8|46.8750|40114.084046|7.852647|18293.773487|7.152132|0.84748|0.54858|0.21057|
|35/8|45.3125|46724.550315|8.012038|18572.986808|7.159990|0.83569|0.51904|0.20526|
|36/8|43.7500|30933.406023|7.672437|19298.975085|7.180767|0.82441|0.51819|0.20052|
|37/8|42.1875|31172.556175|7.631000|18758.769395|7.171866|0.81176|0.51639|0.19638|
|38/8|40.6250|23909.382718|7.339104|18719.395169|7.192745|0.80156|0.50761|0.19117|
|39/8|39.0625|23715.228783|7.336877|21889.187421|7.324024|0.79082|0.49595|0.18696|
|40/8|37.5000|19271.010659|7.193963|21146.893714|7.290081|0.78115|0.48278|0.18314|
|41/8|35.9375|30444.807858|7.584544|19394.435244|7.227164|0.77063|0.48536|0.17979|
|42/8|34.3750|22741.842728|7.263853|20983.192745|7.312513|0.76070|0.46776|0.17699|
|43/8|32.8125|29363.852597|7.537898|20524.284734|7.301959|0.75165|0.45948|0.17265|
|44/8|31.2500|48298.850729|8.077880|20156.583425|7.301961|0.74199|0.45793|0.16820|
|45/8|29.6875|50271.975872|8.113024|21799.478114|7.343122|0.73286|0.44625|0.16589|
|46/8|28.1250|61069.029338|8.302432|22499.038110|7.391325|0.72401|0.44846|0.16216|
|47/8|26.5625|58023.188314|8.226883|24570.502687|7.443683|0.71528|0.43524|0.16004|
|48/8|25.0000|78862.770190|8.496309|21125.539823|7.304554|0.70717|0.42194|0.15565|
|49/8|23.4375|115085.826009|8.924579|20756.801267|7.306530|0.69836|0.41444|0.15339|
|50/8|21.8750|78206.838715|8.527739|23022.737964|7.362201|0.69058|0.41673|0.14899|
|51/8|20.3125|78689.809298|8.514333|22663.587985|7.321553|0.68262|0.41039|0.14749|
|52/8|18.7500|90083.685241|8.617327|21668.880791|7.310748|0.67448|0.40125|0.14639|
|53/8|17.1875|83235.573647|8.597886|22048.893312|7.329445|0.66741|0.39805|0.14367|
|54/8|15.6250|63265.205764|8.295221|20965.455375|7.242733|0.66020|0.39149|0.14002|
|55/8|14.0625|78044.303170|8.551237|18389.546178|7.193685|0.65319|0.38397|0.13841|
|56/8|12.5000|61352.491165|8.219212|18315.109662|7.136711|0.64617|0.37297|0.13695|
|57/8|10.9375|135883.882904|8.968484|21637.389487|7.293306|0.63890|0.37205|0.13248|
|58/8|9.3750|124316.119648|8.913278|20111.012067|7.186674|0.63229|0.36660|0.12991|
|59/8|7.8125|129026.385053|8.888078|20812.728714|7.205359|0.62600|0.36847|0.12927|
|60/8|6.2500|98135.610083|8.642748|18662.909154|7.088611|0.61974|0.35856|0.12638|
|61/8|4.6875|150043.556305|9.065615|21342.566222|7.222977|0.61297|0.35548|0.12533|
|62/8|3.1250|145650.334206|9.034598|26092.176505|7.373327|0.60688|0.35404|0.12240|
|63/8|1.5625|82695.921884|8.493891|44874.767308|7.934658|0.60125|0.34524|0.12205|
|64/8|0.0000|77703.439912|8.406334|77703.439912|8.406334|0.59527|0.34138|0.12011|

## Synthetic 4096 × 4096 stack, L=32

The synthetic arm preserves the V2 construction, seed 324, FP16 dense baseline with scaling, Full 64/0 diagnostic and Hermitian LUT router. Its speedup applies to shared synthetic routes. The real model uses 64/8 as its full quality baseline. These are distinct workloads.

The B=1 path uses SIMT GEMV. Larger batches use one FP16 dot with FP32 accumulation per 16-channel panel, no low-part MMA. Intermediate synthetic outputs stay FP32 for residual updates and auditing. B=32 uses BN=64, giving 64 output CTAs on 48 SMs. This removes the 32-CTA grid limit. Achieved occupancy was not profiled. The U projection for B=8 and 32 shares X across all ranks in each 128-channel tile and reduces the partial sums separately. For B=32, R=8, the logical FP32 X and U reads per stack are 16.777216 + 4.194304 = 20.971520 MB, down from 268.435456 MB. This excludes partial buffers and makes no DRAM-counter claim. B=1 retains vector reductions.

Preheat took 2.101342 s. A deliberate idle interval let the controller return to normal before the live ramp. Each adaptive pair alternates AB then BA, shares a published sensor word, phase and budget, and executes successively before the next publication and within 50 ms of the sample timestamp. Null selects a shuffled table from lagged telemetry. The recorder defers starts after 46 ms. Across adaptive and forced regime comparisons, 8,120 pairs were retained and 0 boundary pairs rejected. The live ramp and steady windows both contribute. Fixed uses separate forced-normal windows and Full and Dense run their own windows. The A/B pairing removes regime mix. A sub-epoch DVFS change can still occur.

Step wall starts before policy lookup and ends after event synchronization. It includes command writes, CUDA events and graph submission. It excludes between-pair pacing, logging, interlock waits and warm-up. CUDA events measure replay. Read tax charges the packed-word read, decode, route-table choice and graph selection. NVML W is weighted by each step's wall duration using its latest snapshot. J/step is W × mean wall seconds, and EDP is J/step × mean wall seconds. Both members of a pair use the same board sample. This estimates gross GPU energy with sensor lag, including idle draw. It cannot resolve sub-millisecond power differences or CPU consumption. All × columns use the same batch's Dense baseline.


|B|Arm|Steps|Cool|Wall ms|Event ms|W|J/step|EDP J·s|Read ns|Tax %|Wall ×|EDP ×|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|Dense|228|0|3.694962|3.684235|78.7649|0.29103332|0.00107535712|0.00|0.00000|1.0000|1.0000|
|1|Full|660|0|1.273802|1.263140|75.7312|0.09646657|0.000122879309|0.00|0.00000|2.9007|8.7513|
|1|Fixed|1663|0|0.503721|0.450520|74.2603|0.03740649|1.88424454e-05|131.88|0.02618|7.3353|57.0710|
|1|MCP|2976|2387|0.383557|0.373973|67.2860|0.02580806|9.89887322e-06|110.82|0.02889|9.6334|108.6343|
|1|Null|2976|2387|0.386529|0.374512|67.0516|0.02591737|1.00178065e-05|156.55|0.04050|9.5593|107.3446|
|8|Dense|217|0|3.876470|3.866277|79.5586|0.30840653|0.00119552868|0.00|0.00000|1.0000|1.0000|
|8|Full|475|0|1.772917|1.761616|79.9243|0.14169922|0.000251221008|0.00|0.00000|2.1865|4.7589|
|8|Fixed|1483|0|0.565157|0.555208|78.7172|0.04448757|2.51424629e-05|137.34|0.02430|6.8591|47.5502|
|8|MCP|2328|1298|0.489179|0.479143|69.0519|0.03377874|1.65238656e-05|117.39|0.02400|7.9244|72.3516|
|8|Null|2328|1298|0.493904|0.480824|69.0695|0.03411368|1.68488692e-05|173.05|0.03504|7.8486|70.9560|
|32|Dense|261|0|3.228421|3.217811|79.9637|0.25815659|0.000833438176|0.00|0.00000|1.0000|1.0000|
|32|Full|304|0|2.770314|2.759880|79.9705|0.22154334|0.000613744711|0.00|0.00000|1.1654|1.3580|
|32|Fixed|968|0|0.867246|0.856029|79.3672|0.06883088|5.96933279e-05|142.02|0.01638|3.7226|13.9620|
|32|MCP|1717|1446|0.674362|0.663644|71.8961|0.04848395|3.26957194e-05|129.24|0.01916|4.7874|25.4907|
|32|Null|1717|1446|0.673272|0.662863|71.8948|0.04840477|3.2589588e-05|172.87|0.02568|4.7951|25.5738|

### Equal-budget pairing and regime changes

|B|MCP vs Null wall %|Cool mix Δ|Live 14 ms|Live 10 ms|Drop %|Forced 14 ms|Forced 10 ms|Drop %|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|1|-0.76870|0|0.462865|0.363988|21.36186|0.459928|0.363874|20.88464|
|8|-0.95650|0|0.552262|0.439122|20.48661|0.555956|0.448450|19.33716|
|32|+0.16182|0|0.838890|0.643527|23.28833|0.854435|0.657402|23.06001|

Paired wall differences below are MCP minus Null in microseconds. A negative value favors MCP. Order sensitivity and the lag of the sampled 0x4 flag limit interpretation of small differences.

|B|K/R|Pairs|0x4 pairs|All Δ µs|MCP first Δ µs|Null first Δ µs|
|---|---:|---:|---:|---:|---:|---:|
|1|14/8|589|359|-13.61964|-0.31656|-26.96796|
|1|10/4|2387|570|-0.34374|+0.12998|-0.81866|
|8|14/8|1030|418|-9.35053|-15.12649|-3.52954|
|8|10/4|1298|976|-1.05309|+0.64764|-2.76432|
|32|14/8|271|134|+1.06227|+2.30255|-0.20577|
|32|10/4|1446|1218|+1.09456|+1.22850|+0.96025|

The longest single observation was 72.472171 ms wall and 0.491520 ms event for B=1 Fixed. It remains in the mean. Both Fixed and Adaptive meet ≥3× speed, ≥4× EDP gain, ≤5% MCP overhead and ≤0.1% policy tax. The forced comparison interleaves the two budgets on the same snapshots as a sensitivity check. The live drops all clear 15%. Live normal and cool observations can have different clocks and temperatures.

The 20 Hz SEIG-5 daemon keeps V2's five-channel diagonal filter and three spectral observations per tick. It enters cool at upper ≥0.98 and exits at ≤0.92, subject to 72 °C and 3,600 MiB soft overrides. It pauses new work at 78 °C until ≤75 °C. There were 3,415 samples, median spacing 49.99978 ms and largest gap 227.58290 ms including initialization. 350 samples had the pause flag. 2558 had the software power cap 0x4.

Across the complete trace, controller changes occurred at samples 120, 149, 204, 267, 287, 346, 376, 2809, 2847. From the post-idle ramp through the final synthetic window, samples [170, 584), there were 5 changes. This exceeds the limit even though there were 0 consecutive-tick reversals. A separate CPU stress test with 100 alternating 74.39/74.41 W ticks between a high and low plateau produced no deadband reversals. It does not override the live result.


|Sample|New K/R|GPU °C|Board W|Posterior upper|SM MHz|Throttle|
|---|---:|---:|---:|---:|---:|---:|
|204|10/4|64|75.037|0.9829663|1695|0x4|
|267|14/8|66|68.777|0.9176201|1710|0x400|
|287|10/4|67|78.615|0.9992892|1635|0x4|
|346|14/8|68|66.603|0.9101867|1710|0x400|
|376|10/4|70|78.594|0.9996150|1605|0x4|

### Numerical checks

|B|Arm|Worst local L2|Worst chain L2|Chain ≥0.001|Comparisons|
|---|---:|---:|---:|---:|---:|
|1|Dense|0.000312723103|0.00162166648|21|32|
|1|Full|4.79702294e-07|2.65966332e-06|0|32|
|1|14/8|2.45973837e-07|1.57671025e-06|0|64|
|1|10/4|2.17641443e-07|1.16731883e-06|0|64|
|8|Dense|0.000297883933|0.00166407961|21|32|
|8|Full|0.000210479062|0.00114116899|9|32|
|8|14/8|0.000215081731|0.00120740023|15|64|
|8|10/4|0.00021505903|0.00116607978|14|64|
|32|Dense|0.000295143458|0.00167134462|21|32|
|32|Full|0.000208987331|0.00116258906|9|32|
|32|14/8|0.000211060731|0.00114638871|16|64|
|32|10/4|0.000213600739|0.00118784525|17|64|

Local L2 uses the measured preceding input with an FP32 product. Chain L2 propagates an independent FP32 result through every layer. Both routed regimes include the active table and null table 19. No failed layers were discarded. Paired-RoPE Hermitian XOR passed 160/160 on GPU in FP64 and 160/160 in the FP32 router at positions 4095 and 1,000,000 for key counts 4 and 8. Peak normalized feature drift was 5.55111512e-17.

## Safety and reproducibility

The single guarded worker used NVIDIA GeForce RTX 3080 Laptop GPU, sm_86, PyTorch 2.15.0+cu132, CUDA 13.2 and Triton 3.9.0. The supervisor measured 173.588521 s against 420 s. The run used offline mode, expandable segments, the isolated aletheia-gpu interpreter and the host guard with 12 GiB minimum and idle GPU required. Peak GPU temperature was 78 °C. Fault samples under 0xc8 numbered 0. Peak PyTorch allocated / reserved / sampled NVML use was 2922.362793 / 3406.000000 / 3671.000000 MiB, all below 4,096 MiB. Exit allocation was 0 B and post-worker nvidia-smi read 2.0 MiB.

Run `./verify_v3.sh` for isolated CPU reconstruction from `replay_v3.json`. It hides CUDA, sets offline mode and compares `-I -B`, `-I -O -B` and `-I -B -W error` bytewise. Stderr was empty in all modes. The V3 source AST scan found zero bare assertions. The replay verifies the source and trace digests, recomputes decisions, metrics and gates from saved observations and checks operator evidence. It does not re-run the checkpoint or GPU products. All 24 mutations were caught independently of the trace checksum.

Faults tested include allocated_exit, post_exit_mib, peak_mib, warm, split leak, token reuse, missing layer, rotation, XOR, packing, kernel accuracy, real kernel accuracy, null swap, NVML 0x8, NVML 0x40, NVML 0x80, one-tick chatter, filter, pair mismatch, null command, epoch, duplicate draw, KL sign, frontier gap.

- Raw replay SHA-256 `96cc13286438ce7c718e2e8e076c789c571d73b3913779906e083a7ec6fc1cb5`
- Three-mode stdout SHA-256 `954587c9e34dcf9fb8487efc2705a185523b8cea0adf61ecfaaecf0d4783301b` in `r4_v3.json`
- Preregistration SHA-256 `ecdf445e868a28f68d3b7c121a477beb88fe68e691013c8228825837cfddaf18`
