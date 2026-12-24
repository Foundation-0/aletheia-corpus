# W3-A Cartan circuits — evidence and limits

**Verdict:** No model meets either script discriminator. Static OV operators do not show the proposed skew-dominant Lie signature; mid-layer individual heads are more symmetric than the matched random products. The stronger claim that RMSNorm, high-dimensional concentration and cancellation *cause* angularity is not established. This is a descriptive CPU study, not a causal intervention. Quantization was not measured.

## Provenance and controls

Seed 207, 24 prompts × 4 sampled positions = 96 states/model, single cached checkpoints; FP32 forward and heavy matrix products, FP64 summaries. Entry/exit are each max(2, round(0.15 × layers)) layers. A uses eight shuffled-distance nulls and 16 state-shuffles; B uses 160 Gaussian product draws and 20 mismatched KV pairs per model; C uses 384 observed rows (73,536 unordered pairs), 128-row null samples and 16 draws per null. Model checkpoints and all per-layer/null data are in [the JSON](w3a_r4_A.json).

AST inspection finds zero bare assertions. Original JSON had all four models, all layers and 36 involution tests, 6,214 finite floating values and zero JSON nulls or nonfinite values. Its p-values are invalid: for example qwen05 layer 12 up has one antipodal pair at 0.3, null mean 1.5153541626e-15, but recorded p ≈ 1; the correct Poisson tail is ≈ 1.5153541626e-15. The source had been edited after the original results: its current lower-gamma tail agrees with scipy.stats.poisson.sf on five representative inputs. The rerun replaces the stale results; the original is preserved as w3a_results_original.json. Underflow may give 0 in JSON, meaning below floating-point resolution, not mathematical zero. The Poisson model is an approximation since pair events share rows; it is not a calibrated p-value for the empirical permutation null, and multiple thresholds/matrices/layers were inspected.

**Original versus rerun:** The original had 32 prompts × 5 positions = 160 states, and 192-row empirical involution nulls; the current script uses 24 × 4 = 96 and 128 rows. The battery also changed, so live metrics and null draws are not an exact replay and the p-value repair is not the only difference. Original per-layer records and tests remain in the preserved JSON. The following table gives original mid-zone results for comparison; source lineage beyond the observed file differences has not been independently reconstructed.

| original model | radial attention / MLP | cos attention-MLP | radial correlation | head / summed OV skew | 0.3 antipodal count across 9 matrices |
|---|---|---:|---:|---|---:|
| qwen05 | 0.045672654 / 0.022576064 | -0.1681596 | -0.22556977 | 0.41201232 / 0.43692278 | 52 |
| smollm2 | 0.064674003 / 0.083333217 | -0.13142153 | -0.41319744 | 0.42393349 / 0.46217277 | 62 |
| qwen15 | 0.09075708 / 0.028005244 | -0.21982282 | -0.36979346 | 0.40762169 / 0.4499206 | 20 |
| qwen15i | 0.09547358 / 0.032790873 | -0.22769835 | -0.43243935 | 0.40764492 / 0.44995919 | 20 |

## Probe A: sub-block geometry

Radial fraction is energy weighted: Σ⟨Δ,u⟩²/Σ||Δ||². Attention is measured from the pre-attention state; MLP from the post-attention state, so their fractions do not establish a common-basis additive attribution. Angular = 1 − radial. Entry norm growth is not equivalent to proof that either sub-block builds a gate. Rows show entry / mid / exit zone means.

| model | attention radial E/M/X | MLP radial E/M/X | full-update angular E/M/X | attention κ E/M/X | MLP κ E/M/X | cos(attn,MLP) E/M/X | radial corr E/M/X |
|---|---|---|---|---|---|---|---|
| qwen05 | 0.028687789/0.053561318/0.075729417 | 0.024145071/0.022206917/0.15971357 | 0.96996564/0.97054409/0.84351243 | 2.960345/2.0716895/2.1623373 | 2.7606793/2.0203013/1.8940815 | -0.0057400644/-0.16957495/-0.042910477 | 0.27715711/-0.16550732/-0.035340989 |
| smollm2 | 0.13464982/0.066977298/0.26097393 | 0.1630626/0.086801356/0.14452488 | 0.84395507/0.9183887/0.75820144 | 3.8079014/1.9389692/2.0952905 | 3.7434442/1.4441118/1.4166395 | -0.063241578/-0.14295274/0.16348697 | -0.26981109/-0.44884667/-0.24661488 |
| qwen15 | 0.0067166937/0.097398388/0.15773375 | 0.018205917/0.028641716/0.1885839 | 0.98727106/0.96506937/0.79596285 | 2.822772/2.0262085/2.1690761 | 2.595608/1.5280904/2.0510411 | -0.043066453/-0.23400754/-0.0057742747 | -0.079759436/-0.31755837/-0.023728033 |
| qwen15i | 0.0069340034/0.10420756/0.15467692 | 0.017967081/0.033773207/0.22444094 | 0.98756123/0.96279014/0.75823145 | 3.2734046/1.887126/2.2697989 | 2.1626422/1.6384895/1.4096254 | -0.046198852/-0.24411033/-0.01834068 | -0.078219758/-0.34332197/0.043232232 |

Both sub-blocks are predominantly angular at mid depth, but their relative radial shares vary by model. Qwen exit radial share is larger for MLP, while SmolLM2 exit share is larger for attention. Negative mid cosine and negative radial correlation indicate associated cancellation, not its causal contribution; SmolLM2 exit cosine is positive. κ is the max/min observed pairwise distance ratio, sensitive to extrema and sampled points; it is not a global Lipschitz certificate. Shuffled κ, shuffle and Gaussian cosine controls, sample pair counts, norms and rank are retained in the JSON. Singular-value participation ratio is not the conventional squared-eigenvalue effective rank.

Additional mid-zone diagnostics: z is the mean of per-layer shuffle-standardized cosines, not a pooled z or a p-value. κ nulls are means of per-layer shuffled-map values. Norm growth is the mean of statewise ||h_next||/||h||.

| model | norm growth E/M/X | effective rank attn M | effective rank MLP M | cos shuffle z M | κ shuffle attn / MLP M |
|---|---|---:|---:|---:|---|
| qwen05 | 4.0979626/1.0847562/1.1588735 | 22.627169 | 27.229837 | -14.285096 | 1.1123066e+15 / 2.0784321e+15 |
| smollm2 | 4.8215177/1.0839607/1.1500482 | 26.345793 | 33.375993 | -14.12522 | 8.6935482e+14 / 5.9176112e+14 |
| qwen15 | 5.985535/1.077904/1.1724748 | 23.688974 | 28.84826 | -14.399476 | 7.8828254e+14 / 3.7330262e+14 |
| qwen15i | 5.9380371/1.0773377/1.1506559 | 23.983897 | 29.08373 | -14.168023 | 4.5854506e+14 / 8.4834029e+14 |

The shuffled κ values around 10^15 are extreme and undermine their use as a well-behaved null: the routine keeps shuffled output distances whenever merely > 0, while the Gram-based distance formula can suffer cancellation near zero. Near-duplicate states and floating-point effects require investigation before these null ratios can support inference; the precise cause was not isolated here.

## Probe B: Cartan and hypothesis test

For M = OV, S=(M+Mᵀ)/2 and K=(M−Mᵀ)/2, ||M||²=||S||²+||K||². The standard skew fraction ||K||²/||M||² is 0 for symmetric, 1 for skew and ≈0.5 for random isotropic products. The prompt’s doubled denominator convention gives twice this number and must not be called a fraction. The summed static operator omits attention scores, token mixing, biases, RMSNorm and nonlinearities; it is not the full attention Jacobian.

| model | head skew E/M/X | summed skew E/M/X | Gaussian mean ± SD | mismatched mean | mid tangent ratio attn / MLP | mid cos | mid radial correlation | verdict |
|---|---|---|---|---|---|---|---|---|
| qwen05 | 0.46487392/0.41201232/0.47185602 | 0.46923771/0.43692278/0.43959619 | 0.49932157 ± 0.00084835461 | 0.49945945 | 1.2241642 / 1.1523979 | -0.16957495 | -0.16550732 | neither |
| smollm2 | 0.46921616/0.42393349/0.39623584 | 0.48552046/0.46217277/0.35123122 | 0.49959796 ± 0.00068151452 | 0.49961857 | 1.0557849 / 1.0137125 | -0.14295274 | -0.44884667 | neither |
| qwen15 | 0.47545063/0.40762169/0.4565725 | 0.47598213/0.4499206/0.3956879 | 0.49965105 ± 0.00049577617 | 0.4997952 | 1.1229688 / 1.0065469 | -0.23400754 | -0.31755837 | neither |
| qwen15i | 0.47545554/0.40764492/0.45657916 | 0.47597509/0.44995919/0.39579562 | 0.4995853 ± 0.00048222894 | 0.49979015 | 1.1205586 / 1.0081585 | -0.24411033 | -0.34332197 | neither |

The null SD is the dispersion of sampled null heads, not a standard error for a layer-average, and resulting z scores are descriptive, not inferential p-values. The strict geometry rule requires both tangent ratios < 0.5, but they exceed 1. Thus neither model-level test supports H_Geometry even though cancellation is observed. Ratios compare observed absolute cosine with state-shuffled vectors, not isotropic random directions. Low radial energy is not proof of random-dimensional concentration: weighted radial fraction and unweighted mean cosine² differ. RMSNorm is not ablated. The per-head mean is unweighted across heads; summed operator and sample selection can change the conclusion. The code calls its criteria pre-registered; no independent dated preregistration was verified here.

## Probe C: instruction tuning and involution

Qwen 1.5B Instruct − Base, layerwise summary. Different checkpoints, not a controlled training intervention; prompt tokenization and state clouds can differ. OV skew is attention only; no MLP Cartan decomposition was computed. Since symmetric fraction = 1 − skew fraction per operator, its signed delta is minus the skew delta; this is a fraction, not an absolute energy change. Comparing raw delta magnitudes across metrics of different units is invalid.

| metric | mean signed delta | mean absolute delta | maximum absolute delta |
|---|---:|---:|---:|
| probeA.radial_frac_attn | 0.0044580485 | 0.0081631538 | 0.026439729 |
| probeA.radial_frac_mlp | 0.0087536647 | 0.0089048811 | 0.092949175 |
| probeA.kappa_attn | -0.020579627 | 0.7419027 | 2.2515193 |
| probeA.kappa_mlp | -0.074626582 | 0.42093315 | 2.2244671 |
| probeA.cos_attn_mlp_mean | -0.0094589675 | 0.012252908 | 0.057610476 |
| probeA.radial_cancel_corr | -0.0086168693 | 0.052606454 | 0.16760657 |
| probeA.norm_growth | -0.010306916 | 0.013248141 | 0.18645565 |
| probeA.eff_rank_attn | 0.30351816 | 0.49213462 | 1.3414458 |
| probeA.eff_rank_mlp | 0.13729341 | 0.29218088 | 0.88976067 |
| probeB_static.skew_head_mean_std | 1.8249181e-05 | 2.1422315e-05 | 7.115953e-05 |
| probeB_static.skew_sum_std | 4.1940245e-05 | 6.0254458e-05 | 0.00020528472 |
| probeB_live.cos_h_dhattn_meanabs | 0.0074237448 | 0.010660074 | 0.033832333 |
| probeB_live.cos_h_dhmlp_meanabs | 0.016960234 | 0.017636892 | 0.094818744 |
| probeB_live.tangent_ratio_attn | -0.0097782269 | 0.02689131 | 0.093457675 |
| probeB_live.tangent_ratio_mlp | 0.0028582232 | 0.035243604 | 0.15922173 |

Quantization comparison: **not measured**. Hone is excluded due to its fused block and packed linears; no matched quantized/unquantized intervention exists here. A whole-block result elsewhere cannot be attributed to quantization, MLP, attention or a Cartan component without a matched test.

Each row below reports all 36 sampled matrix/layer tests. a0.3/a0.5/a0.7 and p0.3/p0.5/p0.7 are observed antipodal pair counts and one-sided Poisson-model p-values against the analytic independent uniform-direction null. g/c are mean empirical maximum antipodal cosine for Gaussian/within-row permutation nulls, using fewer rows than observed. max+ is the positive-cosine control; high values warn that correlation and anisotropy are not uniquely antipodal. All mutual nearest-antipodal counts at 0.9 are zero both observed and null. No global neuron involution or function-level symmetry follows from these weight-row tests.

| model | layer | matrix | max− | max+ | counts 0.3/0.5/0.7 | p 0.3/0.5/0.7 | null max g/c |
|---|---:|---|---:|---:|---|---|---|
| qwen05 | 0 | gate_proj | 0.29962545 | 0.47476111 | 0/0/0 | 1/1/1 | 0.12483979 / 0.12839458 |
| qwen05 | 0 | up_proj | 0.25243315 | 0.22373096 | 0/0/0 | 1/1/1 | 0.13334849 / 0.12343482 |
| qwen05 | 0 | down_proj_T | 0.58123111 | 0.57816193 | 13/2/0 | 3.5678253e-203/2.8889104e-106/1 | 0.12591658 / 0.12527124 |
| qwen05 | 12 | gate_proj | 0.41489052 | 0.4277087 | 7/0/0 | 3.6405625e-108/1/1 | 0.12709591 / 0.12479981 |
| qwen05 | 12 | up_proj | 0.31845786 | 0.31305445 | 1/0/0 | 1.5153542e-15/1/1 | 0.12687922 / 0.1277683 |
| qwen05 | 12 | down_proj_T | 0.4002158 | 0.48423211 | 18/0/0 | 2.7727685e-283/1/1 | 0.12904873 / 0.12788799 |
| qwen05 | 23 | gate_proj | 0.57140982 | 0.94067653 | 5/1/0 | 6.6587006e-77/2.4037098e-53/1 | 0.1265432 / 0.12342693 |
| qwen05 | 23 | up_proj | 0.32214912 | 0.41228327 | 3/0/0 | 5.7995085e-46/1/1 | 0.12787374 / 0.12616341 |
| qwen05 | 23 | down_proj_T | 0.56471654 | 0.47944705 | 5/2/0 | 6.6587006e-77/2.8889104e-106/1 | 0.12152794 / 0.12871149 |
| smollm2 | 0 | gate_proj | 0.26417886 | 0.38357412 | 0/0/0 | 1/1/1 | 0.11881947 / 0.12197785 |
| smollm2 | 0 | up_proj | 0.22728106 | 0.19139722 | 0/0/0 | 1/1/1 | 0.12188402 / 0.12202139 |
| smollm2 | 0 | down_proj_T | 0.56910109 | 0.53708158 | 5/1/0 | 1.5725769e-83/2.3331786e-57/1 | 0.12272431 / 0.12567165 |
| smollm2 | 16 | gate_proj | 0.53099704 | 0.33619222 | 4/1/0 | 1.0975474e-66/2.3331786e-57/1 | 0.11997363 / 0.12229258 |
| smollm2 | 16 | up_proj | 0.30927809 | 0.4351526 | 1/0/0 | 7.1640503e-17/1/1 | 0.12349088 / 0.12621837 |
| smollm2 | 16 | down_proj_T | 0.89299655 | 0.89252255 | 23/7/3 | 0/0/0 | 0.12169159 / 0.11982429 |
| smollm2 | 31 | gate_proj | 0.4710662 | 0.92864526 | 13/0/0 | 2.1027219e-220/1/1 | 0.12506245 / 0.12310259 |
| smollm2 | 31 | up_proj | 0.37410515 | 0.49546231 | 4/0/0 | 1.0975474e-66/1/1 | 0.12124175 / 0.12222635 |
| smollm2 | 31 | down_proj_T | 0.66849803 | 0.57920876 | 12/3/0 | 3.8156327e-203/2.1168627e-171/1 | 0.12078395 / 0.12685218 |
| qwen15 | 0 | gate_proj | 0.42184725 | 0.49726088 | 1/0/0 | 9.0911949e-29/1/1 | 0.09499593 / 0.096697987 |
| qwen15 | 0 | up_proj | 0.4285315 | 0.33213297 | 1/0/0 | 9.0911949e-29/1/1 | 0.098443515 / 0.096479094 |
| qwen15 | 0 | down_proj_T | 0.33134301 | 0.31609851 | 4/0/0 | 2.8462473e-114/1/1 | 0.093805257 / 0.095969756 |
| qwen15 | 14 | gate_proj | 0.25678642 | 0.29389962 | 0/0/0 | 1/1/1 | 0.097320694 / 0.10001174 |
| qwen15 | 14 | up_proj | 0.232658 | 0.36600685 | 0/0/0 | 1/1/1 | 0.098724579 / 0.096033687 |
| qwen15 | 14 | down_proj_T | 0.44453219 | 0.7101266 | 5/0/0 | 5.1751577e-143/1/1 | 0.098474921 / 0.09980783 |
| qwen15 | 27 | gate_proj | 0.43559934 | 0.34303449 | 4/0/0 | 2.8462473e-114/1/1 | 0.09532962 / 0.096097569 |
| qwen15 | 27 | up_proj | 0.60740653 | 0.41123609 | 2/1/0 | 4.1324912e-57/1.9230528e-93/1 | 0.099731921 / 0.09579452 |
| qwen15 | 27 | down_proj_T | 0.69411842 | 0.36470812 | 3/1/0 | 1.2523094e-85/1.9230528e-93/1 | 0.09607044 / 0.095495123 |
| qwen15i | 0 | gate_proj | 0.42208192 | 0.49777137 | 1/0/0 | 9.0911949e-29/1/1 | 0.09603104 / 0.09652121 |
| qwen15i | 0 | up_proj | 0.42827738 | 0.33186995 | 1/0/0 | 9.0911949e-29/1/1 | 0.094587547 / 0.093909121 |
| qwen15i | 0 | down_proj_T | 0.33189047 | 0.31571842 | 4/0/0 | 2.8462473e-114/1/1 | 0.095029873 / 0.09959478 |
| qwen15i | 14 | gate_proj | 0.25654367 | 0.29547094 | 0/0/0 | 1/1/1 | 0.099307111 / 0.095442221 |
| qwen15i | 14 | up_proj | 0.2325525 | 0.36511978 | 0/0/0 | 1/1/1 | 0.095750295 / 0.096258366 |
| qwen15i | 14 | down_proj_T | 0.44421253 | 0.70953645 | 5/0/0 | 5.1751577e-143/1/1 | 0.095064665 / 0.09743288 |
| qwen15i | 27 | gate_proj | 0.43560768 | 0.34363382 | 4/0/0 | 2.8462473e-114/1/1 | 0.095739342 / 0.097796814 |
| qwen15i | 27 | up_proj | 0.60755483 | 0.41150239 | 2/1/0 | 4.1324912e-57/1.9230528e-93/1 | 0.096260808 / 0.097656214 |
| qwen15i | 27 | down_proj_T | 0.69340218 | 0.36458793 | 3/1/0 | 1.2523094e-85/1.9230528e-93/1 | 0.098837504 / 0.095381682 |

The permutation null is coordinate-shuffled and ignores neuron coupling; 128-row maxima cannot be directly compared as if sampled at 384 rows. Exceeding an isotropic null can signal structured weights rather than a Z/2 pairing. Empirical tail rates and the null extrema are in JSON. The fixed 0.9 threshold and sampled rows leave weaker, different, or unsampled pairings unresolved.

## Recursive why-peel: Law 3/4/5 and T1–T4

Law 3 pairs each result with the controls above; Law 4 tests what each control fails to preserve; Law 5 requires a falsifier. Here T1 examines instrument/prototype, T2 confounds or basis, T3 a matched null or reversal, and T4 the surviving bounded claim and a falsifying observation.

**A — gate and transport.** T1: reconstruct subblock updates and full residual using hooks; inspect sampling and near-zero pair distances. T2: depth, residual base and token selection change fractions; attention and MLP use different base vectors. T3: shuffle state pairings and compare equal-sized Gaussian directions; negative mid cosine survives as an observation, not a proof of radial causal cancellation. T4: the measured zone averages are bounded to these states; repeat with same-base radial projections, prompt splits and sub-block ablations. A matched ablation eliminating the putative gate attribution falsifies that attribution.

**B — Lie vs geometry.** T1: check trace identities on explicitly constructed small matrices and compare static OV against actual attention Jacobian. T2: skew fractions depend on the chosen Euclidean residual coordinates, while attention mixing and RMSNorm are missing. T3: matched Gaussian and wrong-KV products are near 0.5, while measured heads are below; state shuffles challenge special tangency. T4: these sampled OV heads do not meet the declared skew-dominant rule; neither strict alternative passes. A replicated >0.5 skew excess meeting all thresholds would challenge the first conclusion; norm/concentration/cancellation interventions are required for the causal alternative.

**C — model and pairing.** T1: preserve exact checkpoint revisions and verify numerical Poisson survival, as the stale original fails this check. T2: checkpoint training and tokenization confound post-training attribution; sampled neuron rows and unmatched null sample size confound maximum comparison. T3: use positive-cosine and shuffled-coordinate controls and matched same-row-count permutations; none currently proves a function-preserving involution. T4: falsify claimed pairing with held-out matched-row tests and neuron interventions; falsify any quantization claim with an identical-checkpoint quantize/dequantize comparison. A zero observed count only bounds this sample and threshold.

**Puzzle-artwork synthesis.** The pieces are compatible but do not fill the causal picture: near-half OV skew, low-to-moderate radial energy, negative mid interaction and sparse antipodal tails describe distinct observables. The strict discrimination says neither hypothesis; the missing pieces are token-mixing-aware Jacobians, RMSNorm and radial/cancellation interventions, matched quantization, and a functional symmetry test. No universal law, causal explanation, or broad Z/2 symmetry is certified by this finite study.

## Reproducibility

Guard: bundled `publish/aletheia-corpus/expedition/plugins/aletheia-research/scripts/host_resource_guard.py`; the requested root-level path does not exist. Each run uses `python3 -I -B` guard, `--exec --min-mem-gib 12`, no GPU-idle requirement, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`; child modes A `-I -B`, B `-I -O -B`, C `-I -B -W error`. Canonical comparison recursively removes timing keys ending `seconds` and `debug_flag`/`__debug__`, sorts keys and retains all remaining values. R4: **PASS**.

- SHA-256 `probe_w3a_cartan_circuits.py`: `40d973449b099d204e85146a32f9a6e98e05a38a7bb723b36072b4b205bb79f5`

- SHA-256 `w3a_results_original.json`: `fa14a47e0b54c2a6597848599ee896ad7914fd08266eeb28ae470a15aea325d5`

- SHA-256 `w3a_r4_A.json`: `afcf4e26d66b64c5ee54fbcde89c8dca7a6f687aae3db27ef940125a2edf9600`; canonical `3904bf26a1f05675678cd819154b6fb137148dafb69c80ed1edb927eb318b887`

- SHA-256 `w3a_r4_B.json`: `f535a6f803c2930d17fbdab32b8074c018044af1585f2370b13197d5ab8e235c`; canonical `3904bf26a1f05675678cd819154b6fb137148dafb69c80ed1edb927eb318b887`

- SHA-256 `w3a_r4_C.json`: `4fe861113a1f373403b36459650b841d22f47ad6056ee545808d1c5944b96eaf`; canonical `3904bf26a1f05675678cd819154b6fb137148dafb69c80ed1edb927eb318b887`
