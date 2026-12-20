# W3-B · Which parts of the residual update change the next token?

**LPI-207 · Three frozen checkpoints · Offline CPU · $0, zero Claude or Neon calls**

The middle is locally tolerant but collectively sensitive. Every individual middle radial deletion stays below 0.05 nats. Removing all of them changes 6, 4 and 3 of 16 top choices in Qwen, SmolLM2 and Hone respectively. The proposed universal spherical middle with two privileged radial gates fails this test. An architecture that tracks direction and a separate scalar radius merits testing.

## Measured effects

Mean full-vocabulary forward KL in nats at 16 endpoints. E/M/X = first three / interior / last three block calls.

Model zone | radial zero | sphere lock | angular zero | matched tangent | radial/tangent
---|---:|---:|---:|---:|---:
qwen E | 0.0194701057 | 0.886955709 | 1.40522669 | 0.00530204363 | 3.67218889
qwen M | 0.00391869436 | 0.00859508887 | 0.1490265 | 0.00437828022 | 0.895030506
qwen X | 0.0698680826 | 0.0481768571 | 0.48419977 | 0.331369992 | 0.210846137
smol E | 0.00468769161 | 1.26939444 | 1.31318767 | 0.00242926134 | 1.92967777
smol M | 0.00285919249 | 0.00413112383 | 0.0393738876 | 0.00358454184 | 0.797645173
smol X | 0.0263278353 | 0.0183927585 | 0.2550359 | 0.197484427 | 0.133316007
hone E | 0.00734412979 | 0.00546836403 | 0.104851384 | 0.00318183708 | 2.30814137
hone M | 0.00133003375 | 0.00531885193 | 0.0706489748 | 0.000344298469 | 3.86302547
hone X | 0.00142474083 | 0.00083956224 | 0.0849979796 | 0.00249873137 | 0.570185673

Joint M removes radial updates throughout. Keep-only KL <0.05, miss through 64. Radial share vs R uses two-sided 500-permutation tests.
- qwen joint M 0.1534475678 (37.50% flips), first passing ranks L0=64, L1=4, L6=64, L12=16, L18=64, L23=miss, ρ=0.6904, p=0.001996
- smol joint M 0.8995339587 (25.00% flips), first passing ranks L0=64, L1=1, L8=1, L16=1, L24=8, L31=miss, ρ=0.7911, p=0.001996
- hone joint M 0.02077721712 (18.75% flips), first passing ranks L0=16, L1=16, L3=16, L6=1, L9=1, L11=16, ρ=0.5035, p=0.117764

Zone means weight layers equally. The ratio divides the two zone means. A miss means no tested rank passed. The raw artifact is [w3b_results.json](w3b_results.json). The appendix includes every block, both SVD directions and all 48 tests.

## Law 3 · Trust boundary and controls

- Qwen2.5-0.5B and SmolLM2-360M use the W2-C snapshot convention (probe_w2c_universal_cathedral.py:192 and probe_w2c_universal_cathedral.py:200). Hone-0-v2-600Cell-Muon-125M uses local model code. Model paths and token IDs are in the JSON. The 16 diverse prompts supply the first 15, 15 and 16 tokens respectively, with no padding (probe_w3b_causal_cathedral_surgery.py:208). These are truncated contexts. Each contributes one endpoint, including for cumulative edits. Prefixes are unchanged. There is no whole-sequence deletion, generation rollout, correctness test or independent test set.
- A layer is a decoder block call. Hooks capture actual inputs and raw outputs (probe_w3b_causal_cathedral_surgery.py:136). W2-C included boundary transforms in some state differences (probe_w2c_universal_cathedral.py:285). Here Qwen and Smol end before final RMSNorm (modeling_qwen2.py:392 and modeling_llama.py:404). Hone counts six shared blocks twice. Step offsets precede each loop, memory and output norm follow both (modeling_hone_v2.py:228). These transforms remain live and outside the edits. No optimizer effect can be isolated.
- FP32 eager eval with FP64 geometry and full-vocabulary log-softmax. Clean baseline and edited branches use the same weights. Each new branch begins at the clean block output and runs every downstream block. HF reuses prefix keys and values (probe_w3b_causal_cathedral_surgery.py:101). Hone caches dequantized weights and uses a hand-rolled last-query replay (probe_w3b_causal_cathedral_surgery.py:107, modeling_hone_v2.py:149). It rotates the last key and query at their original position, adds rotated key bias and sees every preceding key. The cumulative branch recomputes the projection on its own changed input, including the second step offset (probe_w3b_causal_cathedral_surgery.py:219).
- Unedited replay versus native forward gives KL 5.79e−12, 3.10e−12 and 5.08e−13, zero flips. The check at probe_w3b_causal_cathedral_surgery.py:240 rejects KL ≥1e−6 or any flip. A development cross-check with direct thin SVD and full Hone block replay differed by at most 6.25e−8 nats across individual edits with identical flip rates. Numerical floor effects matter for final sphere locks.
- At probe_w3b_causal_cathedral_surgery.py:55 write x=ru, Δ=cu+t, u unit and t perpendicular. R subtracts cu from y=x+Δ. S rescales y to radius r. A subtracts t. T subtracts cz for a seeded Gaussian unit tangent z drawn separately per endpoint and block. This matches the displacement magnitude exactly. It is a random perturbation, since an actual projection deletion would subtract (t·z)z and generally have different energy. One draw per site leaves directional uncertainty. A removes many coordinates and has no energy match to R. KL averages Σp log(p/q) in nats across prompts (probe_w3b_causal_cathedral_surgery.py:174).
- Geometry uses all 240/240/256 rows. κ is max/min positive pairwise Euclidean stretch excluding input distances ≤10⁻⁹ times median. Radial share is Σc²/Σ‖Δ‖². Relative update is mean length divided by mean input length. H uses energy masses in floor(log₂ singular value) bins (probe_w2c_universal_cathedral.py:519). Uncentered Δ=UΣVᵀ via the FP64 token Gram matrix gives checked orthonormal leading right vectors. Keep adds ΔVᵣVᵣᵀ to x, drop subtracts it from y. Fitting on all rows includes the scored endpoints. This is an in-sample intervention on a fixed subspace.
- Within each model, average-rank Spearman over all calls uses 500 seeded label permutations with p=(1+# absolute null correlations at least observed)/501 (probe_w3b_causal_cathedral_surgery.py:182). The tests share permutations within model. Depth dependence and Hone weight reuse weaken exchangeability. At 0.05/48 even the minimum p cannot clear the familywise threshold. Treat these as exploratory associations.

## Law 4 · Recursive why-peeling and false-bedrock sieve

### Wall 1 · What does “radial” remove?

**T1 · Tooling artifact.** Qwen L0 R costs 0.000640 with zero flips, S costs 2.325846 with 11 flips. Smol L0 gives 0.003814 versus 3.790059 with 1 versus 14 flips. Both edits use the same captured states. The discrepancy survives replay.

**T2 · Metric swap.** Minimal axiom lemma from orthogonality gives ‖y‖²=(r+c)²+‖t‖². R leaves radius √(r²+‖t‖²). Even c=0 permits large growth. S preserves the output direction while R generally changes it. Angular deletion can reverse direction when r+c<0. The energy decomposition alone cannot predict the normalized readout.

**T3 · Quotient inversion.** Scale lemma for RMSNorm gives N(ay)=γy/√(mean(y²)+ε/a²) for a>0. At zero ε final S cancels exactly. Qwen and Smol final S give 6.43e−13 and 6.26e−13, while R peaks at 0.147647 and 0.032414. Their exit-zone S means come from earlier calls. Hone final S gives 0.000108 with intervening memory. Hone’s S peak is L5 (0.014538), before loop reuse.

**T4 · Bedrock certificate.** Only the geometric identities and the conditional normalization cancellation are exact. Entry R/T exceeds one in all three zone means, yet Qwen L0 is 0.49. Exit R/T is below one everywhere at the zone level. There is no uniform privileged exit axis. Repeat over directions and independent prompts before treating any ratio as stable.

### Wall 2 · Can individually quiet layers be removed together?

**T1 · Prototype check.** The largest middle R costs are 0.021784, 0.012411 and 0.003952. The corresponding sums are 0.070536, 0.074339 and 0.007980. Joint costs exceed those sums by factors of 2.18, 12.10 and 2.60. KL has no additive composition guarantee. The different middle lengths (18, 26, 6) complicate cross-family comparisons.

**T2 · Gauge swap.** Middle R/T is below one in Qwen and Smol but about 3.86 in Hone. Every Hone middle call exceeds its matched control. A low absolute KL can coexist with high relative radial sensitivity. Hone alone passes the joint KL budget, while three argmax flips rule out intact predictions.

**T3 · Dual test.** Constraint-drop inversion replaces one intervention with repeated deletion in moving coordinates. For small logit changes the quadratic term is half the token-probability-weighted variance of the change. A sum of changes introduces covariance terms even under linear propagation. Higher-order terms, moving directions and feedback also remain. The observed excess cannot distinguish these mechanisms. A pre-normalized branch can see a similar direction while its residual skip changes scale relative to the next update.

**T4 · False-bedrock suspect.** Direct RMSNorm temperature control is unproven. Test paired deletions, cumulative matched tangent edits, and radius restoration at intermediate checkpoints. A failure of restoration to rescue KL weakens a pure scale account. Cumulative R does not measure cumulative S.

### Wall 3 · Does spectral energy buy behavioral fidelity?

**T1 · Tooling check.** L0 needs rank 64 on the tested grid for Qwen and Smol. L1 needs 4 and 1. Their central calls need 16 and 1. Final keep-64 costs 0.1504 and 0.0985 even though about 97.8% and 99.9% of update energy survives. Hone passes at 16 on both entry calls and the final call, and 1 centrally. Rank 1 may simply reflect a weak block. No rank-zero baseline establishes necessity.

**T2 · Basis swap.** Spectral lemma gives the top-r projection minimum Frobenius reconstruction error among rank-r matrices. The downstream Jacobian and output probabilities weight errors differently. This experiment uses a shared batch basis. A freely chosen endpoint-specific axis could encode its own update trivially. W2-C’s prompt-disjoint muat margin regression and these in-sample full-distribution edits answer different questions.

**T3 · Inverse and cancellation.** Keep and drop displacements from x sum to Δ, but their KLs need not sum. Qwen L1 keep-4 passes yet drop-64 costs 1.248. Smol L0 keep-4 costs 3.132 versus 2.663 for keep-1. A stronger subspace can remove compensation. Neither monotonicity nor a particular cancelling pair follows.

**T4 · Bedrock limit.** The first grid pass is a sufficient observed choice. Search above 64 at the two missed exits and fit bases on disjoint prompts. Reject any universal 16–32 bottleneck claim on the current L0 and exit failures.

### Wall 4 · Can geometry select interventions?

**T1 · Instrument check.** κ peaks at L2, L3 and L1 (about 100, 269 and 2.57). Extreme pair ratios depend on near coincidences, sampling and boundary conventions. These magnitudes do not replicate W2-C’s exact ranges.

**T2 · Metric swap.** Radial share tracks R in Qwen and Smol, but also tracks T, particularly in Smol (ρ=0.788). Both edits inject the same energy. κ versus R is nominally strongest in Smol. H versus S changes from weak positive in both HF models to −0.73 in Hone.

**T3 · Dual prediction.** Relative step size tracks A positively in all three, most strongly in Hone (ρ≈0.81). This screens potentially expensive interventions. Predicting direction-specific privilege would require predicting R/T after conditioning on displacement and depth.

**T4 · False-bedrock suspect.** Hold out an entire lineage, trim extreme distance ratios and use depth-block nulls. Failure to beat relative depth alone kills a transferable predictor. No observational ranking here identifies an optimizer mechanism.

## Law 5 · Puzzle-artwork synthesis and architecture tests

**Q1 · Universal attractor.** The common feature is costly loss of direction at entry relative to R. Local update geometry, downstream sensitivity and joint propagation are separate pieces. No fixed two-gate schedule fits all three.

**Q2 · Erasure boundary.** Final normalization nearly erases a positive scale edit when no other computation intervenes. Interior skip additions can turn the same scale change into a direction change. A scalar restored only after that rotation cannot generally invert it.

**Q3 · Dual collision.** High retained energy collides with exit KL failures, while small local KL collides with large joint damage. The inverse check is to restore both spectral pieces before propagation, which algebraically recovers y. Restoring a scalar alone recovers S only at the edited site. These identities supply controls for future rescue experiments.

**Cathedral Transformer design laws to test**

1. **Carry radius alongside direction.** Conjecture A uses a unit-vector stream and a log-radius scalar per token. Reconstruct x=e^s u before residual addition and update both coordinates from y. With exact arithmetic and nonzero states this is an invertible reparameterization. It offers no automatic compute savings. Stage-1 kill gate for a learned sparse scalar bypass is held-out joint KL ≥0.05 or flip rate >5% relative to the dense reference.
2. **Place metric gates by rescue.** Conjecture B protects the first block’s radius in Qwen and Smol, permits adaptive interior refresh and tests separate gates before each Hone loop and memory. Compare against a fixed first/last schedule at equal scalar-update count. Kill the adaptive design if it fails to reduce held-out KL and flips. This directly tests cross-domain transfer to recurrent blocks.
3. **Budget rank by downstream error.** Conjecture C preserves dense exits until a held-out basis clears both thresholds. Test a larger entry budget, narrower interior and a tail bypass weighted by logit sensitivity. Kill the compression proposal if it misses either threshold or yields no measured resource saving against dense execution. A frozen-model edit cannot establish retrained architecture quality.

## R4 and reproduction

Guarded base / optimized / warnings-as-errors elapsed probe times were 29.201 / 35.577 / 32.220 seconds. All model fields matched exactly after dropping only seconds and __debug__. AST inspection found zero bare asserts. The guard lives in the published research plugin in this checkout. From the workspace root run the following once per mode, adding -O or -W error after the inner -B. Save the JSON between runs because the probe overwrites it.

```sh
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python3 -I -B publish/aletheia-corpus/expedition/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B scratch/lpi206_ml_campaign/probe_w3b_causal_cathedral_surgery.py
```

## Numeric appendix

Each first table gives KL (flip count out of 16), then geometry. R, S, A and T denote radial zero, sphere lock, angular zero and matched tangent. Each rank table gives keep / drop KL. Each predictor table gives ρ (two-sided permutation p). The JSON also records spectral flip rates and energy fractions.

### qwen

L | R | S | A | T | R/T | κ | radial share | H | relative
---|---:|---:|---:|---:|---:|---:|---:|---:|---:
0 | 0.00064001 (0) | 2.3258 (11) | 3.3913 (12) | 0.0012991 (0) | 0.49265 | 2.8968 | 0.0049973 | 1.4694 | 13.696
1 | 0.056001 (2) | 0.33072 (3) | 0.80171 (7) | 0.014036 (1) | 3.9899 | 9.7929 | 0.059306 | 1.3636 | 0.83671
2 | 0.0017697 (0) | 0.0043037 (0) | 0.02267 (3) | 0.00057127 (0) | 3.0978 | 99.983 | 0.063822 | 0.008697 | 6.4327
3 | 0.0027084 (1) | 0.010863 (1) | 0.049842 (3) | 0.00093348 (0) | 2.9015 | 2.6132 | 0.97427 | 0.0057313 | 1.1002
4 | 0.0035237 (1) | 0.015152 (1) | 0.066624 (4) | 0.00097433 (0) | 3.6166 | 2.5152 | 0.01753 | 1.1697 | 0.052135
5 | 0.0027635 (0) | 0.0069471 (0) | 0.13989 (4) | 0.00049924 (0) | 5.5354 | 1.9415 | 0.53084 | 1.2191 | 0.066118
6 | 0.0016516 (1) | 0.0065398 (1) | 0.21948 (4) | 0.00039787 (0) | 4.151 | 1.4799 | 0.029461 | 1.2139 | 0.053961
7 | 0.0016755 (1) | 0.0080648 (1) | 0.10363 (3) | 0.0010928 (0) | 1.5333 | 1.4497 | 0.039606 | 1.1053 | 0.052466
8 | 0.0070158 (0) | 0.00047766 (0) | 0.07028 (3) | 0.0023809 (0) | 2.9467 | 1.3669 | 0.030318 | 1.2219 | 0.05092
9 | 0.0019662 (0) | 0.0021143 (1) | 0.060054 (0) | 0.00066358 (0) | 2.963 | 1.2987 | 0.018795 | 1.2919 | 0.043978
10 | 0.001504 (1) | 0.0019004 (1) | 0.089898 (3) | 0.00081858 (1) | 1.8373 | 1.3197 | 0.030853 | 1.3748 | 0.041904
11 | 0.0053324 (0) | 0.001029 (0) | 0.090274 (5) | 0.0040625 (0) | 1.3126 | 1.2768 | 0.055367 | 1.3317 | 0.041625
12 | 0.0010765 (0) | 0.0079671 (0) | 0.092487 (2) | 0.00092074 (0) | 1.1692 | 1.208 | 0.011914 | 1.4561 | 0.042232
13 | 0.00060814 (0) | 0.0011009 (0) | 0.10638 (4) | 0.0008856 (0) | 0.6867 | 1.2071 | 0.01204 | 1.4032 | 0.043314
14 | 0.0013222 (0) | 0.0043247 (0) | 0.21888 (5) | 0.0013303 (0) | 0.99395 | 1.5794 | 0.011445 | 1.2554 | 0.053709
15 | 0.00089812 (0) | 0.0056628 (1) | 0.2361 (5) | 0.0013858 (0) | 0.64811 | 1.3733 | 0.018662 | 1.4511 | 0.0638
16 | 0.0017937 (1) | 0.0077226 (3) | 0.21098 (4) | 0.0052 (1) | 0.34494 | 1.5954 | 0.06935 | 1.3731 | 0.076941
17 | 0.0069747 (3) | 0.017773 (2) | 0.27758 (1) | 0.011735 (0) | 0.59434 | 1.4204 | 0.087989 | 1.3726 | 0.080472
18 | 0.00507 (2) | 0.0087385 (2) | 0.094232 (3) | 0.0072372 (1) | 0.70055 | 1.3725 | 0.069173 | 1.3258 | 0.075494
19 | 0.0028679 (1) | 0.0061982 (1) | 0.22157 (7) | 0.0056501 (2) | 0.50758 | 1.4095 | 0.077376 | 1.4744 | 0.10337
20 | 0.021784 (3) | 0.042135 (3) | 0.33429 (7) | 0.032641 (3) | 0.66738 | 1.5875 | 0.14419 | 1.584 | 0.13884
21 | 0.057134 (3) | 0.13508 (3) | 0.19979 (2) | 0.051466 (1) | 1.1101 | 37.421 | 0.99632 | 0.030728 | 0.82041
22 | 0.0048234 (1) | 0.0094464 (2) | 0.18342 (1) | 0.0031958 (0) | 1.5093 | 3.6015 | 0.045716 | 1.4987 | 0.37336
23 | 0.14765 (2) | 6.4278e-13 (0) | 1.0694 (4) | 0.93945 (10) | 0.15716 | 4.379 | 0.19658 | 1.115 | 0.89757

L | 1 | 4 | 8 | 16 | 32 | 64
---|---:|---:|---:|---:|---:|---:
0 | 3.729 / 0.010838 | 2.8205 / 0.031132 | 2.4302 / 0.06399 | 0.63187 / 0.17609 | 0.1489 / 0.46033 | 0.036303 / 2.1147
1 | 0.089113 / 0.53947 | 0.038409 / 0.42585 | 0.03491 / 0.55403 | 0.022987 / 0.45326 | 0.013042 / 0.43772 | 0.009208 / 1.2478
6 | 0.19685 / 0.012443 | 0.18049 / 0.017707 | 0.18419 / 0.024266 | 0.13826 / 0.047469 | 0.10414 / 0.065972 | 0.037326 / 0.083477
12 | 0.074631 / 0.010333 | 0.06762 / 0.012598 | 0.058597 / 0.023457 | 0.041898 / 0.043673 | 0.034716 / 0.067971 | 0.021525 / 0.099935
18 | 0.089187 / 0.012731 | 0.088565 / 0.015475 | 0.092136 / 0.018637 | 0.082138 / 0.024917 | 0.067957 / 0.035743 | 0.044009 / 0.049986
23 | 0.70687 / 1.6147 | 0.72521 / 1.4865 | 0.61214 / 1.3963 | 0.43059 / 1.2725 | 0.28644 / 1.0709 | 0.15043 / 0.98778

Predictor | R | S | A | T
---|---:|---:|---:|---:
kappa | 0.3626 (0.07186) | 0.4800 (0.02196) | 0.2722 (0.17764) | 0.2504 (0.24551)
radial | 0.6904 (0.00200) | 0.1861 (0.37525) | 0.0887 (0.69062) | 0.4548 (0.02994)
H | -0.2043 (0.29940) | 0.1322 (0.52695) | 0.4339 (0.03194) | 0.2104 (0.29541)
relative | 0.3122 (0.12974) | 0.5096 (0.01796) | 0.4304 (0.03792) | 0.3826 (0.08583)

### smol

L | R | S | A | T | R/T | κ | radial share | H | relative
---|---:|---:|---:|---:|---:|---:|---:|---:|---:
0 | 0.0038143 (1) | 3.7901 (14) | 3.9097 (14) | 0.0023409 (0) | 1.6294 | 3.7265 | 0.031924 | 1.1973 | 20.553
1 | 0.0083681 (1) | 0.015629 (1) | 0.019697 (1) | 0.0040749 (0) | 2.0536 | 30.156 | 0.36334 | 1.1634 | 0.57055
2 | 0.0018807 (0) | 0.0024954 (0) | 0.01016 (0) | 0.00087203 (0) | 2.1567 | 3.8508 | 0.17765 | 1.5374 | 0.30655
3 | 0.0015391 (0) | 0.0033754 (0) | 0.018414 (2) | 0.0016035 (0) | 0.9598 | 269.19 | 0.4384 | 0.00066138 | 13.335
4 | 0.0011962 (0) | 0.0018384 (0) | 0.008752 (1) | 0.00057319 (0) | 2.0869 | 2.2848 | 0.081386 | 1.2928 | 0.021917
5 | 0.0033758 (0) | 0.0033387 (0) | 0.0094488 (1) | 0.0017406 (0) | 1.9394 | 2.2482 | 0.068738 | 1.3251 | 0.022885
6 | 0.0010488 (0) | 0.0024417 (0) | 0.009929 (1) | 0.00078927 (0) | 1.3288 | 1.5248 | 0.062836 | 1.2844 | 0.024409
7 | 0.001089 (0) | 0.0025592 (0) | 0.020149 (0) | 0.0010918 (0) | 0.9975 | 1.8301 | 0.052718 | 1.2544 | 0.029105
8 | 0.00033596 (0) | 0.0020764 (0) | 0.022898 (2) | 0.0002641 (0) | 1.2721 | 1.603 | 0.023952 | 1.3493 | 0.029266
9 | 0.00031586 (0) | 0.0012882 (0) | 0.031536 (2) | 0.00012176 (0) | 2.594 | 1.3028 | 0.025992 | 1.3257 | 0.027359
10 | 0.0001807 (0) | 0.0003077 (0) | 0.011456 (1) | 0.00017198 (0) | 1.0507 | 1.3261 | 0.022508 | 1.3091 | 0.027314
11 | 0.00066654 (0) | 0.0015063 (0) | 0.027933 (0) | 0.00048618 (0) | 1.371 | 1.2878 | 0.064618 | 1.3795 | 0.031691
12 | 0.00018806 (0) | 0.0017999 (0) | 0.059727 (1) | 0.00050102 (0) | 0.37536 | 1.4881 | 0.062642 | 1.4032 | 0.034592
13 | 0.00042154 (0) | 0.00092552 (0) | 0.030112 (1) | 0.00045742 (0) | 0.92156 | 1.2866 | 0.93345 | 0.26925 | 0.069149
14 | 0.00018485 (0) | 0.00064001 (0) | 0.023363 (1) | 0.00017223 (0) | 1.0733 | 1.3216 | 0.031702 | 1.4036 | 0.03181
15 | 0.00094073 (0) | 0.0014957 (0) | 0.024224 (0) | 0.00068218 (0) | 1.379 | 1.5137 | 0.030565 | 1.27 | 0.030649
16 | 0.0012715 (0) | 0.0019532 (0) | 0.016911 (1) | 0.0015504 (0) | 0.82011 | 1.254 | 0.05233 | 1.4407 | 0.031457
17 | 0.00028627 (0) | 0.00054502 (0) | 0.011011 (0) | 0.00032931 (0) | 0.86929 | 1.2036 | 0.017982 | 1.3261 | 0.028188
18 | 7.3467e-05 (0) | 0.00014113 (0) | 0.022626 (0) | 6.321e-05 (0) | 1.1623 | 1.1939 | 0.018994 | 1.4092 | 0.030082
19 | 0.0027117 (0) | 0.0036486 (0) | 0.02535 (1) | 0.0028722 (0) | 0.94414 | 1.2003 | 0.15252 | 1.4815 | 0.035567
20 | 0.00026851 (0) | 0.00038634 (0) | 0.021218 (1) | 0.00035002 (0) | 0.76713 | 1.1797 | 0.027668 | 1.2742 | 0.030396
21 | 0.008777 (0) | 0.0092902 (0) | 0.035505 (5) | 0.0092349 (1) | 0.95042 | 1.2573 | 0.18563 | 1.4098 | 0.044845
22 | 0.0030634 (0) | 0.0047258 (0) | 0.058941 (3) | 0.0027602 (0) | 1.1099 | 1.4122 | 0.14235 | 1.4738 | 0.059085
23 | 0.0040553 (0) | 0.0049988 (0) | 0.11964 (3) | 0.0060681 (0) | 0.6683 | 1.6852 | 0.11927 | 1.4856 | 0.071574
24 | 0.012411 (1) | 0.017748 (1) | 0.073535 (2) | 0.018468 (1) | 0.67206 | 1.3381 | 0.24821 | 1.3797 | 0.078269
25 | 0.0045414 (0) | 0.006555 (0) | 0.10967 (1) | 0.0075229 (2) | 0.60368 | 1.484 | 0.13584 | 1.5756 | 0.077807
26 | 0.0082157 (0) | 0.0099897 (0) | 0.092629 (4) | 0.012899 (0) | 0.63691 | 1.5724 | 0.21159 | 1.4703 | 0.093089
27 | 0.0068322 (0) | 0.0093161 (3) | 0.075754 (2) | 0.0099152 (1) | 0.68906 | 1.6342 | 0.32458 | 1.4742 | 0.10339
28 | 0.010348 (2) | 0.014518 (2) | 0.062985 (2) | 0.012509 (1) | 0.8272 | 1.3586 | 0.27229 | 1.4772 | 0.11232
29 | 0.020197 (1) | 0.026124 (2) | 0.048685 (2) | 0.022859 (1) | 0.88355 | 1.4835 | 0.57255 | 0.70988 | 0.17261
30 | 0.026372 (2) | 0.029054 (1) | 0.24205 (1) | 0.035644 (1) | 0.73988 | 3.9721 | 0.57891 | 0.60154 | 0.23984
31 | 0.032414 (1) | 6.2613e-13 (0) | 0.47437 (4) | 0.53395 (6) | 0.060707 | 80.774 | 0.94105 | 0.27527 | 0.9067

L | 1 | 4 | 8 | 16 | 32 | 64
---|---:|---:|---:|---:|---:|---:
0 | 2.6628 / 0.83386 | 3.1325 / 1.3475 | 2.9809 / 2.0162 | 2.5274 / 1.6496 | 0.21454 / 2.3893 | 0.044265 / 3.195
1 | 0.0069882 / 0.034462 | 0.0068195 / 0.033683 | 0.0059053 / 0.033334 | 0.0058048 / 0.03064 | 0.0042846 / 0.034734 | 0.0022871 / 0.039835
8 | 0.018648 / 0.0087172 | 0.019459 / 0.0093546 | 0.018123 / 0.0099697 | 0.018962 / 0.011992 | 0.01118 / 0.015054 | 0.0042022 / 0.018949
16 | 0.016703 / 0.0021988 | 0.014346 / 0.0024878 | 0.015826 / 0.0041984 | 0.013593 / 0.0057063 | 0.011551 / 0.0071895 | 0.0057226 / 0.0093167
24 | 0.076879 / 0.048701 | 0.071535 / 0.047 | 0.046354 / 0.054199 | 0.036576 / 0.062837 | 0.022665 / 0.071155 | 0.012653 / 0.086165
31 | 0.624 / 0.029705 | 0.48356 / 0.27695 | 0.34188 / 0.27637 | 0.23746 / 0.37541 | 0.19341 / 0.3974 | 0.0985 / 0.39211

Predictor | R | S | A | T
---|---:|---:|---:|---:
kappa | 0.4626 (0.00399) | 0.3864 (0.02994) | 0.1052 (0.54890) | 0.4183 (0.02196)
radial | 0.7911 (0.00200) | 0.5418 (0.00200) | 0.4084 (0.01796) | 0.7881 (0.00200)
H | 0.0235 (0.89222) | 0.1353 (0.45709) | 0.1437 (0.44311) | 0.0689 (0.68463)
relative | 0.6785 (0.00200) | 0.5788 (0.00399) | 0.6166 (0.00200) | 0.6829 (0.00200)

### hone

L | R | S | A | T | R/T | κ | radial share | H | relative
---|---:|---:|---:|---:|---:|---:|---:|---:|---:
0 | 0.021022 (0) | 0.0030693 (0) | 0.18073 (5) | 0.0092892 (3) | 2.263 | 1.6248 | 0.117 | 1.6876 | 0.52855
1 | 0.00046674 (1) | 0.006122 (2) | 0.065926 (4) | 0.00010078 (0) | 4.6314 | 2.5663 | 0.0099268 | 1.2769 | 0.42561
2 | 0.00054391 (0) | 0.0072138 (2) | 0.067902 (7) | 0.00015551 (0) | 3.4975 | 1.5652 | 0.0069647 | 1.2615 | 0.37077
3 | 0.00076083 (1) | 0.0053399 (2) | 0.074859 (3) | 0.00014628 (0) | 5.201 | 1.6393 | 0.0043752 | 1.4081 | 0.38499
4 | 0.0019135 (1) | 0.009835 (3) | 0.084202 (4) | 0.00036198 (0) | 5.2864 | 1.3505 | 0.01174 | 1.3787 | 0.39021
5 | 0.0039523 (2) | 0.014538 (2) | 0.16377 (3) | 0.00083621 (0) | 4.7264 | 1.366 | 0.019694 | 1.4098 | 0.45402
6 | 0.00058164 (0) | 0.00020752 (0) | 0.031105 (2) | 0.00034392 (0) | 1.6912 | 1.2076 | 0.022312 | 1.6346 | 0.19909
7 | 0.00016112 (0) | 0.00066922 (0) | 0.035434 (4) | 7.2999e-05 (0) | 2.2072 | 1.2346 | 0.015555 | 1.5747 | 0.21973
8 | 0.00061082 (0) | 0.001323 (1) | 0.034527 (5) | 0.0003044 (0) | 2.0066 | 1.1584 | 0.031761 | 1.494 | 0.22166
9 | 0.00060427 (2) | 0.0011894 (2) | 0.04444 (6) | 0.00047542 (0) | 1.271 | 1.1332 | 0.043985 | 1.4825 | 0.23659
10 | 0.0014015 (2) | 0.0012217 (2) | 0.080503 (2) | 0.0018625 (0) | 0.75244 | 1.1534 | 0.093656 | 1.4384 | 0.25589
11 | 0.0022685 (2) | 0.00010766 (0) | 0.13005 (7) | 0.0051582 (0) | 0.43978 | 1.2376 | 0.13791 | 1.6267 | 0.29956

L | 1 | 4 | 8 | 16 | 32 | 64
---|---:|---:|---:|---:|---:|---:
0 | 0.13624 / 0.041936 | 0.082978 / 0.14144 | 0.059893 / 0.12823 | 0.0368 / 0.14213 | 0.029637 / 0.14943 | 0.014432 / 0.15488
1 | 0.062058 / 0.0014344 | 0.055789 / 0.011904 | 0.054215 / 0.020569 | 0.045352 / 0.023377 | 0.036144 / 0.029585 | 0.01962 / 0.045148
3 | 0.059215 / 0.0065637 | 0.053801 / 0.020572 | 0.054869 / 0.026424 | 0.04743 / 0.03437 | 0.032108 / 0.045647 | 0.016848 / 0.049577
6 | 0.027315 / 0.0032648 | 0.023575 / 0.0083397 | 0.022366 / 0.011254 | 0.014241 / 0.016522 | 0.0070528 / 0.022874 | 0.0030503 / 0.029377
9 | 0.032235 / 0.0065209 | 0.024563 / 0.011792 | 0.023227 / 0.016565 | 0.019722 / 0.025254 | 0.014088 / 0.033792 | 0.0072541 / 0.035887
11 | 0.1243 / 0.047059 | 0.069853 / 0.06537 | 0.05443 / 0.076058 | 0.03919 / 0.089268 | 0.022524 / 0.10567 | 0.012074 / 0.11325

Predictor | R | S | A | T
---|---:|---:|---:|---:
kappa | 0.0839 (0.78842) | 0.5804 (0.05389) | 0.4196 (0.19162) | -0.2448 (0.41517)
radial | 0.5035 (0.11776) | -0.5874 (0.05988) | 0.2448 (0.45110) | 0.8042 (0.00599)
H | 0.2657 (0.44910) | -0.7343 (0.00599) | -0.0490 (0.89421) | 0.4476 (0.18164)
relative | 0.5594 (0.05988) | 0.7343 (0.01198) | 0.8112 (0.00200) | 0.2937 (0.33533)
