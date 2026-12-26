# LPI-327 · Which Dec 24 operators survive in diffusion?

24 December 2026 · N0 replication and counterexamples · CPU only · Read-only [repository snapshot](https://github.com/Moissanite-Labs/diffusion/tree/b202a267630ca8254da2bd1aed0e3f821b26ff2a)

**Decision. Keep the Gaussian Schur certificate. Reject automatic shared routing, exact layerwise cache reuse and a universal late-budget rule.** On the repository's correlated D4 fixture, sequential sensor updates, a direct target precision calculation and a batch determinant all give **32761/20736**. Exchanging the order changes the first measurement's value but leaves the final gain unchanged. A stale calculation misses by **25/20736**. On a real two-scan open-dcoder trajectory, changing two tokens changed every unchanged site's layer-12 key. Replacing 35 of those rows changed one of 63 top predictions under both selections.

The second useful result is an exact **1/2** lower and upper bound on a diagonal PSD repair in the repository. The schedule code contains a Schur posterior. I found no quotient LP for allocating steps. **The sparse versus cuBLAS crossover is empirically unidentified.** The shape-specific numbers below solve an explicit model and show why a threshold imported from another kernel would be misleading.

## 1 · What was inspected

The [preregistration](../PREREG_LPI327_DIFFUSION_CONVERGENCE.md) was read first, SHA-256 `c86be67d7fd73b79eca74e8230633172cb78a126ae9721af8e03ae922c32f535`. The local clone is [repo_diffusion](repo_diffusion). All tests that build or write files ran in temporary exports of HEAD. No source edits, remote writes or publishing. Paths below start at the clone unless marked as sprint or local. Numbered lines refer to the pinned versions.

### Git and GitHub

Paginated branches, open pulls, all-state issues and all three issue comments were collected via authenticated GitHub API. A second `ls-remote --heads` matched every SHA. Counts are commits unique to main / unique to branch. [Branch evidence](evidence/branches.tsv) also gives each merge base. [All 24 reachable commits and parents](evidence/commits.txt), [all 51 files with line counts, bytes and last commit](evidence/files.tsv) and [blob IDs](evidence/tree.txt) preserve the full census. No tags, GitHub releases or listed Actions artifacts.

| Branch | Tip | Behind / ahead | Disposition |
|---|---|---:|---|
| main | b202a267630ca8254da2bd1aed0e3f821b26ff2a | 0 / 0 | Checkout |
| ci/pages-deploy | 5bb5fccd0d062dfb370240a5d3ccc4557fe2e045 | 1 / 0 | #8 merged |
| claude/keen-pasteur-ayt7fr | f3a52410510a3b9a0030e4370996381eb691b09f | 5 / 0 | #6 site merged |
| docs/paper-v1-dssc-diffusion | 3b6086b3dfe29c2a64e813e7b52dbafb6b9320e3 | 21 / 0 | #4 merged |
| feat/dllm-pcwsc-pact-avx512-and-h128-reversal | 90eb77a25e40d471d8f462460d8ad880b4cf5e88 | 21 / 0 | #7 merged |
| feat/dssc-relaminarization-cpp20-foundation | eb00706e3e6ee6adf651777a80c66a25f2715794 | 21 / 0 | #2 merged |
| feat/stage2-neural-cpp20-and-surprise-peel | 2778646058ecc1198841a5ec0147815a5529f7f1 | 15 / 0 | #3 merged |
| fix/pages-social-card | 0cbb56da880463d986cfcee438cfe15c261cd5b2 | 0 / 1 | #9 open |

- [PR #9](https://github.com/Moissanite-Labs/diffusion/pull/9) is the only open pull. [Full main...head diff](evidence/pr9.diff) has +5/−3. Head `site/README.md:19` documents the new origin. `site/index.html:11-27` adds canonical and Open Graph URLs and changes two image URLs. No scientific delta. All six older heads have empty three-dot diffs.
- [Issue #1](https://github.com/Moissanite-Labs/diffusion/issues/1) Breakthrough Tracker, open, updated Dec 21. [Body and comments](evidence/discussion.md#L58) lines 58–81 record the six suites, lines 82–92 the N1 failure and N2 results, 93–95 the v1 paper, 96 onward the runtime release and negative controls. The unchecked integration box predates merged code.
- [Issue #5](https://github.com/Moissanite-Labs/diffusion/issues/5) Apple Silicon handoff, open, updated Dec 21, zero comments. [Lines 1–56](evidence/discussion.md) pin sumi-7b, DiffusionVL-3B, iLLaDA-8B, Stable-DiffCoder-8B and open-dcoder, plus the Qwen3 pilot. The first four are targets. The BD3LM hook, uniform-state revision, chain CRF, and proposed residual experiments carry no local performance evidence here. The issue requires matched bytes, fidelity, task/diversity and device measurements.
- [All-state feed](evidence/issues.json) has nine records, seven of them PRs. There are no other open or closed issues. [Open pull metadata](evidence/pulls.json) and [branches](evidence/branches.json) are retained.

### Code, tests and theorem inventory

| Paths and lines | Operators and replay |
|---|---|
| `tests/run_all.sh:17-34`, `verifiers/verify_diffusion_operators.py:181-411` (D) | D1 Gaussian posterior, D2 RMS Jacobian, D3 spectral cutoff, D4 Markov elimination, D5 marginal flow, D6 readout curvature, D7 dependent sites, D8 negative derivative. 159 checks. |
| `verifiers/verify_flow_plc_diffusion_operators.py:41-469` (F), `verify_flow_plc_livelock_peel.py:75-615` (L) | Relay, simultaneous barriers, conflicting constraints, cyclic resets, normalized evidence, independent checks. 31 and 32. |
| `verifiers/verify_hone_verge_diffusion_loops.py:3-44,312-378,687-785` (H), `verify_relaminarization_diffusion_operators.py:1-40,392-477`, `verify_silicon_mirror_diffusion.py:1-49,366-385,451-511` | Contraction, mixers, Rayleigh separation, polar iteration, feedback, damping, projection, spectra, constrained energy and traffic. 76, 73 and 49. [Run log](evidence/run_all.log) lines 1–21 show 420/420 in each of three modes. |
| `cpp20/stage1_dssc/{dssc_stage1.cpp:1-644,dssc_stage1_pyref.py:1-516,run_dssc_stage1.py:1-154,verify_dssc_stage1.py:1-483}` | Frozen discrete state and continuous-field fixtures. Run log lines 425–426 give 100/100 gates, 66/66 mutant detections across both engines, 89.58% fixture proposal skip. |
| `tests/run_stage2.sh:6-31`, `tests/test_stage2_audit.py:1-109`, `cpp20/stage2_neural/{dssc_stage2_neural.cpp:136-320,350-465,verify_stage2_neural.py:144-232}` (N denotes the C++ file) | [Fresh CPU replay](evidence/run_stage2.log) lines 1–26. Four audit tests, six of seven scientific gates passed, N1-2 failed. No scan differences, reset mismatches or split overlap. |
| `verifiers/verify_stage2_surprise_peel.py:310-466,524-594,730-765` | Rebuilds instrumented experiments. Log lines 27–44 show 537,983 checks per mode, identical output. The ablations distinguish row satisfaction from correct labels. |
| `dllm/run_open_dcoder.py:21-225` (R), `kernel.cpp:1-154`, `kernel_test.py:59-165`, `BENCHMARK_RECEIPT.json:1-19` | CPU W4/W8 with FP32 activations, expanded fallback, PACT/DSSC/stock. [Native](evidence/kernel.log) and [portable](evidence/portable.log) each passed 104 comparisons, FWHT and nonfinite propagation. |
| `dllm/docs/BEDROCK_IDENTITIES.md:5-81`, `NEGATIVE_RESULTS.md:5-40` | RMS split, chord shrinkage, inverse-cost allocation, suffix bound, ridge shift, orthogonal invariance, homogeneous gauge, absorbing support, entropy gap. Rotation and high-mask fidelity failures constrain interpretation. |
| `paper/v1/paper.md:39,47,59,111,177,197` | All six numbered theorems cover local deadband, cyclic latches, sequential failure, projector duality, fixed-divergence action and conditional codec crossover. [All nine paper checksums](evidence/paper.log) passed. `docs/OPERATORS_AND_OBSTRUCTIONS.md:99-205` records 210 counterexamples and 225 finite agreements among 435 pairs. Finite agreement proves no universal commutation. |

The other files are the build, license, documentation, paper assets, site and Pages workflow, indexed individually in the file census. The repository's timings remain platform-specific.

### Local and sibling evidence

- [Organization census](evidence/org.tsv) found the flagship and two archived schedule repos. Both archives and the aska-physical heat remote have only main and zero open pulls. Their heads match the local commits below. At `Moissanite-Labs/silistack@40eb9ef1a1b227d52cf408700904a47f4a16bc72`, both [certs/diffusion trees](evidence/silistack.objects) match their entire original Git roots, including data. The 10 branches and three open PR titles yielded no other diffusion-specific track.
- `~/Projects/diffusion-ddpm-ddim-noise-schedule-certs@fdacb47dc29240705a4d7e42d862f637154b05ad` (S), `verify.py:61-135`, `PROOFS.md:9-75,147-158`. The [local replays](evidence/schedule-replays.log) passed 136 steps, 816 DDIM rows, Bayes and mixture checks. `~/Projects/diffusion-ddim-noise-schedule-certs@d3e11e31bc509fec6930dcaad38ec2e9c3066128` (T), `scripts/verify.py:97-129,228-232`, explicitly checks the Schur equality, SNR decay and terminal cases. Replay counted 94 DDPM steps, 107 DDIM records, 2,234 pairs and 3,080 rejected mutations.
- `~/Projects/diffusion-paper-v1@3b6086b3dfe29c2a64e813e7b52dbafb6b9320e3` has the same paper tree as main, `6ee61e5a804faccf3b066b8468915a1c9c1981c4`. `~/Projects/astra-w7s-heat-diffusion-cranknicolson-certs@7dec77496c34c9d78191786e0905faceff467373`, `src/heat.py:70-100`, gives a tridiagonal elimination control.
- Issue #5 references `quant@63488efb35bb7ce019c8f8ba43d570e123267950`. H:5–7 references `hone@33048ee0166341e3f8a39d70113ed7f98fd3aed3` and `Foundation-0/verge@4d22f22`. Sibling head and open pull lists are in `evidence/*.refs` and `*.prs` (quant 166/16, hone 23/9, verge 30/21). Name and tree screening found no additional Moissanite diffusion runtime. This is a reference check, with full code excavation confined to diffusion and the named artifacts.
- Under `~/hf-releases/diffusion/`, `dssc-baremetal-diffusion-poc-mlabs/config.json:5-8` pins the two fixture networks. `open-dcoder-0.5b-exp/protocol.md:1-10` explains the 65 slots. `open-dcoder-0.5B-pact-q4-mlabs/config.json:10-28` supplies the shapes. Its runner and benchmark JSON match main byte for byte. Release `11b3a65870ef834c873fca06fa409ffe4d885215` is named in `dllm/README.md:5`. The actual packed weight digest matches the receipt.
- `mdlm-owt-dssc-exp/protocol.md:1-2`, `adapt.py:7-17` and `cpu_model/modeling_mdlm.py:225-243,337-378` show a **text DITBackbone**, length 64 in the experiment, noncausal SDPA and zeroed time input when disabled. `~/hf-releases/cache/mdlm-owt/config.json:10-19` specifies 768 width, 12 blocks, time conditioning off. No 2D patch grid. `qwen3-0.6b-{dssc,braid}-exp/protocol.md:1-5` and `qwen3-0.6b-braid-exp/runtime.py:25-54` distinguish site masks from static protected layers. Both point at `c8d24a3f4adaeef46881b450e1bf7d1005203bd7`. The 80% short-mask KL 0.034814 exceeds 0.030. These are separate local experiments.

### Retrieval and evidence discipline

Ran the requested `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Moissanite-Labs/diffusion Dec24 Convergence" --text "$(cat evidence/operators.txt)" --json` with default database. [Expression-first output](evidence/portal.json) returned eight RAG candidates and **0/7** lexical pillar hits. A second run used [standard mathematical names](evidence/named-operators.txt) for the same families. [Output](evidence/portal-named.json) gave architecture/silicon 6, optimization/quantization 5, pure math/formal 4, biology, history, physical engineering and verification/swarm 0 each. Named direct hits were cave-expedition, ramanujan, S84, silisense, S82, S187, hawking and S118. S204 appeared in the math archive. Search sensitivity is visible here. No retrieval score entered the proof or ranking.

## 2 · Surviving exact-operator bridges

Stage A names the proposed application. Stage B specifies the typed object and operation. Scores are ordinal research priorities, 5 for a direct theorem with independent target verification, 4 for a sharp bound or controlled falsification, 3 for a narrower equality, 2 for a baseline already present. Each gate applies only to the stated check. A surviving obstruction can kill an application.

**Sprint source key** (paths relative to `scratch/sprint_dec24`)

- A = `gpu_async_hardware_mcp/`. V3 = `GPU_ASYNC_HARDWARE_MCP_V3_REAL_LLM_REPORT.md`, V2 = `SOP27_WHY_PEEL_GPU_ASYNC_MCP_V2.md` there. Ank = `ankhdjet_mcp_prototype/ANKHDJET_PORTAL_AND_MCP_REPORT.md`, the actual location. Braid = `braid_schur_eig/verify_schur_eig_braid.py`.
- B = `weft_paired_rope_pr/memory/paired_rope_hermitian/verify_paired_rope_hermitian.py`, weft #529 `acc187ffc4b5663b4f399f67632f195e19878c4a`, per `SUMMARY_WEFT_PAIRED_ROPE_PR.md:2-10`.
- C = `wave2/exact/ExactObstructions/SchurEig/ChainRule.lean`. Exact-obstructions #1 `ca12e9708af590f9bee3cb88f80dfeed41bb9f16`, #2 `df1c3bc06897ac4211f8bc23669e5600da358047`. Q = `wave2/qlp/certificates/psd_corr_completion/PsdCorrCompletion/Holder.lean`, #29 `10b2d91855c6140c6dd3088e6482e50e4f6dbe81`. See `SUMMARY_MATH_PR_WAVE_2.md:3-18`. W = `whypeel_quotient_lp_recurrence/SOP27_WHY_PEEL_QUOTIENT_LP_RECURRENCE.md`.
- G = `cfh_pr1_fix/counterfactual_harness/gates.py`, harness #1 `6321bb55ff8f0697d9379fc396bc7fbc3f13da02`. The later `SUMMARY_CFH1_REVIEW_FIX.md:2-9` supersedes the original `SUMMARY_COUNTERFACTUAL_HARNESS_PR.md:3-11` for gate semantics. The caller constructs and scores interventions.

| Score · bridge (A) | Bare operator (B) | Source file:line | Diffusion file:line | Unchanged check and matched null | Kill-gate | Next concrete strike |
|---|---|---|---|---|---|---|
| 5 · target information | Two SPD covariance downdates per scalar observation, product of pivot ratios | C:334-378,411-428, Braid:266-299 | D:291-323 | Both coordinate orders and rotated basis give the same determinant. Stale second pivot fails. | KG-327-DET reject any prefix or endpoint mismatch | Compare all two-row subsets on D1's correlated 4D prior |
| 5 · schedule posterior | Scalar conditional variance equals covariance Schur complement | Braid:184-186, C:334-340 | D:194-205, S/verify.py:85-106, T/scripts/verify.py:106-119 | 136 rows, matching stored precision solution. Replace one posterior at fixed grid. | KG-327-VAR reject nonzero residual or a missed point mass | Add cross-time covariance to each DDIM coupling test |
| 4 · spectral eligibility | Positive-mode resolvent, scalar variance reduction and determinant factor | A/telemetry_v3.py:23-30,46-54, Braid:189-205 | D:207-221,267-287 | Half gain iff factor ≥2 for finite noise. Swapping interior indices breaks nesting. | KG-327-SNR reject any set difference, distinguish marginal from total gain | Measure error avoided per added strip before wiring actions |
| 4 · sharp PSD repair | Rank-one PSD separator and dual norm on two free diagonals | Q:38-53, W:35-43 | H:312-366 | Contrast gives 1/2, same count of coordinate cuts gives zero improvement at stall | KG-327-PSD reject negative determinant at bound or smaller feasible radius | Vary off-diagonal as in H:370-378 |
| 4 · trajectory intervention | Freeze state, replace equal-sized row sets, recompute suffix, score all outputs | G:94-137 | R:94-123,156-200, N:260-281,312-318 | Actual gate passes layer 0, rejects layer 12 for both selections | KG-327-KV reject exactness on one changed logit. Top-1 gate separately rejects one changed decision | Sweep held-out prompts and patch single heads under fixed costs |
| 4 · dependent sites | Signed 2×2 mixed difference and dual norm of residual | B:139-142, Ank:6-7, Q:38-53 | D:378-391 | Joint contrast 1, same-marginal product 0. TV bound 1/2 attained | KG-327-PAIR reject if contrast changes or bound misses on fixture | Test joint verifier against product at fixed marginals and quota |
| 3 · relay only | Binary transition with two inclusive thresholds | A/telemetry_v3.py:55-59, V3:209-219 | F:41-90, L:376-388 | Eight interior samples give 0 switches, endpoint alternation gives 8 | KG-327-HYS reject interior switch without override | Replay equal switch budgets with recorded scores |
| 3 · inverse only | Rank-one downdate of identity with noise dε | Braid:184-186, Ank:46,49 | D:227-250 | At d=3, ε=3, x=ones, radial multiplier 3/4, tangent 1. Orthogonal direction as control | KG-327-RMS reject any inverse residual or idempotence at this ε | Verify the split before learned channel scaling |
| 3 · linear infeasibility | Nonnegative multiplier annihilates normals and leaves positive RHS | W:17-20,27-30 | L:344-371 | (1,1) gives 0≥1. Same normals with both RHS zero admit the origin | KG-327-FARKAS reject nonzero normal sum or nonpositive contradiction | Log the dual when simultaneous barriers conflict |
| 2 · ordinary phase symmetry | Real part of a Hermitian scalar product on each coordinate plane | B:82-95,173-188,277-285 | R:97-115 | Standard dot already passes common rotation. One-sided rotation changes 1 to 3/5 | KG-327-PHASE reject new capability on tied-dot parity alone | Require a task where signed area adds information at equal width |

### Strongest transfer and its stopping point

Take D4's (Y=x_0) with covariance (P=[[2,1/5],[1/5,1]]), (X=x_1=(3/5)Y+(4/5)e_1). Then (C=Cov(X)=(9P+16I)/25), (D=Cov(X|Y)=16I/25). Independent standard Gaussian innovations give (x_2=(25/39)X+η) with (Cov(η)=(896/1521)I). This reproduces the final coefficients (5/13,12/13). Each observation row is (v=(25/39)e_i) with scalar variance β=896/1521. Here (e_i) in a row denotes a coordinate vector. The innovation variance already has the observation's units.

For each row compute the **pre-update** factor and update both matrices with the same map.

    g = (β + vᵀ C v)/(β + vᵀ D v)
    M ← M − (Mv)(Mv)ᵀ/(β + vᵀ M v)       M ∈ {C,D}
    ∏g = det(P)/det Cov(Y|x₂) = det(I + (25/144)P)

This is C's target determinant theorem verbatim. The separate oracle uses the explicit inverse of the prior and adds 25/144 only to observed precision diagonals, then evaluates a 2×2 determinant. It never constructs X. The endpoint is also (1+3ρ+(49/25)ρ²), ρ=25/144. [Direct cross-execution](check_transfers.py) additionally uses the wave downdate with the repository's D4 matrix routines.

| Equal two-observation budget | First factor | Second factor | Product |
|---|---:|---:|---:|
| Higher marginal variance first | 97/72 | 32761/27936 | 32761/20736 |
| Swapped order | 169/144 | 32761/24336 | 32761/20736 |
| Frozen marginal pivots | 97/72 | 169/144 | 16393/10368 |

The first row beats the swapped control at budget one. At budget two they tie exactly. This certifies an order-sensitive prefix and rules out an endpoint benefit for permuting the complete set. The two observations are **coordinates of one channel**. Counting successive correlated states as independent readings double-counts information. In a Markov chain (Y→X→x₂), access to X already makes x₂ conditionally uninformative about Y.

For the scalar schedule, condition on fixed clean data. If previous noise variance is u and current variance w=a²u+β, the covariance block has entries u, au, w. Its Schur variance is (u-(au)²/w=uβ/w). The initial u=0 is a point mass. S/verify.py:115-135 permits other joint laws with the same marginal variance. At positive u the deterministic DDIM coupling has conditional variance zero while DDPM has positive variance. A marginal identity alone cannot certify a skipped path.

### SNR, hysteresis and the opposite ranking

D3 uses a variance-preserving grid with reverse λ=σ²/α² equal to 144/25, 16/9, 9/16, 0 and eigenvalues 1/2, 1, 2, 5. The retained amplitude s/(s+λ) reaches half exactly when (1+s/λ≥2) for λ>0. At zero use the identity limit. Active counts are **0,2,3,4** versus **0,3,2,4** with the same interior steps exchanged. Every adjacent posterior change has rank four. In general the difference of two distinct scalar precision shifts is full rank on an SPD prior, since every (sλ/(s+λ)) changes. A rank-one observation is legitimate. A whole isotropic schedule shift usually needs all directions.

On the unit mode, total determinant gain rises from **169/144** to **25/9** between the first and last noisy reverse states. For one *additional independent unit-noise read* at each candidate state, the determinant factor is 1 plus current posterior variance. It **falls from 313/169 to 34/25**. Same cost, opposite preference. [Exact outputs](evidence/transfers.log) also show 0 versus 8 switches on alternating (.97,.93) versus (.98,.92) over eight samples. The hardware selector minimizes maximum remaining variance, then trace and index. Its latch uses a maximum posterior upper estimate plus thermal and memory overrides. Braid:473-520 and `wave2/exact/ExactObstructions/SchurEig/Minimax.lean:3-24` concern uncertain correlations. Neither specifies the distortion or price of four extra strips and four extra residual directions. No basis exists for assigning (10,4) early and (14,8) late from SNR alone.

### Two unexpected dual witnesses

At H's stall (M(1)=[[0,1/2],[1/2,0]]), take w=(1,−1). For a diagonal repair E, positivity implies (1≤wᵀEw=E₁₁+E₂₂≤2‖E‖∞). Q's repair inequality applies with the witness **restricted to mutable entries**. E=I/2 attains equality, with eigenvalues 0 and 1 after repair. A coordinate witness sees zero. Allowing off-diagonal changes would alter the bound. This is a one-parameter PSD feasibility problem, independent of the schedule grid.

D7 gives equal mass to 00 and 11. For the checkerboard sign matrix J, B's mixed difference is the pairing with J. Its value is 1 on the joint law and 0 on the product of its marginals. Thus for their difference E, (1=⟨J,E⟩≤‖E‖₁) and (1≤4‖E‖∞). Both bounds are attained, yielding TV=1/2 and maximum entry error 1/4. This uses the actual uniform marginals. Arbitrary products need not have zero mixed difference. The transfer certifies a failure of independence without assigning XOR semantics to the generator.

## 3 · Batching, reuse and the sm_86 question

### Why the two GPU results differ

A/V3:16-22,40-55,64-82 measures 196 real Qwen projections with channel permutation, scoring, sorting, projection onto U and a separate packed GEMV per row. At 14/8, B=1,8,32 yielded 1.18386×, 0.91208×, 0.43129×. B32 took 23.826295 ms against dense 10.276079 ms. Every shape group lost, including the skinny K/V at 0.19992×. The real kernel loads `Id[m*64+t]` and has no cross-row MMA (A/kernels_v3.py:162-196). At full 64/8, PPL was 77,703.44 versus 15.30 dense. At 14/8 the router won 0/100 matched quality draws. Even perfect batching cannot repair that evidence.

A/V3:159-186 instead times 32 square 4096 layers with shared synthetic routes. `A/kernels_v3.py:79-111` reads one tile index per strip, amortizes unpacking over rows and uses one FP16 dot with FP32 accumulation for B>1. At B32, 64 output CTAs cover 48 SMs. B1 still uses GEMV. Fixed B32 yielded 3.7226×, adaptive B1 9.6334×. These extremes span different regimes. The independent FP32 chain missed tolerance in 80/480 outputs (V3:12). The contrast combines shape, route, compression, mixing and execution changes. No timing isolates just mask sharing.

R:94-123,156-200 processes **B = prompt length + 65** on each transformer linear and **B = current open count ≤65** on the vocabulary head. It recomputes the full noncausal trunk. A time index, a site committed by PACT, a blocked attention edge and an activated **input-channel strip** occupy different index spaces. PACT checks ordered probability products, spacing and a one-site fallback (R:126-153). A product of site confidences is no joint guarantee by D7. The time grid in R:163,184-196 drives stock quotas. DSSC uses confidence, margin and persistence. None emits one channel subset per step.

### Exact conditional crossovers

Let d,n be input and output widths, h=1/d+1/n, and R₀=P/W in FLOP/byte. Use the local V2:46-57 effective W=332 GB/s and nominal P=38 TF/s, with 37–40 sensitivity. These are inherited model inputs. For one FP16 weight read, one input read and one output write, intensity is B/(1+hB). The dense ridge is **R₀/(1−R₀h)** when R₀h<1, otherwise unreachable. Weight traffic alone would give 9500/83≈114.46. The V2 flat-line fit 3.22/(0.540+0.02256B) gives 23.64 at 3× and 118.79 at 1× from the printed constants. These are **upper ends** on that declining branch. V2's quoted 23.9 and 119.5 are approximate, with the latter outside the stated fit range. V3 supplies no corresponding fit for these shapes.

For a hypothetical shared-mask ternary kernel let α=K/64, f=α+rh, g=α/8+rh, r the FP16 residual rank. In dense-weight streaming time units, with one fused input/output pass and effective sparse throughput ηP, the model is

    Dense  = max(1 + hB, B/R₀)
    Sparse = max(g + hB, fB/(ηR₀))
    Speed ≥ S  iff  S(g + hB) ≤ Dense  and  SfB/(ηR₀) ≤ Dense.

[Exact interval solver](roofline.py) intersects these inequalities separately on both dense branches. [Full rational table](evidence/roofline.txt) covers both budgets, all three P values, and two throughput assumptions. Restrict intervals to integer B≥1. The following examples use 14/8. η=1/4 is a sensitivity case, never fitted to the CPU or GPU.

| open-dcoder shape | Dense ridge at 38, exact | Dense ridge at 37 to 40 | Last B at ≥3× if η=1/4 | Last B at ≥1× if η=1/4 |
|---|---:|---:|---:|---:|
| Q,O 896→896 | 1064000/6921 ≈153.74 | 148.35–164.80 | 44 | unbounded |
| K,V 896→128 | unreachable | 22521.74 to unreachable | 39 | 824 |
| gate,up,down 896↔4864 | 224000/1661 ≈134.86 | 130.70–143.30 | 44 | unbounded |
| tied head 896→151936 | 1262968000/9616477 ≈131.33 | 127.38–139.33 | 43 | unbounded |

At P=38 the first prompt lengths reaching the dense ridge are 89 for Q/O and 70 for the MLP. The tied head cannot reach it. K/V intensity saturates at 112. At η=1 the model keeps ≥3× for Q/O and MLP at all B. K/V still stops at 1261/32 due to I/O. The two η cases already disagree at the observed B=73. Thus B>119.5 alone proves neither dense victory nor sparse victory. Under the η=1/4 sensitivity, all trunk shapes miss 3× at 73. Real launch overhead, repeated strip reads, padding, routing, achieved rates, caches and quantization quality remain unmeasured. R actually runs W4/W8 on CPU. No sm_86 result is inferred from it.

N:24-26,136-154,350-363 uses per-case FP32 networks 160→128→12 distinct 128→32→8 heads, and 32→224→224→16. None reaches this FP16 ridge at P=38 even under hypothetical batching. Training batch 32 and twelve independent heads do not yield a shared inference GEMM. Local text MDLM's 768→2304, 768→768 and 768↔3072 give ridges 142.84, 163.06, 140.66, well above its 64-row experiment. Local Qwen3's 1024↔2048, 1024→1024 and 1024↔3072 give 137.51, 147.41, 134.50 (`~/hf-releases/cache/Qwen3-0.6B-diffusion-mdlm-v0.1/config.json:15-19,53-65`). Issue-only models supply no local launch trace.

There is also a concrete porting blocker. A/qwen_v3.py:75-94 reshapes 64 strips into four planes. **896/64=14 is indivisible by four**. The existing real path needs repacking or padding before timing. The shared path hardcodes 4096. KG-327-GPU requires a shape-correct port with equality against decoded arithmetic, a fixed quality tolerance against the trained dense baseline, and interleaved matched-mask and dense timings at the same rows. Fit per-shape intervals only where actual measurements bracket a crossing. A/V2:13-15,23-31 shows why thermal mix and carryover can reverse pooled comparisons.

### Cache intervention on real weights

[Offline replay](audit_open_dcoder.py) lines 24–44 instrument R's expanded CPU forward. Lines 49–90 fit the V3 **score only** on a separate single calibration prompt, then run two greedy DSSC scans of a fixed addition prompt. The runner matches the release. The diagnostic uses expanded quantized weights, stable tie handling and FP32, with no ternary packing or model rewrite. It tests route equality. It has no calibrated PPL or speed endpoint.

[Two identical runs](evidence/open.log) started with 73 rows, 65 open. Sites 8 and 10 changed, leaving 63 open. Rank here counts singular values above 10⁻⁴ times the leading singular value of the 71×128 pre-RoPE key change on unchanged IDs. The tail is squared Frobenius energy beyond the best rank eight.

| Zero-based layer | Distinct K-projection routes, before → after | Identical routes / 71 | Changed keys / 71 | Numerical rank | Tail |
|---:|---:|---:|---:|---:|---:|
| 0 | 9 → 10 | 71 | 0 | 0 | 0 |
| 1 | 10 → 12 | 64 | 71 | 65 | 4.91% |
| 6 | 25 → 27 | 39 | 71 | 71 | 6.75% |
| 12 | 46 → 52 | 4 | 71 | 71 | 14.91% |
| 23 | 24 → 29 | 17 | 71 | 71 | 8.27% |

For each intervention hold the second state, positions, network and site count fixed. Replace K and V for 35 unchanged IDs at a single layer with first-scan values, then recompute downstream. Compare the first 35 with a seed-327 permutation of the 71 eligible rows, taking 35. Layer 0 had exactly zero logit drift in both arms. Layer 12 gave maximum absolute drift **0.713529 / 0.582069** and **1/63** top-1 changes in each. [Harness output](evidence/transfers.log) records the unchanged G gates with zero allowed drop and both arms required. The fixed selection has no top-1 advantage. One trajectory refutes universal exact reuse. It estimates no population effect.

The surviving optimization is local. Before the first attention mix, unchanged token and position determine the same input and pointwise projections. Identical mask embeddings can also share pre-rotation work. After mixing, even unchanged rows see different keys and values. A rank-r forward residual neither bounds the rank of an activation difference nor supplies an inverse to update.

## 4 · Killed metaphors

| Stage A claim | Stage B obstruction and falsifier | Gate and matched comparison |
|---|---|---|
| Diffusion supplies one free shared mask or batch threshold | R:156-200 indexes sites. A/kernels_v3.py:163-190 indexes channels. At layer 12 the latter produced 52 distinct sets on scan two. Patches and BD3LM blocks do not impose equality. | KG-327-GPU killed as a guarantee. Compare exact per-row outputs to a forced common route before timing. |
| A few token edits imply a rank-eight cache correction | D3 changes every positive mode. Real layer 12 leaves 14.91% energy outside rank eight. Ank:49 explicitly separates forward residuals from inversion. | KG-327-KV killed by the two stale-row arms against fresh recomputation. |
| SNR is SEIG-5, or later steps always deserve 14/8 | R:173-199 has no strip budget. The extra-read ordering reverses the total-gain ordering. L:378-385 divides by noise to bound chatter. V3:211 records five transitions. | KG-327-SNR killed for the action rule. Compare one equal-cost read early and late. A future policy must beat shuffled and constant-cost allocations. |
| A Hermitian pair adds invariance to ordinary attention | R:97-115 already computes the real part of conj(q)k after rotations. A common phase cancels, a relative phase remains. B:173-188 fails for unequal charges. | KG-327-PHASE killed against the standard dot. A one-sided 3/5,4/5 rotation changes a unit self-dot to 3/5. |
| Axial RoPE or cached features create phase-cancelling memory | For a translation h, plane j gains exp(iωⱼ·h). Cross-plane products keep exp(i(ωₖ−ωⱼ)·h). Different axes generally fail. R has one position axis, no tied-band address bank. Holding phases fixed cannot undo content change. | KG-327-PHASE/KV killed. Compare equal and unequal frequencies, then same positions across the two scans. Higher-order binding needs net zero charge and an actual readout. |
| The strict L∞ brackets transfer to step allocation | QLP `certificates/psd_corr_completion/README.md:32-38` gives (971,972), (966,967), (981,982) per thousand for three particular masks. S/verify.py:61-112 checks fixed grids. No corresponding signed group action, free entries or repair objective. | KG-327-LP killed. Uniform, early and late all pass their identities. Membership alone cannot rank them. |
| A five-cycle cost or chirality theorem governs five steps | `wave2/exact/README.md:72-74,86-95` gives a rank-three feasible cost 1/2 and integer minimum 1. `wave2/CycleCost.lean:7-19` gives a separate feasible 12/25. Neither certifies the SDP optimum. No frustrated signed cycle or determinant-one permutation action appears in D4. | KG-327-C5 killed. Match five draws on a path versus a signed cycle. Removing the frustrated closing edge admits zero cost. |
| Every constrained update is a quotient LP | L:344-359 contains a Farkas contradiction. H:319-366 is a PSD pencil. `dllm/docs/BEDROCK_IDENTITIES.md:21-27` minimizes Σaᵢ/xᵢ under linear cost, with square-root allocation. These supply no discrete minimax step certificate. | KG-327-LP killed. Compare a feasible zero-RHS system and the contradictory pair. Equal weights alone do not define a quotient. |
| DDIM, heat flow and Markov inference have interchangeable trajectories | T checks a conditional law. S permits multiple couplings. Heat Thomas elimination shares the scalar Schur pivot, while a Crank–Nicolson mode has multiplier (1−z/2)/(1+z/2), negative for z>2. Gaussian gains remain positive. | KG-327-VAR killed beyond elimination. Hold marginals fixed, vary coupling. At z=4 compare −1/3 to resolvent 1/5. |
| Absorbing commits or successful skip prove quality and causality | R:197-199 prevents revisiting committed PACT/DSSC sites by construction. N:312-318 certifies selective head parity, with matched random resets. `RESULTS_STAGE2.md:5,55-70,101-108` reports 63.3896% fewer violations versus random, yet 3,155 flips versus 601.8 unhysteretic per seed. | KG-327-KV killed for generalization. Same-state dense/skip parity tests work omission. Random placement tests reset policy. Neither licenses skipping time steps or claiming task accuracy. |
| Orthogonal symmetry guarantees low-bit fidelity or silicon savings | `dllm/docs/NEGATIVE_RESULTS.md:20-40` reports H128/identity KL ratios 2.31, 2.90, 1.87 at equal bytes. Group quantization need not commute with rotations. Ank:44-52 measures a switching proxy on a different circuit. | KG-327-GPU killed. Keep the identity basis and byte-matched random protection, measure actual hardware separately. |

## 5 · Stage-1 receipt and reproducibility

Run `bash replay.sh` from this directory. [Independent probe](verify_diffusion_convergence_lpi327.py) lines 13–25 transcribe D3/D4. Lines 33–47 bind the local unmodified [schedule table](evidence/schedules.jsonl) before parsing. Lines 50–119 implement downdates, independent posterior precision, scalar elimination and the PSD cut. Lines 121–179 exercise the controls. The probe needs only the standard library and bundled data. [Replay script](replay.sh) selects `$HOME/.venvs/aletheia-gpu/bin/python3`, CUDA_VISIBLE_DEVICES empty and HF_HUB_OFFLINE=1.

- **11/11 semantic faults caught** at lines 180–208, with a clean counterpart accepted for each. Wrong update sign, stale covariance, total instead of conditional noise, unscaled observation, zero conditional covariance, deleted correlation, duplicate observation, skipped observation, swapped interior schedule, wrong Rayleigh direction and a +1/1000 posterior mutation. The last test bypasses the hash deliberately to exercise the mathematical check.
- [Four byte-identical runs](evidence/parity.log) used `-I -B`, `-I -O -B`, `-I -B -W error` and `-I -O -B -W error`. Empty stderr, zero bare asserts, zero Boolean connective sites. **Stdout SHA-256** `18e1aa6db0fdf91512cb1b88013d0818a5298e8bb12a44fa4c2f00c502339bcf`. Script SHA-256 `42cb8965920e485ad16d6ee57cb34063c6e9e7873e378ae8284cb2cc4915a1e6`.
- The installed Aletheia 2.1.0 exhaustive guard mutation run initially missed deletion of an I/O error handler. The added non-directory negative control now requires typed rejection. [Final mutation output](evidence/mutate.json) shows 3/3 discovered guards killed, separate from the semantic faults. [S19c](evidence/zone-self.json) passed its own 23 CLI and 18 in-memory reference attacks. These test the fuzzer's reference targets. This probe has no external certificate CLI.
- [Supplementary checks](check_transfers.py) require the pinned sprint sources. [Model audit](audit_open_dcoder.py) additionally needs the local cached release, PyTorch, tokenizers and safetensors. Both ran with isolated Python and warnings as errors. The two model logs were byte-identical. No GPU dispatch, fresh Lean build, external reviewer or novelty claim. The cloned source stayed clean.

**Next experiment.** Test exact first-layer reuse first. Reuse only pre-attention projections with identical IDs and unchanged normalization inputs, apply RoPE at the correct position and recompute all downstream attention. Require full fresh-logit parity against the uncached path and reject any stale deeper-layer shortcut. Time only after equality. This keeps the strongest positive control and the layer-12 counterexample in the same experiment.
