# W7-B · What carries the negative gain, and why does Muon_shell lose at 4 bits?

**The value branch carries 94.6%, 85.9% and 79.5% of the mean local opposition** on Qwen, Smol and Hone. The gate contributes in all three means. Static channels capture part of the effect, especially on Qwen and Smol. Ranking channels separately for each token captures much more on Hone. Smol shows the clearest preference for its own attention matrix.

**The largest isolated PTQ cost and the source of the excess differ.** Muon_shell’s head alone costs 0.004858 KL, slightly less than AdamW_shell’s. With both heads clean, quantizing the four blocks costs 0.009069 versus 0.001707. L3 is the largest mean block contributor and its V rows are the largest individually tested Q, K or V slice. No single block accounts for the spike. Halving Muon’s rate brings KL to 0.004714 while costing 12.19 percentage points of clean accuracy.

### SOP-27 · Work backward from a decisive test

A dedicated eraser should keep its advantage on new prompts. A layer-specific mechanism should prefer its own output covariance to both neighbors. An intrinsic PTQ penalty should persist when error magnitude and output scale are controlled. These predictions separate channel identity from routing, matrix coupling from realized writes, and quantization noise from downstream amplification. The classifications below cover all tables. **CERTIFIED_BEDROCK** is limited to identities and finite counterexamples to universal claims. Estimates and interpretations remain **OPEN_BOUNDARY**. Failed explanations are **FALSE_BEDROCK_SUSPECT**.

## A · Live SwiGLU

### 1 · Why does freezing the denominator preserve opposition?

**T1.** I re-encoded the 16 W7-A prompts, checked their token IDs, native residual addition and invocation order, then dropped t=0. Qwen2.5-0.5B contributes calls 4–19 and SmolLM2-360M 5–26, each at positions 1–14. Hone-Muon-125M contributes calls 2–9 at positions 1–15, including its second traversal of shared weights. The 10,432 token-call pairs are dependent. Means weight tokens equally within each call, then calls equally within each model.

**T2.** Let D = diag(γ)/RMS(x), u = Dx, du = Da, g = W_gate u, v = W_up u, s = SiLU(g), and use Δg = W_gate du and Δv = W_up du. The product rule gives two vectors

    value = W_down (s ⊙ Δv)
    gate  = W_down (v ⊙ σ(g) ⊙ [1 + g ⊙ (1−σ(g))] ⊙ Δg).

Each gain is the dot product with a divided by ‖a‖². The exact derivative adds the two. The unit step also changes the gate while the value changes. To attribute that step, set Δs = SiLU(g+Δg)−s and split the interaction equally between (s+Δs/2)⊙Δv and Δs⊙(v+Δv/2) before W_down. This is the average of both replacement orders. Only the sum is independent of that convention.

| Model | Value | Gate | Sum | FD | Value % | Finite value | Finite gate | Unit sum |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Qwen | -0.3687739 | -0.0212351 | -0.3900090 | -0.3900091 | 94.6 | -0.3665262 | -0.0259337 | -0.3924599 |
| Smol | -0.1934890 | -0.0316973 | -0.2251863 | -0.2251863 | 85.9 | -0.1903436 | -0.0325253 | -0.2228689 |
| Hone | -0.0205224 | -0.0052816 | -0.0258040 | -0.0258041 | 79.5 | -0.0220105 | -0.0079848 | -0.0299953 |

**T3.** FD is a forward difference of two independently evaluated MLP endpoints at step 10⁻⁵, divided by the step. Computation uses FP64 after the native FP32 forward and Hone weight decoding. Across all tokens the worst relative vector error is 1.483×10⁻⁵ and the largest absolute gain error is 4.273×10⁻⁶ (upper bounds rounded up). Finite differences have truncation error. The per-channel sums close within 6.67×10⁻¹⁶ and the symmetric finite split within 1.95×10⁻¹⁵. Largest per-call changes from W7-A are below 6.91×10⁻⁹ for the derivative and 3.14×10⁻⁸ for the unit step.

**T4 · CERTIFIED_BEDROCK** for the two product identities. A gate-only explanation fails because value gain is negative in 45/46 calls. Gate is negative in 33/46. Smol call 24 has positive value (+0.158659) and gate (+0.015673). **OPEN_BOUNDARY** for a learned purpose or a prediction-level causal split. W7-A removed a joint native component. The present decomposition holds RMS fixed.

### 2 · Why can a concentrated derivative come from changing neurons?

**T1–T2.** Multiply each intermediate term above by (aᵀ W_down)ₖ to recover raw signed contributions to the dot product, then divide by ‖a‖² for gain contributions c. Rank each branch separately and rank their signed sum for jac. Triples are percentages at the top **1 / 5 / 10%** of width, rounded up to whole channels (widths 4864 / 2560 / 2496). Per token, divide the selected negative mass by Σₖ max(−cₖ,0) and average. Static first averages signed c over tokens within the call and then takes negative mass. The raw version repeats that operation before gain normalization. Token rankings are invariant to this normalization.

| Model | Branch | Per token | Static after averaging | Static raw dot |
| --- | --- | --- | --- | --- |
| Qwen | value | 31.8 / 58.0 / 73.3 | 33.3 / 53.8 / 65.3 | 32.0 / 52.7 / 64.4 |
| Qwen | gate | 34.9 / 67.0 / 82.3 | 31.9 / 57.9 / 72.2 | 30.8 / 56.9 / 71.4 |
| Qwen | jac | 29.5 / 55.6 / 71.1 | 31.7 / 52.4 / 64.2 | 30.3 / 51.1 / 63.2 |
| Smol | value | 31.0 / 59.3 / 74.9 | 27.9 / 51.6 / 65.1 | 25.6 / 49.3 / 63.1 |
| Smol | gate | 34.8 / 66.0 / 81.4 | 34.3 / 59.1 / 72.5 | 31.8 / 56.6 / 70.6 |
| Smol | jac | 28.4 / 55.9 / 71.8 | 27.4 / 50.4 / 63.7 | 24.5 / 47.5 / 61.2 |
| Hone | value | 28.1 / 62.4 / 79.0 | 11.8 / 33.1 / 49.5 | 12.1 / 33.8 / 50.3 |
| Hone | gate | 27.5 / 62.4 / 80.1 | 13.2 / 36.3 / 53.5 | 13.6 / 37.0 / 54.2 |
| Hone | jac | 25.4 / 59.0 / 76.6 | 11.3 / 32.2 / 48.5 | 11.5 / 32.8 / 49.3 |

**T3.** Static averaging cancels opposing signs before ranking. For a common denominator, pool all token negative mass within each call. Compare selection by token, a fixed set ranked by mean gain, and a fixed set ranked on eight prompts and scored on the other eight, swapping halves. All three gross columns use that same denominator. The last two columns divide mean selected opposition by the magnitude of the net model gain, retaining offsets for the fixed set. Ratios above 100% reflect cancellation by other channels. JSON includes branch-level values and the static top 1% IDs for each call.

| Model | Routed gross | Fixed gross | Held-out gross | Routed / net | Fixed / net |
| --- | --- | --- | --- | --- | --- |
| Qwen | 30.2 / 56.2 / 71.6 | 18.6 / 32.5 / 41.3 | 18.0 / 30.9 / 38.9 | 65.7 / 124.3 / 158.7 | 39.8 / 68.0 / 83.1 |
| Smol | 29.5 / 56.9 / 72.5 | 17.0 / 32.4 / 42.3 | 16.3 / 30.8 / 40.0 | 64.8 / 123.7 / 157.0 | 37.3 / 67.0 / 83.5 |
| Hone | 25.2 / 58.9 / 76.5 | 4.6 / 14.5 / 23.5 | 3.3 / 11.1 / 18.7 | 131.0 / 305.2 / 396.7 | 18.0 / 51.4 / 77.6 |

**T4 · CERTIFIED_BEDROCK** for the accounting and the upper bound. Selecting the largest k nonnegative contributions independently maximizes the sum on each token by exchange. No shared k-set can exceed that sum. **FALSE_BEDROCK_SUSPECT** for a fixed 1% carrying most gross opposition, even the token-wise upper bounds are below 31%. **OPEN_BOUNDARY** for dedication. Held-out top 1% captures 18.0 / 16.3 / 3.3% against a uniform subset expectation near 1%. This suggests reusable concentration alongside routing. It does not show that these neurons perform only this function.

### 3 · Why does a different prompt’s attention write also work?

**T1–T3.** For the current call, average s/RMS(x) and v⊙SiLU′(g)/RMS(x) over tokens before multiplying the input matrices, γ and W_down. This gives the exact token-mean Jacobian J̄ by linearity. Contract J̄ with OOᵀ/‖O‖²_F for each neighbor and the current W_O. This uses all columns, FP32 matrix products and FP64 reductions, with a direct same-layer column check within 2×10⁻⁶. Isotropic uses tr(J̄)/d. Permuted uses the current O with W_down columns reassigned by seed 72000 + physical index. Hone’s neighbors follow invocation order across the loop.

| Model | Previous | Same | Next | Isotropic | Permuted | Same < prev / next / both |
| --- | --- | --- | --- | --- | --- | --- |
| Qwen | -0.3069524 | -0.3437372 | -0.3483248 | -0.2649978 | 0.0000562 | 13 / 8 / 8 of 16 |
| Smol | -0.1921939 | -0.2114946 | -0.1967583 | -0.1604555 | -0.0001251 | 19 / 17 / 14 of 22 |
| Hone | -0.0132352 | -0.0119744 | -0.0148762 | -0.0108293 | -0.0000382 | 0 / 0 / 0 of 8 |

**T4 · CERTIFIED_BEDROCK** against universal own-layer preference. Same beats both neighbors in 22/46 calls and loses to both neighbors in every Hone call. Same beats isotropic in 44/46 and shuffled in 46/46. **OPEN_BOUNDARY** for a common subspace. Both neighbors beat isotropic in each model mean. Smol has an additional same-layer advantage. OOᵀ measures covariance under white inputs. Actual head activations have their own covariance and dependence on x. This trace cannot identify a unique subspace, a causal lag or an optimizer effect.

## B · V=512 quantization surprise

### T1 · Did the task, logits or quantized scope change?

[W5-A](REPORT_W5A_2X2_CAUSAL_ARRANGEMENT.md) reports 3.94× lower mean full KL for Muon with shell initialization, with wins in two of three seeds. Its [implementation](scripts/probe_w5a_2x2_causal_arrangement.py) uses **64 vocabulary entries** (32 opening symbols), a structured stack task, 320 updates, separate projections and a decaying schedule. W7-A’s shell instead raises Muon KL by a factor of 1.5291. The sign reversal cannot identify an effect of vocabulary size alone.

I retrained the W7-A grid with seeds 0 and 1, 512 tokens, d=64, four heads, four blocks, packed QKV and untied head. Each seed uses the same initialization hashes and data as W7-A. Standard embedding SD is 0.02, shell radius 8 at initialization. Training uses the first 200 batches of 16 from the W6-B repeated 12-token Zipf/successor stream, seed 8100 + run seed. AdamW peaks at 0.007 for auxiliary parameters and 0.003 for AdamW blocks. Muon uses W7-A’s five-step update at 0.022 before shape scaling. All runs use 15-step warmup and 0.1 decay. Evaluation covers 256 × 23 targets, seed 9200. Clean CE, accuracy, full-4b KL and accuracy, and Cathedral5 KL reproduce within 10⁻¹² per baseline run. Clean logits are identical after weight restoration.

Full PTQ rounds the 16 block matrices and head to symmetric integers −7…7 at row absmax/7. RMS gains, embeddings and activations stay FP32. KL is mean D(clean ‖ quantized) in nats. With δ = z_q−z, MSE is E‖δ‖² summed over vocabulary. Fisher / 2 is E Var_{i∼p}(δᵢ)/2. Both use FP64 over all logits.

| Cell | CE | Acc | 4b acc | Mean ‖z‖ | H(p) | MSE | Fisher / 2 | KL |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| AdamW_std | 3.31355 | 0.42544 | 0.42315 | 45.57332 | 3.70997 | 8.92201 | 0.00662986 | 0.00664366 |
| AdamW_shell | 3.29834 | 0.46467 | 0.46289 | 47.15274 | 3.50149 | 10.16106 | 0.00690224 | 0.00688878 |
| Muon_std | 4.05075 | 0.31751 | 0.31437 | 46.37480 | 4.19459 | 11.45940 | 0.00936853 | 0.00940941 |
| Muon_shell | 3.33452 | 0.43274 | 0.42570 | 49.68205 | 3.66515 | 19.98027 | 0.01434343 | 0.01438784 |

**CERTIFIED_BEDROCK** for the identity KL = log E_p exp(δ) − E_p δ per prediction, by substituting softmax. Adding a constant to every δᵢ leaves KL unchanged and can grow MSE without bound. Thus no function of MSE alone recovers KL for arbitrary logits. The second-order term closely tracks the observations, within 0.000045 in all four means. **FALSE_BEDROCK_SUSPECT** for sharpness alone. AdamW_shell has lower entropy than Muon_shell and about half its KL.

### Which weights explain the excess?

The first intervention quantizes only the named component. Embedding-only is an extra sensitivity control. The second holds one component at FP32 during otherwise full PTQ. Interaction is full KL minus the sum of the five in-scope isolated KLs.

| Only 4b | L0 | L1 | L2 | L3 | lm_head | embed |
| --- | --- | --- | --- | --- | --- | --- |
| AdamW_std | 0.00102519 | 0.00020049 | 0.00081345 | 0.00038168 | 0.00419824 | 0.00219864 |
| AdamW_shell | 0.00016537 | 0.00014645 | 0.00019020 | 0.00117943 | 0.00517018 | 0.00475553 |
| Muon_std | 0.00373253 | 0.00039216 | 0.00043282 | 0.00100753 | 0.00357940 | 0.00236904 |
| Muon_shell | 0.00220599 | 0.00096567 | 0.00193182 | 0.00325754 | 0.00485777 | 0.00469791 |

| Kept clean | L0 | L1 | L2 | L3 | lm_head | Interaction |
| --- | --- | --- | --- | --- | --- | --- |
| AdamW_std | 0.00569875 | 0.00642257 | 0.00573291 | 0.00627602 | 0.00242203 | 0.00002461 |
| AdamW_shell | 0.00673877 | 0.00669901 | 0.00667747 | 0.00569772 | 0.00170686 | 0.00003715 |
| Muon_std | 0.00555527 | 0.00897113 | 0.00885110 | 0.00810102 | 0.00590820 | 0.00026498 |
| Muon_shell | 0.01152688 | 0.01306472 | 0.01164664 | 0.01105969 | 0.00906886 | 0.00116905 |

| Block | QKV | Q | K | V | Out | FF in | FF out |
| --- | --- | --- | --- | --- | --- | --- | --- |
| L0 | 0.00039542 | — | — | — | 0.00033445 | 0.00068697 | 0.00066491 |
| L1 | 0.00035206 | — | — | — | 0.00037076 | 0.00013872 | 0.00010096 |
| L2 | 0.00120049 | 0.00014586 | 0.00017122 | 0.00089719 | 0.00041448 | 0.00010424 | 0.00007080 |
| L3 | 0.00220722 | 0.00024202 | 0.00052346 | 0.00143075 | 0.00069589 | 0.00016357 | 0.00011702 |

The last table isolates each Muon_shell tensor, then splits the two largest mean QKV costs into separate row interventions. The head costs 0.004604 / 0.005111 across seeds. L3 leads the blocks in seed 0 (0.003704), while L2 narrowly leads in seed 1 (0.002892 versus 0.002812). Keeping L3 clean reduces mean full KL by 0.003328. The largest absolute isolated tensor is the head, but the block-only gap against AdamW_shell is 0.007362 of a 0.007499 full gap. The interaction term prevents interpreting those contrasts as additive contributions.

**CERTIFIED_BEDROCK** against exact additivity here, with a +0.001169 Muon_shell residual. The embedding is excluded from full PTQ by construction. **FALSE_BEDROCK_SUSPECT** for a unique defective layer. Muon_shell retains an L0 advantage over Muon_std (0.002206 versus 0.003733), outweighed by later blocks, head and interactions. **OPEN_BOUNDARY** for why the late V directions matter most.

### T2 · Why do similarly ranked weights give different KL?

Entries are **effective rank / Frobenius norm / crest / squared 4b error**. Effective rank is exp(entropy of singular values normalized by their sum), averaged over a block’s four matrices. Norm and noise pool entries, and crest uses the global absolute maximum divided by pooled RMS. Seed averaging comes last. Individual tensors are under `synthetic.runs[].metrics.weights`.

| Layer | AdamW_std | AdamW_shell | Muon_std | Muon_shell |
| --- | --- | --- | --- | --- |
| L0 | 51.47 / 8.34 / 4.87 / 0.84 | 51.73 / 8.31 / 5.09 / 0.83 | 58.00 / 25.24 / 5.54 / 7.88 | 57.82 / 20.16 / 5.87 / 5.09 |
| L1 | 49.22 / 7.64 / 7.55 / 0.65 | 51.43 / 8.52 / 7.03 / 0.86 | 57.56 / 24.83 / 6.63 / 7.70 | 57.68 / 20.03 / 6.19 / 4.99 |
| L2 | 46.45 / 9.58 / 6.65 / 0.91 | 50.46 / 9.14 / 7.34 / 0.92 | 57.36 / 25.30 / 6.32 / 8.08 | 57.57 / 20.59 / 6.74 / 5.30 |
| L3 | 47.95 / 8.68 / 7.08 / 0.85 | 45.72 / 11.10 / 5.87 / 1.44 | 57.15 / 25.38 / 6.87 / 8.09 | 57.18 / 20.43 / 6.84 / 5.27 |
| lm_head | 46.54 / 20.52 / 4.43 / 4.13 | 57.43 / 23.70 / 4.21 / 5.30 | 49.04 / 21.03 / 4.04 / 4.39 | 57.22 / 23.87 / 4.34 / 5.53 |
| embed | 51.77 / 15.64 / 4.64 / 2.68 | 63.05 / 159.75 / 3.83 / 288.10 | 55.90 / 15.73 / 4.09 / 2.72 | 63.04 / 161.34 / 3.92 / 296.10 |

Hadamard quantizes W R then multiplies by Rᵀ, with orthogonal signed 64-wide Walsh–Hadamard blocks (seed 77000 + tensor index in model order). Dyadic uses Q(W S) S⁻¹ with exponents round(mean log₂ column absmax − log₂ column absmax). Both transformations preserve the clean operator when inverted. Group 16 assigns a scale per 16 contiguous input weights per row. Cathedral5 uses five bits only on L0 and L3. These schemes differ in scale storage, transforms and bit cost.

| Cell | Row 4b | Hadamard | Dyadic | Group 16 | Cathedral5 | Block noise² | Blocks only | Unit blocks |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| AdamW_std | 0.00664366 | 0.00804068 | 0.00819260 | 0.00500114 | 0.00551834 | 3.2482 | 0.00242203 | 0.00286767 |
| AdamW_shell | 0.00688878 | 0.00770201 | 0.00871770 | 0.00437833 | 0.00583546 | 4.0518 | 0.00170686 | 0.00140675 |
| Muon_std | 0.00940941 | 0.01099245 | 0.01046952 | 0.00580083 | 0.00555374 | 31.7462 | 0.00590820 | 0.00075166 |
| Muon_shell | 0.01438784 | 0.01440730 | 0.01913669 | 0.00919121 | 0.00985978 | 20.6569 | 0.00906886 | 0.00169352 |

The final three columns isolate the four blocks. Noise² sums their squared weight errors. Blocks only leaves the head clean. Unit blocks replaces each block’s error E by E/‖E‖_F, keeping its direction and the clean head. This last control uses continuous weights and measures sensitivity along the observed rounding directions.

**FALSE_BEDROCK_SUSPECT** for an unavoidable rank or absolute noise penalty. Muon_std has more noise and lower KL than Muon_shell. Equalizing each block’s noise narrows the Muon_shell / AdamW_shell block KL ratio from 5.31 to 1.20, while Muon_shell still costs 2.25× Muon_std. **OPEN_BOUNDARY** for amplification versus direction. The Hadamard mean barely changes for Muon_shell and the two seed effects oppose. Dyadic scaling worsens its mean. Group 16 lowers it 36.1% and improves all eight baseline runs, leaving Muon_shell last by mean KL under grouping. Cathedral5 improves all eight as well, including a 41.0% mean drop for Muon_std.

### T3 · Does a lower learning rate remove the penalty at matched scale?

I retrained Muon_shell at 0.0165 and 0.011 with the same paired seeds, radius and auxiliary optimizer. I then applied two **separate post-training** controls per run. One multiplies clean and quantized logits by 40/E‖z‖. The other applies the same positive scalar to both to soften clean validation CE to 4.1 by safeguarded Newton iteration. Both targets are met within 10⁻⁹. CE 4.1 permits softening even the weakest baseline. Matching on validation is diagnostic. It neither equalizes learned capability nor provides an independent test of calibrated performance.

| Cell | CE | Acc | 4b acc | Mean ‖z‖ | 4b KL | KL at ‖z‖=40 | KL at CE=4.1 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| AdamW_std | 3.31355 | 0.42544 | 0.42315 | 45.57332 | 0.00664366 | 0.00546030 | 0.00210558 |
| AdamW_shell | 3.29834 | 0.46467 | 0.46289 | 47.15274 | 0.00688878 | 0.00549238 | 0.00229165 |
| Muon_std | 4.05075 | 0.31751 | 0.31437 | 46.37480 | 0.00940941 | 0.00729291 | 0.00768404 |
| Muon_shell | 3.33452 | 0.43274 | 0.42570 | 49.68205 | 0.01438784 | 0.01030775 | 0.00474192 |
| Muon_shell_75pct | 3.69779 | 0.38273 | 0.37933 | 51.32945 | 0.00714386 | 0.00483822 | 0.00349543 |
| Muon_shell_half | 3.97328 | 0.31089 | 0.30732 | 52.20359 | 0.00471417 | 0.00314572 | 0.00333448 |

**CERTIFIED_BEDROCK** against a monotonic norm-only explanation on this grid. The half-rate model’s norm grows from 49.682 to 52.204 while KL falls from 0.014388 to 0.004714. Positive scaling preserves the argmax, so the accuracy sacrifice survives both controls. **FALSE_BEDROCK_SUSPECT** for a free rescue. Both lower rates reduce KL in each seed even under both controls, but both lose clean accuracy. At matched norm the original Muon_shell still ranks worst. At matched CE Muon_std now ranks worst, and Muon_shell still has over twice AdamW_shell’s KL. Matching the metric changes the comparison.

### T4 · Where the inference stops

**OPEN_BOUNDARY** for an optimal radius or rate law. Among these three rates 0.011 minimizes KL and 0.022 maximizes accuracy. No radius sweep or matched-training-CE optimum follows from two seeds. Even exact samples at three rates cannot determine an unrestricted continuous curve between them. Adding a bump supported strictly between sampled rates leaves every observation unchanged. This non-identifiability holds without a shape assumption and says nothing about the true curve’s shape.

The next discriminating tests would compare static channel removal to equal-mass routed removal on fresh prompts, whiten realized head inputs before the lag comparison, and exchange matched-length PTQ error directions across paired models at a common training CE. A vocabulary attribution would also require holding the generator, optimizer schedule and projection packing fixed across vocabulary sizes. No general physical limit or cross-model causal link is claimed.

### Reproduction

[Probe](scripts/probe_w7b_swiglu_and_muon_peel.py) · [Machine-readable observations](w7b_results.json) · [Receipt](RECEIPT_W7B.md) · [W7-A protocol](REPORT_W7A_JACOBIAN_PEEL_AND_PAYOFF.md)

Run from this directory. Repeat with the two other interpreter modes in the receipt, using separate destinations and comparing bytes. The script checks its AST and pins the W7-A JSON and helper digests. JSON stores versions, script digest, paths, token IDs, physical block and call indices, initialization and trained parameter hashes, data digests, per-seed measurements and full-precision means. Wall times are kept out of the JSON.

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
  --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
  scripts/probe_w7b_swiglu_and_muon_peel.py /tmp/w7b-replay.json
```
