# Door 1 · ML-7A × ML-7B on Dory 2.0-4B

**CLOSED_ARTIFACT** covers the runnable offline benchmark. **KG-D1B failed.** No Cycle 1 operator improved KL over uniform W4. The equal-budget Cycle 2 output-row allocation brought KL down by 19.766% and NLL down by 0.002533 nats. It narrowly missed 20%. Adding activation-weighted clipping reached 29.132% KL reduction while raising NLL by 0.042297. These results support neither deployment nor a general impossibility claim.

## Cycle 1 · held-out tokens

The frozen split contains eight calibration prompts (575 tokens, range 67–80), six direct-answer tasks and six independent NLL blocks. The latter give 1,168 scored next tokens. Every block starts with BOS and resets state. The tasks and blocks share a padded batch with separate attention, convolution and GDP states. Only calibration enters the row rankings or diagonal statistics. Token IDs, answer keys and split are bound by SHA-256 `b17637bfb1d59e0b7ed77e23ed8829c1fc7201b16d95ef0692486ea0de58848a`. The source embeds the actual texts.

| Arm | NLL | KL | Top-1 | Exact | KL reduction vs W4 |
|---|---:|---:|---:|---:|---:|
| `BF16_REF` | 2.086098508 | 0.000000000 | 100.0000% | 0/6 | — |
| `W4_RTN` | 2.094597118 | 0.111131806 | 85.2740% | 0/6 | +0.000% |
| `ML7B_TRACE_W4W6` | 2.105556039 | 0.111892064 | 86.1301% | 0/6 | -0.684% |
| `TRACE_0625` | 2.108272251 | 0.119615256 | 85.1884% | 0/6 | -7.634% |
| `ML7A_INPUT_GAUGE` | 2.114438335 | 0.129398001 | 85.5308% | 0/6 | -16.437% |
| `ML7AB_BRAID` | 2.100815110 | 0.113267353 | 85.6164% | 0/6 | -1.922% |

Scores are token means in nats and full-vocabulary KL(BF16 ∥ arm). Top-1 compares the argmax with BF16 at each teacher-forced position. Dory uses four loops, 52 unique layers, 124 layer visits, three GDP updates per token and per-loop GQA caches. The installed Dory class implements an earlier architecture. This runner implements the Dory 2 equations using the local Apache-2.0 NVIDIA AutoModel layer, model and GDP references. It uses the exact BF16 checkpoint without quantization for the reference, FP32 reductions and GDP state, and BF16 projections. A separate seven-step recurrence check measured max state error 1.79e-07 and BF16 readout versus FP32 error 0.00095. No independent full-model parity run was available.

### Operator and KG-D1A

* Symmetric group RTN uses 128 consecutive input weights per row, max absolute value divided by 7 or 31, nearest-even rounding and saturation. All GQA and GDP Q/K/V and output projections, GDP a/b/z gates, and MLP up/down matrices use W4 unless explicitly upgraded or restored. The embeddings, head, convolution, normalizers, loop conditioning with its adapters, seam and state update stay BF16. All low-bit arms simulate dequantized BF16 execution. Reported bpw is incremental code payload, excluding row indices, common group scales and runtime workspaces.
* For preactivation z, define a = ReLU(z)². The local pullback uses the squared norm of each down-projection column after applying the post-mixer gate. The score sums 4a² times this norm divided by the residual mean square plus 1e-5 over valid calibration tokens and visits. This is activation energy times squared local derivative sensitivity, with an isotropic downstream metric. It approximates the downstream loss. The top 1,536 of 12,288 rows in each of 23 up projections receive W6 (+0.25 bpw on those matrices). The half-budget test uses 768 rows (+0.125 bpw).
* For ML-7A, R is normalized H₁₀₂₄ ⊗ (I₃ − 2·11ᵀ/3) followed by layer-specific signed permutations within 64-channel blocks. The runner materializes R, rotates activations online and quantizes WRᵀ. The identity (WRᵀ)(Rx) = Wx holds before rounding. No residual gate is crossed. ML-7AB uses exactly the ML-7B row masks.
* **KG-D1A passed.** On each calibration MLP visit, four actual input vectors and every 64th weight row gave maximum FP64 output discrepancy 3.73e-14 and peak absolute BF16 weight round-trip error 0.000259399. The mixed-precision diagonal label matrix commuted with the live ReLU derivative support with error 0.000. The post-mixer residual gate sees the identity. This establishes a structural commutator only. Quantizing weights can still change the sign of a preactivation and the final output.

### Matched controls and KG-D1B

| Arm | NLL | KL | Top-1 | Exact | KL reduction vs W4 |
|---|---:|---:|---:|---:|---:|
| `NULL_MAG` | 2.089825784 | 0.106391136 | 85.5308% | 0/6 | +4.266% |
| `NULL_RAND_319` | 2.097868940 | 0.106587744 | 85.6164% | 0/6 | +4.089% |
| `NULL_FREQ_OR_SCRAMBLED_319` | 2.084098512 | 0.102581311 | 85.5308% | 0/6 | +7.694% |
| `NULL_RAND_577` | 2.095250272 | 0.102717053 | 85.9589% | 0/6 | +7.572% |
| `NULL_FREQ_OR_SCRAMBLED_577` | 2.089445776 | 0.107110366 | 85.4452% | 0/6 | +3.619% |
| `NULL_RAND_1231` | 2.098438077 | 0.108876909 | 85.4452% | 0/6 | +2.029% |
| `NULL_FREQ_OR_SCRAMBLED_1231` | 2.089248073 | 0.108088475 | 85.5308% | 0/6 | +2.738% |
| `NULL_RAND_2459` | 2.093020058 | 0.109550986 | 85.1027% | 0/6 | +1.422% |
| `NULL_FREQ_OR_SCRAMBLED_2459` | 2.093790282 | 0.109012729 | 85.1027% | 0/6 | +1.907% |
| `NULL_RAND_4903` | 2.101045014 | 0.109405254 | 85.7877% | 0/6 | +1.554% |
| `NULL_FREQ_OR_SCRAMBLED_4903` | 2.098295694 | 0.110462582 | 85.4452% | 0/6 | +0.602% |

Random routing and Gaussian-input routing each use seeds 319, 577, 1231, 2459 and 4903. The Gaussian score uses independent normal inputs, fourth powers of positive responses and down-column norms. Magnitude routing uses the deterministic L2 row ranking once. All controls use 1,536 upgrades per MLP. The table below uses null minus candidate, so positive differences favor the candidate. For seeded controls the margin is the mean across five seeds and wins count seeds. For magnitude the margin is token-weighted and wins count the six paired blocks.

| Candidate | Null | ΔKL | Wins | Holm p | ΔNLL | Wins | Holm p |
|---|---|---:|---:|---:|---:|---:|---:|
| ML7B_TRACE_W4W6 | NULL_RAND | -0.00446447 | 0/5 | 1.000000 | -0.00843157 | 0/5 | 1.000000 |
| ML7B_TRACE_W4W6 | NULL_MAG | -0.00550093 | 0/6 | 1.000000 | -0.01573025 | 1/6 | 1.000000 |
| ML7B_TRACE_W4W6 | NULL_FREQ_OR_SCRAMBLED | -0.00444097 | 0/5 | 1.000000 | -0.01458037 | 0/5 | 1.000000 |
| ML7A_INPUT_GAUGE | NULL_RAND | -0.02197041 | 0/5 | 1.000000 | -0.01731386 | 0/5 | 1.000000 |
| ML7A_INPUT_GAUGE | NULL_MAG | -0.02300687 | 0/6 | 1.000000 | -0.02461255 | 2/6 | 1.000000 |
| ML7A_INPUT_GAUGE | NULL_FREQ_OR_SCRAMBLED | -0.02194691 | 0/5 | 1.000000 | -0.02346267 | 0/5 | 1.000000 |
| ML7AB_BRAID | NULL_RAND | -0.00583976 | 0/5 | 1.000000 | -0.00369064 | 1/5 | 1.000000 |
| ML7AB_BRAID | NULL_MAG | -0.00687622 | 2/6 | 1.000000 | -0.01098933 | 3/6 | 1.000000 |
| ML7AB_BRAID | NULL_FREQ_OR_SCRAMBLED | -0.00581626 | 0/5 | 1.000000 | -0.00983944 | 0/5 | 1.000000 |

One-sided exact sign tests drop ties. Holm adjusts the three controls separately per candidate and metric. The most favorable exact raw p with five non-tied seeds is 1/32 = 0.03125. For six independent blocks it is 1/64 = 0.015625. Neither can attain 0.01 under this test even before adjustment. Repeating deterministic masks would create pseudo-replicates. Selection of the best arm by observed KL is descriptive. The conclusion also follows from the point estimates alone. Every primary candidate lost to W4 and every matched control on pooled KL.

## Cycle 2 · projection restoration and inversion

**Obstruction.** Local activation-weighted row error does not order the live KL after the recurrent stack. In particular, KL(W4 with O restored) < KL(W4 with W_in restored).

| Arm | NLL | KL | Top-1 | Exact | KL reduction vs W4 |
|---|---:|---:|---:|---:|---:|
| `RESTORE_GDP_gate` | 2.098726760 | 0.121819533 | 85.0171% | — | -9.617% |
| `RESTORE_O` | 2.078580808 | 0.071158413 | 87.9281% | — | +35.969% |
| `RESTORE_QKV` | 2.118490497 | 0.088090829 | 87.2432% | — | +20.733% |
| `RESTORE_W_down` | 2.102255147 | 0.091534549 | 86.7295% | — | +17.634% |
| `RESTORE_W_in` | 2.078611707 | 0.083079267 | 86.9007% | — | +25.243% |

Each diagnostic restores one projection family to BF16 while holding the rest at W4. These leave-one-family-out effects include interactions and cannot be added. O groups GQA o_proj and GDP out_proj. QKV also spans both attention types. GDP_gate covers a, b and z. The largest improvement comes from O. The unchanged BF16 embedding, head and loop parameters contribute no direct quantization perturbation.

| Arm | NLL | KL | Top-1 | Exact | KL reduction vs W4 |
|---|---:|---:|---:|---:|---:|
| `C2_DIAG` | 2.148227826 | 0.084564920 | 85.5308% | 1/6 | +23.906% |
| `C2_PULLBACK` | 2.147454868 | 0.080493729 | 85.9589% | 2/6 | +27.569% |
| `C2_O` | 2.092064483 | 0.089165318 | 87.5856% | 1/6 | +19.766% |
| `C2_DIAG_O` | 2.136894589 | 0.078757155 | 86.3870% | 1/6 | +29.132% |

1. **C2_DIAG** minimizes Σᵢ Hᵢᵢ(wᵢ − qᵢ)² inside each weight group over 11 scale multipliers from 1.00 down to 0.70. H is proportional to the sum of squared calibration inputs at that projection, accumulated over recurrent visits. This changes the W4 scale without extra code bits. **C2_PULLBACK** also upgrades the original input rows using the same scale search at W6.
2. **C2_O** moves exactly 35,328 row upgrades of width 3,072 to the output projections. Global ranking uses estimated saved squared error Σᵢ Hᵢᵢ[(wᵢ − q4ᵢ)² − (wᵢ − q6ᵢ)²]. The 217,055,232 extra bits match ML-7B. **C2_DIAG_O** uses those same rows and applies the diagonal scale search throughout. The raw receipts preserve the layer counts and mask digests.
3. The restoration results informed this second step on the same held-out blocks. All Cycle 2 outcomes are exploratory. The original controls have the same incremental budget as the W6 arms, but do not isolate output-row selection or clipping. A fresh split and new matched controls would be needed to validate either intervention.

| Candidate | Null | ΔKL | Wins | Holm p | ΔNLL | Wins | Holm p |
|---|---|---:|---:|---:|---:|---:|---:|
| C2_DIAG | NULL_RAND | +0.02286267 | 5/5 | 0.093750 | -0.05110335 | 0/5 | 1.000000 |
| C2_DIAG | NULL_MAG | +0.02182622 | 5/6 | 0.109375 | -0.05840204 | 1/6 | 1.000000 |
| C2_DIAG | NULL_FREQ_OR_SCRAMBLED | +0.02288617 | 5/5 | 0.093750 | -0.05725216 | 0/5 | 1.000000 |
| C2_PULLBACK | NULL_RAND | +0.02693386 | 5/5 | 0.093750 | -0.05033040 | 0/5 | 1.000000 |
| C2_PULLBACK | NULL_MAG | +0.02589741 | 5/6 | 0.109375 | -0.05762908 | 0/6 | 1.000000 |
| C2_PULLBACK | NULL_FREQ_OR_SCRAMBLED | +0.02695736 | 5/5 | 0.093750 | -0.05647920 | 0/5 | 1.000000 |
| C2_O | NULL_RAND | +0.01826227 | 5/5 | 0.062500 | +0.00505999 | 5/5 | 0.093750 |
| C2_O | NULL_MAG | +0.01722582 | 6/6 | 0.046875 | -0.00223870 | 2/6 | 1.000000 |
| C2_O | NULL_FREQ_OR_SCRAMBLED | +0.01828577 | 5/5 | 0.062500 | -0.00108882 | 2/5 | 1.000000 |
| C2_DIAG_O | NULL_RAND | +0.02867043 | 5/5 | 0.062500 | -0.03977012 | 0/5 | 1.000000 |
| C2_DIAG_O | NULL_MAG | +0.02763398 | 6/6 | 0.046875 | -0.04706880 | 0/6 | 1.000000 |
| C2_DIAG_O | NULL_FREQ_OR_SCRAMBLED | +0.02869394 | 5/5 | 0.062500 | -0.04591892 | 0/5 | 1.000000 |

## Greedy accuracy and KG-D1C

The exact answer key is **43, 40, 3, 6, 96, 47**. Direct generation uses the checkpoint’s thinking-disabled chat format with an empty system message, argmax decoding, a 16-token limit, and EOS 2 or 11. Only a complete, whitespace-trimmed integer matching the key counts. All primary direct generations ended at EOS. The literal reference-match condition holds at 0/6. That floor prevents a useful preservation claim. No direct answer loop was observed.

| Arm | Direct answers in task order | Direct exact | Worked exact | Worked EOS |
|---|---|---:|---:|---:|
| BF16_REF | 35, 20, 2, 10, 26, 15 | 0/6 | 1/6 | 1/6 |
| W4_RTN | 39, 20, 2, 10, 25, -1 | 0/6 | 1/6 | 1/6 |
| ML7B_TRACE_W4W6 | 33, 20, 2, 10, 29, -1 | 0/6 | 0/6 | 0/6 |
| TRACE_0625 | 39, 20, 2, 10, 29, -1 | 0/6 | — | — |
| ML7A_INPUT_GAUGE | 39, 20, 2, 10, 35, -1 | 0/6 | 1/6 | 1/6 |
| ML7AB_BRAID | 33, 20, 2, 10, 35, 11 | 0/6 | 0/6 | 0/6 |
| KV_Q8 | 35, 20, 2, 10, 26, 15 | 0/6 | 1/6 | 1/6 |
| KV_Q4 | 35, 20, 2, 10, 26, 15 | 0/6 | 1/6 | 1/6 |
| C2_DIAG | 43, 20, 2, 10, 32, 15 | 1/6 | 1/6 | 1/6 |
| C2_PULLBACK | 43, 40, 2, 10, 32, 15 | 2/6 | 1/6 | 1/6 |
| C2_O | 43, 20, 2, 10, 26, -1 | 1/6 | — | — |
| C2_DIAG_O | 43, 20, 2, 10, 26, 15 | 1/6 | — | — |

After observing the floor, a separate prompt requested one brief calculation and a final line containing only the integer. This supplemental test uses the same questions, 48 tokens, EOS and strict final-line equality. The EOS column counts completed generations, so truncated calculations count as misses. Its results do not replace the original scores. Raw continuations and token IDs are in the JSON. A dash indicates an unrun comparison.

## Issue #12 · KG-D1D

| Arm | NLL | KL | Top-1 | Exact | KL reduction vs W4 |
|---|---:|---:|---:|---:|---:|
| `BF16_REF` | 2.086098508 | 0.000000000 | 100.0000% | 0/6 | — |
| `KV_Q8` | 2.085698377 | 0.000779839 | 98.8014% | 0/6 | — |
| `KV_Q4` | 2.084939006 | 0.004336187 | 97.5171% | 0/6 | — |

The BF16 arm is also KV_BF16. Only cached keys and values change in the other arms, using symmetric groups of 32 within each 128-wide head, including prefill. The experiment applies quantization on write and stores the reconstructed BF16 values. Across 23,424,000 valid prefill key elements per arm in 15 GQA visits, pooled key reconstruction error variance was 0.0001221032 at Q8 and 0.0390462275 at Q4, a **319.78×** ratio. Each error is measured against its own live pre-quantization key.

The 289× heuristic uses (255/15)². These symmetric caps imply (127/7)² ≈ 329.16. The measured variance amplification did not propagate proportionally. Q4 KL was 5.56× Q8, with a small absolute gap and identical direct answers. NLL decreased slightly. This short-context test cannot establish dramatic accuracy collapse or exact behavior of a packed q4_0 backend.

## Gemma 4 E2B · ML-7D

**NULL for the claimed benefit.** The cached official 8960 × 1536 projection had RMS 0.034298409. On 1191 scored positions from the same six blocks, its output after the model’s dimension scale had RMS 0.110861473. The actual learned RMSNorm produced RMS 1.363646984 at ε = 1e−6 and 1.363730431 at ε = 0, ratio **0.99993881**. A 64× weight multiplier reduces the effective epsilon by 4,096 and brought the observed ratio to 1.0000000. BF16 NLL moved from 4.071192349 to 4.075516271, KL was 0.001610952 and top-1 agreement was 98.3207%. The effect was measurable and slightly adverse.

The concept check took 5.59 seconds inside the guarded process. It used the installed Transformers Gemma 4 text implementation, the tied head with logit softcap, and official safetensors only. The loader verified and dropped exactly the 60 redundant K/V tensors for the 20 shared-KV layers before a strict state load. No remote model code or third-party adaptation was loaded.

## Cycle 3 · reproducibility

Run `bash reproduce.sh` from a copy of this directory on the specified local host. It enforces offline mode, the K-06 guard and the isolated GPU interpreter, and regenerates raw and merged receipts. `verify.py` checks the CPU core in all three requested modes. The Dory snapshot is `d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be` and the Gemma snapshot is `4adf15748de9e1a0097b6274cee9c15836c41c37`. The GPU was NVIDIA GeForce RTX 3080 Laptop GPU, with PyTorch 2.15.0+cu132. Streaming keeps the recurrent layers resident and transfers the outer layers on demand. Dory scores 96 positions per logit chunk and Gemma scores 48. The largest FP32 logit chunk is 48 MiB.

R4 passed 3/3 with zero bare asserts and empty stderr. The CPU tests cover FP64 identity, BF16 inverse, diagonal commutation, signed W4/W6 rounding, zero groups and Holm math. The GPU build separately emitted a C header macro redefinition warning while compiling Triton’s driver. Early development runs caught a CPU index placement error and redundant Gemma KV keys. Completed receipts below are from corrected runs.

| Run | Allocated peak GiB | Reserved peak GiB | Exit bytes |
|---|---:|---:|---:|
| cycle1 | 5.421614 | 5.626953 | 0 |
| cycle2 | 4.613020 | 4.845703 | 0 |
| output_run | 4.611133 | 4.824219 | 0 |
| gemma | 4.458295 | 4.468750 | 0 |
| supplement | 5.421614 | 5.685547 | 0 |

All completed GPU processes reported zero live allocated bytes after cache release. The final guarded nvidia-smi reading was 2 MiB of 8,192. Peak figures are PyTorch allocator counters, not a continuous board-wide sample.

`results_door1_ml7.json` contains the per-block scores, generated tokens, seed-level comparisons, raw GPU measurements and terminal checks. `source_history.json` encodes the earlier script revisions as reverse line edits against the final file. The collector reconstructs them in memory and checks their SHA-256 values against the original receipts. `SHA256SUMS` covers the deliverables and raw receipts.
