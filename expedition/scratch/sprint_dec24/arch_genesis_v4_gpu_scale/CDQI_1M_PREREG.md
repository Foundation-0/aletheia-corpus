# Arch-Genesis v4 (CDQI) at one million parameters

Frozen protocol v1 for a single RTX 3080. The primary question is whether compact wires and event-based memory retain extrapolation accuracy at this scale while passing the arithmetic, quantization and sparse checks. Carbon measurements are prior observations. This registration contains no GPU results.

## Design and accounting

Every arm has 5 pre-norm blocks, width 128, 4 heads of 32, a 76-token embedding and an untied 32-class readout. Every feed-forward layer uses SiLU-gated multiplication (SwiGLU). Counts include every trainable tensor. No frozen ballast, dummy vocabulary rows, side inputs, pretrained weights, Peel2, prescaling repair, QAT or post-hoc tuning.

| Arm in seed 370 order | Parameters | FFN width | Mixer |
|---|---:|---:|---|
| Llama-RoPE | 963,072 | 323 | Full causal MHA, base 10,000 |
| ALiBi | 963,072 | 323 | Full causal MHA, slopes 1/4, 1/16, 1/64, 1/256 |
| Qwen4-Mini HD variant | 963,616 | 320 | Conv4 residual, learned decay, beta in (0,2), post-write Householder-Delta and per-head RMSNorm at blocks 0,1,2,4. Block 3 uses RoPE MHA |
| CDQI | 963,230 | 320 | Delay-Simplex, capped pre-write HD and CSOT in each block |
| CDQI without CSOT | 963,210 | 320 | Remove only the occlusion parameters and summand |
| CDQI without delay | 962,990 | 320 | Remove delay logits and use the exact lag-0 identity |

The Qwen arm is a dense HD hybrid modeled on Stage-3. It has a real KV archive for WD-CSD and does not claim identity with the Stage-3 MoE. The largest primary spread is 544 / 963,072 = 0.05649%. The two controls train independently from identical shared CDQI tensors. All six must meet max/min − 1 ≤ 0.001. No inactive control parameters count toward parity.

CDQI follows the carbon executable. CB64 has gain 2 tanh(raw) starting at √2, unit shrinkage and radius 16. DERF relaxation is 0.05 + 0.90 sigmoid(raw), raw initialized to −1.1. Each q/k/v tap distribution starts from logits (2,0,0,0) on lags 0,1,2,4. There is no induction-specific initialization. Unit-ball q/k use epsilon 1/8. HD uses decay 63/64, triangular WY with C=16 and a Frobenius cap at chunk boundaries, as in the carbon implementation. This does not imply a within-chunk state bound. The recurrent read and values each have norm ≤ √32. The sink mixes them convexly. CSOT charges only j < r < t with threshold 1/2 and squared positive part. The same log-cardinality factor with reference 128 multiplies dot, occlusion and sink. The six-scale lag term is separate. Initial raw temperature −4 keeps softmax warm at depth.

## Matched training and held-out endpoints

- Seeds 370 and 371 use forward and reversed table order. One uninterrupted run per seed and arm. No early stopping, checkpoint selection or averaging away a failed seed. Compare equal data and updates. FLOPs and elapsed time can differ.
- Each arm sees the identical indexed stream of 1,536 batches of 16 × 128 tokens, four examples per task per batch. Fused AdamW uses betas (0.9,0.95), matrix decay 0.1, vector/scalar decay 0 and global gradient clip 1. Peak LR 0.0025 after 64 linear warmup steps, cosine decay to 10%. FP32 master weights, BF16 autocast, FP32 scores and WY, deterministic algorithms and TF32 disabled. Sqrt-Token CE divides each row's summed supervised CE by √n then divides the batch sum by Σ√n. All zero-target rows fail.
- Train only at 128. Evaluate final weights in FP32 at 128, 512, 1,024 and 2,048 on 64 independent rows per task per length, using the same draws across arms and PTQ modes. No OOD gradient, calibration or model selection. Only the raw tokens enter the model. Hold the number of bindings fixed while increasing intervening distance.
- Recall has 16 key–delimiter–value triples and four queries. Induction has 16 adjacent key–value pairs and six repeated-key queries. Overwrite has three shuffled rounds over the same 16 keys with changed values and four latest-write queries. State tracking applies random cycle, inverse cycle, swap or identity to a uniform four-state register and supervises eight checkpoints. Targets are never appended as query answers.
- Report token accuracy per task and the unweighted mean of those four accuracies. Use a fixed one-row cyclic derangement of the labels within each seed, length and task as a matched null. Regenerate labels from the protocol for independent replay of saved predictions.
- Training data SHA-256 for 370 is `e4e4fd5837d15024c4c948e771aba1b9b9d4247bf672256c7ead6713606e1de7`. For 371 it is `1bf528e28b15f5723ac26f8aff1288d44830d940f7e3dfbe9dc878da60ab7427`. LR SHA-256 is `c1f7db21f3c69c6ad4a5a0bcffd175615d6f04a9b21ca9d8ed89f1d826c6a4ac`.

## Hardware battery on each trained primary arm

1. **ANE Q15.16.** Check all 1,280 rows of all five down_proj and five out_proj matrices per model. Treat the stored binary weights as exact rationals. Use exact integer or rational comparisons for every product and partial-sum envelope, with one half ULP of round-to-nearest-away drift per term. For fan-in K require both Σ|wᵢ|Aᵢ + K/2¹⁷ < 32,768 and max |wᵢ|Aᵢ + 1/2¹⁷ < 32,768 for the L1 proof. The L2 proof requires R² Σ(wᵢgᵢ)² < (32,768 − K/2¹⁷)². Report rational maxima, failure counts, intersection and per-layer transcript hashes.
2. **Actual input domains.** RMSNorm feeding a linear row v gives squared support D Σ(vᵢγᵢ)². Propagate these bounds through the gate and up rows via |SiLU(a)b| ≤ |ab| and through attention by convexity per coordinate. Sum squared supports for R². Use upward rational roots for A. HD head RMS gains repeat per head, R²=D. For CDQI use A=16, R²=4K for CB64 and A=√32 rounded up, R²=128 for the mixer. Gains are unity in the L2 test wherever already absorbed into the support. These are mathematical wire and accumulator guarantees under the stated domains. No physical ANE run is implied.
3. **Overflow hypothesis.** Separately inject a vector of norm 54.5√128 after FFN pre-norm, aligned to the normalized sum of the gate and up rows maximizing their norm product times downstream peak weight. Replay natural-order Q15.16 rounding exactly. Test whether each baseline actually overflows under this stress. Record counterexamples either way. An uncertified bound alone cannot establish observed overflow.
4. **Native PTQ stress.** Clone final weights for each numerical encode/decode experiment. W4-H64 rotates groups of 64 by normalized Walsh-Hadamard, rounds to signed −7…7 with absmax/7 scale, and rotates back. IH-4 uses Dory TFP6 beam 4, packed coarse/fine bytes and FP16 group RMS. W4A4 adds W4-H64 to every linear input. Cover all linear weights and embedding rows. Zero-pad the 323-wide tail only during transforms. Norms, scalar gates, depthwise temporal coefficients and recurrent state stay floating. Record OOD drop in percentage points and SQNR = 10 log10(Σdense²/Σerror²) over supervised logits. No claim of native int4 kernel throughput.
5. **WD-CSD v6.** One fresh overwrite decode query after each 1,024, 2,048 and 4,096 token prefill. Sort by stale bias bucket and first key coordinate, group by 16. Use directed INT8 boxes, midpoint ball/box minimum, maximum additive bias, guarded FP64 upper bounds and a real pivot plus recurrent sink or causal self token. Exclude only below anchor − 6.5. Independently replay every scaled dot and bias as exact dyadic integers outside timing. Check every upper, lower, keep mask and dropped maximum. Softmax after pruning is approximate. Compare full-model logits and argmax. Time actual screened gathers versus dense cached decode with CUDA events, one warmup each and five alternating pairs. Report index setup separately and median dense/sparse latency ratio. This measures a fixed-position single-token read, excluding cache maintenance, prefill and verification. Report slowdowns unchanged. Claim speedup only for ratios above 1.
6. **Telemetry.** Require NVML v2 memory and live board power on the same GPU UUID. Sample at nominal 50 Hz plus synchronized boundaries, reject gaps ≥1 s and invalid samples. Trapezoidal integration yields `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j` and `energy_wh_run`. Per-arm training denominators are 3,145,728 input tokens. Whole-run energy includes evaluations and controls and is normalized by 12 times that count. No idle subtraction. Physical peaks are sampled and allocator peaks are high-water marks.

## Decision rule

A PASS requires **every** condition on **each** seed. A valid failed hypothesis is KILL. Missing or inconsistent evidence, malformed telemetry and failed launch checks invalidate the run. A failed secondary baseline-overflow or speedup prediction must be reported independently of the primary verdict.

| Gate | Required evidence |
|---|---|
| Integrity | Exact arm, control, parameter, seed and update ledger, stream hashes, finite values, G1–G6 and guard success |
| Causality | Maximum prefix-logit difference exactly 0.0 in FP64 and BF16 under suffix perturbations, including 256/257 and 512/513/514 in BF16, plus trained CUDA autocast |
| Fit and nulls | Every primary reaches ≥50% macro at 128. Every dense shuffled task stays ≤10% or ≤35% for four-state tracking |
| Extrapolation | CDQI ≥10 pp over the best of the three baselines separately at both 8× and 16× |
| Mechanisms | At each of 8× and 16×, strict overwrite gain over no-CSOT and strict induction gain over no-delay |
| Arithmetic | CDQI zero L1 failures, zero L2 failures and zero stress overflows without repair |
| Quantization | CDQI W4-H64 drop <2 pp and <2% relative at both 8× and 16×. IH-4 and W4A4 require complete finite measurements |
| Sparse | All arms and lengths have zero violations, matching argmax and logit L∞ ≤0.5. CDQI must prune at least one cluster at each length |
| Resources | NVML peak <5,632 MiB, allocator reserve ≤4,608 MiB, zero allocated and <50 MiB reserved after each teardown, physical usage <50 MiB after process exit |

## Launch interlock

Run `./verify_cpu.sh` first. G1 independently recovers source lags and state labels. G2 checks all gradients and attention heads at initialization. Normalized mean entropy must reach 0.55 (0.35 for local ALiBi) and mean peak probability must stay below 0.55. G3 requires the exact registry, manifest and live bytes. G5 checks causal prefixes. G6 checks WY against sequential FP64, positional precision and active pruning. CPU testing exercises G4 with an ephemeral unrelated key and fictional digest only.

G4 requires a separately trusted auditor Ed25519 public PEM at `~/.config/aletheia/cdqi_1m_auditor.pem`. The auditor supplies a plain text report and detached raw 64-byte Ed25519 signature at the same path plus `.sig`. Both must postdate all sealed files. Sign these four UTF-8 lines including the final LF, replacing the placeholder with the lowercase digest of the entire SHA256SUMS file.

```text
CDQI-1M-v1
BLINDED: YES
VERDICT: PASS
SHA256SUMS: <digest>
```

Require an explicitly released GPU 0, the pinned repository host_resource_guard.py with heavy pool, idle check and 12 GiB free host RAM. Enforce TRITON_DEFAULT_FP_FUSION=1, FLA_TILELANG=0, WEIGHTS=0 and no bytecode. Finalization requires a new output path, matching run ID and a successful guarded process followed by the post-exit reading. The findings file records the manifest digest separately to avoid a hash cycle.

## G3 SHA-256 registry

```
bb016321ae88a31c6ec83ec3ad7a7575cea5b8c1b462e60adfcd1c416b4e4730  cdqi_1m_eval_hardware.py
eedbbe1f0f04aff8a964ad5cd0d8e0a95e91b3115fb788e6e6b552314fbf30bb  cdqi_1m_models.py
3978976131a59464251b23767378bedcbe1b3e07834141566952fd2a4dc17cf2  cdqi_1m_protocol.py
8beba3564ff2772a62cdae4d18cf68169d322584ea21149b8f2d36bb53e342bb  cdqi_1m_sparse.py
c683b1784192443342ddefd50a4c674abfddec17c741615bc2a2d19c43a7ba85  cdqi_1m_telemetry.py
fe3e776207ae5bf99c3fc7c98b8ebc4f0b05ba84a0bf9bb79d704410f194660f  cdqi_ih4.py
50d7554b8548a4f030bd985e26226e135b9de6a5bb592dc18f5c0427b38bf82b  pre_audit_cdqi_1m.py
a595df41c152491591628dae659b506f13174580b7a36f609b26e3b664b7383b  run_cdqi_1m_gpu.sh
ec47d85b1b80d9f41372889aa0be52094803d5748e2ee62f8c728a56c320fa22  test_cdqi_1m_cpu.py
7d2374cc9be1e8c230d94880a9bda581456dfbb70fd40383ff1beaf8aca0a632  train_falsify_cdqi_1m.py
3a11ddda606c6bf229a01689620fe084d514dd3db82f7174455c1907c7a16300  validate_cdqi_1m.py
508ccc43c20639e0825f730c8c05793c9760840fed7bac6391b2f4fb65d77c29  verify_cpu.sh
```
