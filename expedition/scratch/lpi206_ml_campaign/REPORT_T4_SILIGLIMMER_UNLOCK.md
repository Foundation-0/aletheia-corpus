# Muse Glimmer 1.5 · local evaluation branch

Commit `0d6029718b6311250304dd57a7a9b955a98b0539` on `feat/dyadic-pcwsc-schur-cathedral` in `siliglimmer_repo`. Clean worktree. No push, cloud job, publication, Claude or Neon use. Spend $0.00. The active suite is green. Two historical integrity checks remain blocked even with restored fixtures. No release decision is supported yet.

## Weight accounting

Use the frozen `prereg_muse_glimmer_15_m1max.json` total of 193,846,362,112 bits over 29,776,626,688 parameters. This gives 24,230,795,264 bytes or 189303088/29078737 = 6.51001754305904 bpw. The handoff table's 24,230,796,965 bytes is 1,701 bytes higher. The exact preregistered bits take precedence. The earlier empty-model check matched all 1,436 tensor names and the parameter count. The evaluator checks both again on load.

| Candidate stream | Parameters or units | Bytes |
|---|---:|---:|
| Four-bit codes | 25,754,140,672 | 12,877,070,336 |
| Five-bit codes including fifth plane | 3,770,155,008 | 2,356,346,880 |
| BF16 passthrough | 252,331,008 | 504,662,016 |
| BF16 scales per 64 coded values | 461,317,120 | 922,634,240 |
| Four-bit input exponents shared across rows | 2,635,776 | 1,317,888 |
| **Total** | **29,776,626,688 parameters** | **16,662,031,360** |

133,296,250,880 bits / 29,776,626,688 = **4.476539679147688 bpw**. Savings of 7,568,763,904 bytes leave 87,321,152 bytes under 4.50 bpw. This is a raw stream calculation. Headers, padding, runtime caches and the separate draft model are excluded. Evaluation unpacks into BF16 and discards the streams. No deployable checkpoint or inference memory saving has been measured.

## Dyadic-PC-WSC-Schur and Two-Gate Cathedral

The two-gate hypothesis motivates extra capacity near entry and exit. Muse-specific sensitivity remains unmeasured. Zero-based layers 0, 1, 50 and 51 use five bits for attention q/o/gate and MLP up/down/gate, with four bits for those six projections in layers 2–49. Embeddings and LM head use static four-bit groups. Vision attention and feed-forward matrices use static five-bit groups. K/V in the language stack, norms, vision bridge and remaining tensors stay BF16. This experimental allocation leaves the frozen baseline intact.

For row-oriented tokens use D = diag(2^k), k in [-4,4]. Replace W by WD and X by XD⁻¹, preserving XWᵀ. Reject subnormals, infinities, NaNs, out-of-range exponents and bitwise inverse failures. Zero drift applies to this pre-pack operation. The seeded BF16 fixture gave maximum absolute product difference 0 with double accumulation. Low-bit coding remains lossy.

Within each 64-channel group form H = XᵀX/n and add 0.15 mean(diag H) I before scaling. Search identity plus 27 three-bin offsets using calibration loss only. Round two columns at a time, then add e (Htt⁻¹ Htb)ᵀ to the remaining weights for residual e = w_b − q_b Δ_b. The solve minimizes the continuous tail quadratic. Discrete descent is fixture-tested. Refit positive BF16 scales only on strict improvement. Reject an all-identity gauge. Score reconstructed BF16 weights across full held-out linears, including cross-group terms. Require finite nonnegative errors and dyadic loss ≤ both identity PC and searched continuous smoothing. Log ordinary smoothing too.

## DFlash and OCR

The original shell fixes draft maximum at 15. The server confirms it. On the 128-token C11 ring-buffer request the messages hash identically, with 10.7395635543 versus 15.5751988383 tokens/s, **1.450263668494034×**. Only 92 of 494 proposed tokens were accepted. The 402 rejections identify wasted proposals. One pair cannot separate the cost of excess drafting from verification or prove an optimal cap. The 1.8× goal needs 19.3312 tokens/s at that baseline.

Run `bash scripts/run_baseline.sh --sweep sweep-results` on a compatible llama-server host with the three official GGUF files and a fresh output directory. Sweep plain, 15, 8, 6 and 4 using fresh servers, confirmed caps, cache disabled, one warmup and three measured decodes per arm. Reject malformed counters, incomplete lengths, any message mismatch and best median ratio below 1.8. The original default remains 15 until measured. Synthetic tests reject a single fast outlier and accept a qualifying median. No live sweep ran.

The original 64-token truncated vision receipt fails grading. The new prompt requests only the code, preserving leading zeros and hyphens. Cases in order are `MG15-7429`, `135802`, `690427`, `881034`, `276190`, `114758`, `43-907`, `32-608`, `70-315`, `090247`, `000841`, `586302`. First is the held image, followed by eleven 5×7 bitmap fixtures enlarged tenfold with varied margins and inverted polarity at indices 4, 8, 11. Greedy, low reasoning effort, seed 20261220, 512 new tokens. Require one complete assistant final answer, exact case and whitespace, no tools or truncation. All twelve PNGs are distinct and oracle grading passed 12/12. Live OCR remains unmeasured.

## CPU verification and audit

Used `CUDA_VISIBLE_DEVICES=""` and `$HOME/.venvs/aletheia-gpu/bin/python3` with `-m unittest discover -s tests -v`. Ran the 11 standalone test scripts in each of the two update snapshots separately with the corresponding plan digest where required. Held-out Python snippets are corpus data.

| Mode | Active pass / fail | Archived as stored | Archived with fixtures |
|---|---:|---:|---:|
| A · -I -B | 12 / 0 | 8 / 14 | 20 / 2 |
| B · -I -O -B | 12 / 0 | 8 / 14 | 20 / 2 |
| C · -I -B -W error | 12 / 0 | 8 / 14 | 20 / 2 |

Direct snapshots lack calibration and held-out files, tokenizer or preregistration inputs and receipts. Replaying with the existing separate `t4_checks` fixture trees restored 12 passes per mode. Both remaining failures are in `test_prepare_plan_integrity.py`. Current-worktree pins 123,241 bytes for verify_exact_scaling_arm_selection.py but contains 128,723. R3 pins a redacted Python 3.12 purelib and the original mlx_vlm installation. The requested interpreter differs. Reproduction needs the original pinned script, unredacted environment and matching dependency files. No test, archive or pin was relaxed.

Logs and exit codes are in adjacent `r4/`. The three JSON metric files have identical SHA-256 `313c05742dd33441a3cd3b2f6932bacb06a9a3f9f6f128127aa013e68d300392`. Synthetic held losses were 0 dyadic, 78.375 PC, 0 smoothing and 0 searched smoothing. Metric parity covers the CPU fixtures and replayed receipts. Both shell scripts passed syntax checks. Full staged contents of ten files passed path, credential-pattern, internal-ID, TODO and weight-extension scans, Python AST assert checks and git whitespace checks. WEIGHTS=0. The reference digest now distinguishes the sanitized local copy from upstream.

## H200 evaluation only

From the repository root, omit --submit for the verified CLI dry run. The following paid command is reserved for later authorization.

```bash
bash scripts/h200.sh 0d6029718b6311250304dd57a7a9b955a98b0539 --submit
```

The launcher checks HEAD, archives only pinned inputs, passes HF_TOKEN as a secret and accepts only the $5/hour single H200 price. Use read access to the upstream model. [HF Jobs pricing](https://huggingface.co/docs/hub/jobs-pricing) and the CLI agree. One attempt × 90 minutes = $7.50 scheduled compute, $0.50 below budget. The inner timeout is 85 minutes plus 15 seconds to kill. Allow up to 90 minutes plus queue time for a result or timeout. Completion time is unbenchmarked. This is a time-based limit, without an independent billing cutoff. No retry or paid storage requested.

Model meta-models/Muse-Glimmer-1.5-30B at 4bc2b4050e6e7ea0d989131dbe55d7eb5b1a72aa. Verify tokenizer, config and index hashes. WikiText revision b08601e04326c79dfdd32d625aee71d232d685c3 supplies 16,384 validation and 16,384 test tokens in 512-token chunks. Deduplicate normalized documents and reject shared 32-token runs. Capture 208 BF16 taps and frozen logits, pilot layers 0 and 3, enforce per-matrix checks, exact payload, mean forward KL in [-1e-6, 0.07] and 12/12 OCR. NVML samples every 100 ms, records device, driver, power limit, monotonic times, mW, integrated joules and peak allocation. Require successful telemetry and terminal evaluation pass. This job does not run llama-server or export weights.

## SOP-13 publication checklist

Proposed target `ahrazzle/SiliGlimmer-1.5-30B-Dyadic-Q4Q5`.

- [ ] Verify upstream redistribution rights, license inheritance, required attribution and notices. Check provenance, the closest prior public anchor and comparative held-out results. Resolve outstanding gates before release.
- [ ] Implement and verify a compatible persistent export and loader. Stage under `$HOME/hf-releases/SiliGlimmer-1.5-30B-Dyadic-Q4Q5` with root config.json, generation config, tokenizer, processor, licensed weights, LICENSE, NOTICE_UPSTREAM_LICENSE.txt and signed verification receipt. Verify packed round-trip, zero syndrome errors where applicable, byte counts and fresh-load quality.
- [ ] Use the research card template, valid YAML, full-repository download example, exact hashes, limitations and measured power scope. Apply apros before final checksums. Synchronize receipt hashes and SHA256SUMS, including config. Remove caches, secrets, paths and internal IDs.
- [ ] Confirm ahrazzle identity. Run the aletheia-hf-publish helper with --dry-run and the flagship collection ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008. Publish only after separate authorization and all gates pass.
- [ ] Verify public visibility, live config and config.json, trackDownloads=true, collection, card and downloaded hashes. Record URL, revision, artifact hashes and collection in the ledger.

## PR draft

**Title** Add a 4.477 bpw Muse Glimmer evaluation path with dyadic Schur quantization

**Body**

This adds a mixed four- and five-bit research codec for Muse Glimmer 1.5. The proposed raw payload is 16,662,031,360 bytes across 29,776,626,688 parameters. The evaluator checks held-out errors against two controls, forward KL against BF16, and exact answers on twelve OCR cases.

The DFlash sweep compares four draft limits with plain decoding and requires identical greedy messages and a median speedup of at least 1.8×. The existing receipt measures 1.4503×. Live speed, OCR accuracy and model quality still need hardware validation.

All twelve active CPU tests pass in isolated, optimized and warnings-as-errors runs. Archived snapshots lack inputs. With fixtures restored, 20 of 22 archived checks pass and two historical provenance checks remain unresolved. The H200 launcher passed CLI dry run only. No weights are included.
