# Muse Glimmer 1.5 pre-publish audit

**Decision: HOLD — not publish-ready.** Audit of private staging revision `35b3c01f607615b1d1901783a6c9979adffbacc2`, 2026-12-20 UTC. No repo was created, made public or uploaded to. The card is a review draft; its loading example is code-reviewed against the pinned loader but has not been independently executed. Source data are run receipts, not an independent experimental replication.

## Blocking gates and scope

1. The 28,129,897-byte `tokenizer.json` was intentionally not downloaded to preserve the requested <5 MB local receipt folder. It is text and has not been scanned for leaks. Thus a complete zero-leak finding across every release text file is **unverified**, regardless of clean scans of the other files. Broader secret discovery and unknown private phrases cannot be proven absent by a regex scan. The download constraint also prevents full local `sha256sum -c` and independent cold reload.
2. The pinned README is a short private evaluation card with a staging download target, not the finished research card. The candidate must be approved and installed as `README.md`; recompute checksum and receipt hashes together. The unchanged staging hashes cannot cover the candidate. Candidate claims need review, particularly licence/policy and hardware-specific execution.
3. The exact canonical publishing helper needs a complete staged directory under `$HOME/hf-releases`, verifies all SHA-256 values locally and creates a **public** repository. Under the present zero-local-weight constraint there is no complete local directory and no valid one-step release today. A separate authorised approach satisfying both the helper and the no-local-weights constraint is not established. The `--dry-run` on an incomplete directory is not a valid substitute.
4. The helper's post-upload checks, collection registration and ledger updates necessarily remain pending. PI approval alone does not resolve these technical gates or override the zero-weight instruction.

## Identity and integrity

`hf auth whoami` returned `ahrazzle`; pinned revision is private (`private=True`). The upstream public revision is `4bc2b4050e6e7ea0d989131dbe55d7eb5b1a72aa`. HfApi `model_info(..., files_metadata=True)` reports 38 files, including 17 shards totalling **16,722,437,408 bytes** and one 28,129,897-byte tokenizer LFS object. All 18 LFS SHA-256 values match `SHA256SUMS`; all 17 shard values also match `cathedral_manifest.json` and the receipt. This compares server metadata to manifests; no shard bytes were retrieved or independently hashed. Every available local file with a checksum matched. `SHA256SUMS` covers every remote file except itself and `.gitattributes`; it covers both receipts, manifest, config, loader, policy, tokenizer and weights. `receipt.json` and `verification.json` are byte-identical. `file_sha256` covers the payload and manifest but intentionally excludes the two identical receipts and `SHA256SUMS` to avoid circular hashes; `SHA256SUMS` covers those receipts but is not outer-sealed in them. `config.json` parses, with `model_type=muse_glimmer` and a nonempty architecture list. Hub download tracking cannot be verified for an unpublished target.

The completed job log is `glimmer_run4_receipts/h200_run4_full.log` (954 lines, 216,862 bytes); Job status was COMPLETED. This is the CLI's full currently available log, not an independent guarantee of provider-side log retention. The directory contains no `.safetensors` files; the tokenizer JSON is the sole omitted non-weight remote file because it would exceed the size limit.

## Receipt-backed measurements

| Arm | Total | Mean | Wins | Reduction in total | Worst ratio |
|---|---:|---:|---:|---:|---:|
| Dyadic | 5365.22038669046 | 17.19621918811045 | — | — | — |
| PC | 6996.562108202372 | 22.42487855193068 | 312/312 | 23.31633303% | 0.941682409819184 |
| SQ | 6872.633414402138 | 22.027671200006854 | 312/312 | 21.93355788% | 0.9913876354108303 |
| Searched SQ | 6419.394064188469 | 20.574980974963044 | 312/312 | 16.42170066% | 0.9906683974707927 |

The 312 wins were independently recomputed from the 312 receipt entries. Largest ratio matrices: PC `model.language_model.layers.5.mlp.down_proj.weight`; SQ and searched SQ `model.language_model.layers.0.mlp.up_proj.weight`. Error reductions compare sums, not percentages averaged across matrices. Gauge counts recomputed: 241,382/2,635,776 slots (9.157910232128982%), 246/312 projections, 52/52 active layers. Payload and parameter counts: 25,273,630,720 at 4 bits, 4,250,664,960 at 5 bits, 252,331,008 at 16 bits, 29,776,626,688 total; packed payload 16,722,095,104 bytes, 4.492676831184243 bpw. Five-bit language layers are 0, 1, 2, 50, 51; non-language/static tensors also follow the actual codec policy, so allocation is not just the named layers.

`reload_exact=true` reports matching SHA-256 fingerprints of reconstructed model parameters before/after reload, not an independent audit or identity to original BF16. Mean forward KL `0.05376765214290248` nats/token on 16,384 held tokens. Peak `torch.cuda.max_memory_allocated()` was 80,366,088,704 bytes; it is allocated-memory peak, not total board VRAM or a minimum requirement. BF16 and quantised `11/12`; `paired_identical=12`, `bf16_correct_retained=11`, `case0_exact_bf16=true`, `case0_exact_quant=true`.

| Case | Expected | BF16 | Quantised | Both exact | Paired identical |
|---:|---|---|---|---|---|
| 0 | MG15-7429 | MG15-7429 | MG15-7429 | true | true |
| 1 | 135802 | 135802 | 135802 | true | true |
| 2 | 690427 | 690427 | 690427 | true | true |
| 3 | 881034 | 881034 | 881034 | true | true |
| 4 | 276190 | 276190 | 276190 | true | true |
| 5 | 114758 | 114758 | 114758 | true | true |
| 6 | 43-907 | 43-987 | 43-987 | false | true |
| 7 | 32-608 | 32-608 | 32-608 | true | true |
| 8 | 70-315 | 70-315 | 70-315 | true | true |
| 9 | 090247 | 090247 | 090247 | true | true |
| 10 | 000841 | 000841 | 000841 | true | true |
| 11 | 586302 | 586302 | 586302 | true | true |

Telemetry: GPU `NVIDIA H200`, driver `580.196.11`, `samples=84463`, `sample_hz=124.54288007132308`, `nvml_avg_power_w=446.0756646808697`, `energy_j_per_tok=18.46422349741497`, `energy_tok_per_j=0.0541587898424216`, `energy_wh_run=84.03273271712413`, `joules_zoh=302517.8377816469`, `gpu_temp_c=68`, `throttle_mask=4`, `unknown_bits=0`, power limit 700000 mW, status `UNCONTROLLED_H200_NOT_CLAIMED`. Measured average exceeds 100 Hz; target was 125 Hz, so do not misstate exactly 100 Hz. Scope includes capture, cold reload, KL and OCR divided by held tokens, not generated-token energy. This is not a controlled efficiency claim. The mandated disclaimer appears verbatim in the candidate.

## Licence, provenance, loader and hygiene

The [upstream card](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B) declares `apache-2.0`, credits Meta Superintelligence Labs, and invokes the [usage policy](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B/blob/main/USAGE_POLICY.md). Upstream has `LICENSE` and `USAGE_POLICY.md`, no separate `NOTICE` file. Staging has byte-identical Git blobs for both upstream files and a nonempty `NOTICE_UPSTREAM_LICENSE.txt`, identifying the base revision and quantisation. Apache-2.0 section 4 calls for licence delivery, prominent modification notices, preservation of applicable attribution notices, and reproduction of a NOTICE where one exists. No additional upstream NOTICE file was found. Policy says the model is not intended for under-18 users and lists prohibited uses; the candidate links the complete policy, not an exhaustive paraphrase. Legal interpretation and redistribution permissions need PI review, including any terms outside the inspected model repo.

The public [research PR](https://github.com/Moissanite-Labs/siliglimmer/pull/1) head was `7d1bfe96fc1a547aec9ddc2bf3c1b03d97c1b0f7`, matching the job and receipt source commit; it is open and its 4.477 bpw proposal differs from the actual run's 4.492676831184243 payload. The PR's pinned `scripts/load_cathedral.py` and the staging loader have the identical SHA-256 `397c2c5305d36610f656ddb0f1000e7fd04fa2375ca0ce658e5e103384b213fd`. The loader `load(directory, device="cuda")` constructs a model from local config, restores packed tensors and returns `(model, processor)`; the candidate quickstart is adapted from the staging README and targets the future repo. Its Python syntax parses; no independent run or download of weights was performed, so generation, dependencies and downstream hardware compatibility remain **unverified here**. The job log reports the exact reload, KL and OCR run on H200.

A pattern scan was applied to each downloaded remote text/JSON/code file for listed internal IDs, `/home/`, common credential patterns, and the literal `HOLD_PRIVATE_TOS`: zero matches in scanned release files. `tokenizer.json` not scanned. The local log and auxiliary audit material are not intended for release; re-scan the final release tree using the actual helper and an appropriately broad secrets scanner. The private-string check covers the literal marker only, not undisclosed strings. No separate upstream `NOTICE` is missing; staging already contains licence, policy and upstream notice. The missing publication asset is the approved polished `README.md`, with synchronized manifests after any changes.

The downloaded 20 remote non-weight files, candidate card, upstream card and job log each had zero hits against the enumerated ID, host path, common credential, literal private-marker and helper vendor patterns. These are bounded pattern scans, not a proof of absence. The `power.jsonl` line count equals the recorded 84,463 samples. Candidate YAML parses and its Python example passes syntax parsing. The receipt folder held 4,322,101 bytes before the last small wording edit, with zero `.safetensors`; check the final size again before handoff. The current staging head was rechecked and remains the pinned commit with `private=True`.

The current staging README names the staging repository, so the helper's target-specific download gate would reject it for the intended public target. No actual helper dry-run was performed: its root-directory and full-weight requirements cannot be met within the authorised scope. The ancestry-first catalogue/head-to-head prior family anchor gate, full source and dependency provenance, final live Hub download tracking, live post-upload verification, collection selection, and release-ledger update are unverified or pending. No claim of complete SOP compliance is made.

## Required remaining sequence

Resolve the zero-local-weights versus helper requirement with the PI before selecting an execution environment; do not place weight files in `expedition/`. Finish a complete tokenizer and secret/ID scan, verify the exact final artifact and all checksums, approve the candidate and notices, and establish a cold-reload usage test. The following is the **conditional** mandated helper invocation only after those gates have been satisfied and explicit public-release approval granted; the local directory is not currently prepared and running this now would fail or publish publicly. The optional single-file `--sha256` flag does not apply to this sharded checkpoint. No collection is assumed.

```bash
$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh \
  --type model \
  --repo ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral \
  --dir "$HOME/hf-releases/SiliGlimmer-1.5-Dyadic-Cathedral" \
  --message "Publish verified SiliGlimmer 1.5 Dyadic Cathedral"
```

Afterwards independently verify target visibility, live commit/config/download tracking, all live file hashes and hygiene, then record the release in the relevant ledger. Never change staging visibility. The helper runs public creation/upload, which is explicitly not authorised now.

## Complete pinned remote inventory

LFS rows show SHA-256; non-LFS rows show Git blob IDs (different hash scheme). Exact snapshot also retained as `remote_inventory.json`.

| File | Bytes | LFS SHA-256 / Git blob |
|---|---:|---|
| `.gitattributes` | 1570 | `52373fe24473b1aa44333d318f578ae6bf04b49b` |
| `LICENSE` | 11358 | `d645695673349e3947e8e5ae42332d0ac3164cd7` |
| `NOTICE_UPSTREAM_LICENSE.txt` | 135 | `62e00838a55122908c155baf0ecb8037fc8f16f9` |
| `README.md` | 1713 | `7990da9a50b772c9f2aa3ade0b8006e682532ca5` |
| `SHA256SUMS` | 3129 | `00106f931af403306e138ab8613a12136afbd898` |
| `USAGE_POLICY.md` | 5238 | `10bbe6ff834157c48f0edfefa68ce29a50a95e88` |
| `cathedral.py` | 13209 | `7fd5d5b8395bfd2f4292ac6a6c51d6ab57148488` |
| `cathedral_manifest.json` | 2226 | `4a67b5696a0a8dda1d31431f3b6af04742cc383e` |
| `chat_template.jinja` | 17034 | `57cf3bfd886ecc129d2a8e529c76fb7c83942915` |
| `config.json` | 5179 | `1115488af63bc63522559286f82e36655ed01cbb` |
| `generation_config.json` | 178 | `6ab3d6ecf5717aa6b54ba392fdbf2b3cba78ea3f` |
| `layer_stats.json` | 59944 | `65e7f3a85aea9c118c86346338eb940b69fc28e1` |
| `load_cathedral.py` | 5939 | `77796411299c85e0261096c23db6299fd2c96f10` |
| `model-00001.safetensors` | 1026933456 | `029688f5780dd14e6954b72d1be8318f8bf2bb1156b2d77a4982facba167958d` |
| `model-00002.safetensors` | 1054421664 | `5bc0d0b3339ec8f51f3718e4e1a8109d28146908a969df820b7b87141bb626b5` |
| `model-00003.safetensors` | 1021194672 | `fd3131786897a8fc8c32ec860d2165630da67aaa56eef729f44e70bfe2524253` |
| `model-00004.safetensors` | 1021194712 | `f7159353e37a522da69e17b748c48898fffb953956c6b2cfc87e1e5c56bbc3a9` |
| `model-00005.safetensors` | 1021194712 | `3c451f36a864f4faed77d6698b8b6cdd375bb30d9b62d8118634c07942e8247f` |
| `model-00006.safetensors` | 1021194712 | `16674aabfa0b2f129dfb48d59dd462cf37fc7dffffedce3b0348c2dba584c1a6` |
| `model-00007.safetensors` | 1021194712 | `211c6109248a32764a80038bf364dd301e019b9020babb9226aca963e462cc9f` |
| `model-00008.safetensors` | 1021194712 | `c5c9e888d1dca62f61b78c66b5efbbdd0f04cdf91dd2a847d09b5111000f8acd` |
| `model-00009.safetensors` | 1021194712 | `083026c5a7dcc5ce031b724fe64c11b2bc1b439ab974322c0f3040a744779795` |
| `model-00010.safetensors` | 1021194712 | `84a75429048623d2dfeb6cd0972b8ab82f0d4a314372bac6e749976a14a6c34d` |
| `model-00011.safetensors` | 1021194712 | `7aee4b59f61988957dc115d45c20dfd37aec70f3df2c76c241085f2eca7ee40d` |
| `model-00012.safetensors` | 1021194712 | `03bf1cac5118c5775235bd4a56f9fc700b27ed71a0c5faf0629efde9a332e924` |
| `model-00013.safetensors` | 1020872712 | `f416b8f9ae1bb75e7c75ff0bc5fef4eb753f2f925323763d17366684eadffabf` |
| `model-00014.safetensors` | 976120856 | `9f96e0bacbe6ff638365bd9b90cf79e558523035ca5464a6684a051c30ceb19d` |
| `model-00015.safetensors` | 1071683928 | `0578d1974cd9de21080cfabfbd3d64c844af412222afd38d790bb08a887da6dc` |
| `model-00016.safetensors` | 1068246672 | `a487fda407df82c6d08678b4eebf24c26a74dc7ede28ea6722bd452414c1806a` |
| `model-00017.safetensors` | 292211040 | `8d094f5486b5b92218ffd241339e912e71adcefcc1e0818c00c5b2737b763ad4` |
| `model.safetensors.index.json` | 224300 | `56695c4b7a79adbc3ebd47fb3f89b73903434582` |
| `power.jsonl` | 2787279 | `cd4284fcd47b924d4890759ec686252e42d8c23b` |
| `processor_config.json` | 1119 | `07d1d8f85c3e7c4539bf8b4ac2f410a68aeaf48c` |
| `quantization_config.json` | 272 | `1a882a8d5a623ea18d57f11ea98e965289491dc0` |
| `receipt.json` | 425588 | `e5ce3acaf8ee0c9968ca1f0537cdc14406f88e7c` |
| `tokenizer.json` | 28129897 | `c9dbee66967b58f31a7c27f723c3760da3526ccd0427578e8905b0abb0031c4d` |
| `tokenizer_config.json` | 79967 | `1423a32f774322ffa8d7158c45783a7f3c2bc66a` |
| `verification.json` | 425588 | `e5ce3acaf8ee0c9968ca1f0537cdc14406f88e7c` |
