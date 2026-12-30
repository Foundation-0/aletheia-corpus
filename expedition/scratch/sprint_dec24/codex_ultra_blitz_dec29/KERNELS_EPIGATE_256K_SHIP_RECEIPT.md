# ComplexSpinor epistemic-polarity 256K ship receipt

Timestamp: 2026-12-30T16:46:52.137Z

## Publication

Status: PR opened and verified. Not merged.

PR: https://github.com/Moissanite-Labs/kernels/pull/101

Title: Add ComplexSpinor epistemic-polarity 256K falsification study

Base: `main`

Head: `feat/complexspinor-epistemic-polarity-256k`

Head commit: `15f4d7445545914e09c6b293f4b4fc6a152701ad`

The branch was pushed and the PR was opened against `main`. No direct push to `main` and no merge were performed. The live PR body was re-fetched and byte-compared with the staged 2,718-byte body. Its final line is exactly `Posted via an automated research workflow on behalf of ahrazzle.`

## Payload

| Check | Staging | Fresh clone |
| --- | ---: | ---: |
| Files including `SHA256SUMS` | 93 | 93 |
| `du -sb` bytes | 1,588,668 | 1,588,666 |
| Manifest | 92/92 OK | 92/92 OK |
| Full verifier | Pass | Pass |
| Leak scan | 0 hits | 0 hits |
| Markdown em/en dash scan | 0 hits | 0 hits |

The 2,097,152-byte limit passed in both clones. The small `du -sb` difference is directory metadata. `diff -qr` found no study-file differences. The fresh clone was clean at the PR head commit. WEIGHTS=0. No raw captures, logs, binaries, weights, registered brief, caches or bytecode files were included.

## Standalone verification

`verify_study.py` and `mutate_study.py` are pure standard library and require no GPU or third-party package. Full mode also passed manifest, seal, payload hygiene, leak, bare-assert, stdlib-import, mutation-ledger and R4 checks in both clones.

Mutation result: 613 attempted, 613 killed, 0 survivors, with 613 unique cases.

| Family | Killed |
| --- | ---: |
| Canonical CSV | 358 |
| Inventory | 84 |
| Semantic | 141 |
| Manifest | 8 |
| Mutation receipt | 5 |
| R4 receipt | 5 |
| Hygiene | 3 |
| Device provenance | 3 |
| Seals | 2 |
| Decisions | 1 |
| Source scans | 3 |

Both tools ran under `-I -B`, `-I -O -B` and `-I -B -W error` with `CUDA_VISIBLE_DEVICES` empty, `PYTHONDONTWRITEBYTECODE=1` and `LC_ALL=C`. Every run exited 0 with zero stderr. Stdout was byte-identical across all three modes and across staging and fresh-clone execution.

| Tool | stdout SHA-256 |
| --- | --- |
| `verify_study.py` | `128d4128c4bd227fcca8f8c2c1dc5135547dcc219aa0a09f76c6bbc150700f5f` |
| `mutate_study.py` | `331cadde444b3c43f67c3281d6de85cdc132530719841894fdc22332e1eb3762` |

## Verified headline evidence

- Clean accuracy: 95.31%, 95.31%, 95.40%, 95.57% and 93.92% at 16K, 32K, 64K, 128K and 256K.
- Key-poisoned accuracy: 25.95%, 26.82%, 26.13% and 27.95% at 16K, 64K, 128K and 256K.
- At 256K: 541/576 clean versus 161/576 poisoned. Multi-hop: 310/336 clean versus 94/336 poisoned.
- Decoys committed: 4,520/4,520. Clean-correct exposed losses: 2,755/2,755.
- Selected-head OOD AUROC: 0.6283248108271087 to 0.7657684601618425. Clause-length control: 0.707311027709695.
- Oracle-threshold OOD FPR lower bounds: 0.6302294197031039 to 0.8053993250843644.
- Learned retractions: 0/288 per cue. Archive losses: 0/11,520. Discrete CUDA differences: 0.
- At B=128: 342,537 tok/s, 57.26x A-precast throughput and 78.23x A-precast tokens per joule. Strict wins: 15/15 individual and 5/5 pooled.
- G0 remains incomplete under the width-1 and width-3 masked-skeleton caveat. The sensitivity analysis retains the negative conclusion.

## Raw omission provenance

`DEVICE_OPS.csv` was omitted and replaced by a deterministic summary with 75 worker rows plus one `ALL` row.

Raw rows: 8,076

Raw bytes: 3,187,176

Raw SHA-256: `9f1dfb17e88f4f631541c19dbd351c074062742618904d27847d10ffc25c20e8`

Summary SHA-256: `569bae9c5b8eab0c20282acc903a57f9df68172349cd75841e9829cf0e1c7c11`

`RAW_OMISSIONS_PROVENANCE.json` pins these values and `weights: 0`.

## Prose and leak gates

`python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` reported 0 failures and 0 warnings for:

- Staged `README.md`, `REPORT.md` and `REPRODUCE.md`.
- Fresh-clone `README.md`, `REPORT.md` and `REPRODUCE.md`.
- Staged PR body and re-fetched live PR body.

Independent internal-name, host-path and listed vendor-name scans returned 0 hits in staging and the fresh clone. Forbidden-payload-file scans returned no files.

## Cleanup

Both worktrees were clean before deletion. These paths were deleted and confirmed absent:

- `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/kernels-epigate-256k`
- `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/kernels-epigate-256k-verify`

Temporary R4 outputs, fetched bodies and local verification logs created for this shipment were also removed. The remote branch and PR remain open.

## Evidence boundary

The CPU tools verify the compact recorded evidence and recompute derived metrics. No GPU retraining, new inference run or physical power measurement was performed. Full GPU re-execution requires the omitted raw captures, parent inputs, weights and compatible hardware, as documented in `REPRODUCE.md`.
