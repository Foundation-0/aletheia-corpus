# Ship receipt: pretrained-graph-epigate-256k to Moissanite-Labs/kernels

## Headline

| Item | Value |
| --- | --- |
| Live PR | https://github.com/Moissanite-Labs/kernels/pull/102 (OPEN, not merged) |
| Branch | feat/pretrained-graph-epigate-256k (off origin/main) |
| Head commit | 0a2cc32b10804bd37a740a11b05b2189da7592cd |
| Target directory | studies/pretrained-graph-epigate-256k/ |
| File count | 52 (51 sealed in SHA256SUMS + SHA256SUMS itself) |
| du -sb staged | 1,164,674 bytes (1.11 MiB) |
| du -sb fresh clone | 1,164,674 bytes (identical) |
| Payload budget | < 2,097,152 bytes: PASS |
| Weights shipped | 0 (.bin/.pt/.safetensors/.so all omitted) |

## Verification evidence

| Check | Staged | Fresh clone at head SHA |
| --- | --- | --- |
| sha256sum -c --quiet SHA256SUMS | exit 0 | exit 0 |
| SHA256SUMS entries | 51 | 51 |
| verify_study.py exit / stderr | 0 / 0 bytes | 0 / 0 bytes |
| mutate_study.py exit / stderr | 0 / 0 bytes | 0 / 0 bytes |
| Mutations killed / survivors | 352 / 0 (100%) | 352 / 0 (100%) |
| Leak scan (codenames, host paths, vendor names, dashes) | 0 hits | 0 hits |
| apros gate --dupes --strict (README, REPORT, REPRODUCE) | 0 fail / 0 warn | 0 fail / 0 warn |
| apros gate on PR body (staged and live) | 0 fail / 0 warn | byte-exact match |

## R4 determinism (3 modes each: -I -B, -I -O -B, -I -B -W error; CUDA hidden, LC_ALL=C)

| Script | stdout SHA-256 (identical across all 3 modes, staging and fresh clone) |
| --- | --- |
| verify_study.py | 490f80ad80497411d824f5cbd58bd88a2deedcd9a9571f77922788d02ecbb65c |
| mutate_study.py | 9cc454980584eefd02df5979726837f30501f93109bd8a9ee622acbde5da218b |

All six runs: exit 0, zero stderr bytes, byte-identical stdout. Recorded in R4_PARITY.json
and re-confirmed on the fresh clone at the pushed commit.

## Seal chain (recomputed over the published, rename-sanitized files)

| File | SHA-256 |
| --- | --- |
| PREREGISTRATION.json | ca3a52f5bfcf26d51064e8fadb356208c5a784c7175833556c3630f4a8d35ce7 |
| LOCK.json | 608f967de35a0203236958df8d7428066fb882e1c61e8e951b2dadd4b99ff842 |
| TEST_OPEN.json | e1f41c78eb02bdad3992395d7f63fd8073a1fe9b8e736d2611462f53ab74963a |

Chronology registered_ns < locked_ns < opened_ns verified; LOCK.preregistration and
TEST_OPEN.lock match the file digests above.

## RAW_OMISSIONS_PROVENANCE.json summary

| Item | Value |
| --- | --- |
| weights | 0 |
| Omitted files recorded | 226 |
| Omitted bytes recorded | 126,926,960 |
| Per-file record | path, bytes, lines, rows (CSVs), SHA-256 |
| Locked-artifact cross-check | all LOCK.json artifact digests match provenance entries |
| Superseded pre-publication receipts | recorded under superseded/ prefix |

Omitted: raw/ event tapes (119 MB), build/ receipts, logs, brief, per-clause dump
CSVs (PREDICTIONS, SHARED_OUTPUTS, E2E_OUTPUTS, PAIRS, POOLED), all binaries and
weight files. Internal codenames and host paths were replaced with neutral tokens
throughout; all digests, counts, timestamps and numeric results are unchanged.

## Verifier coverage (verify_study.py, pure stdlib, no GPU, no sibling paths)

Recomputes from shipped CSVs: SmolLM2 OOD AUROC 0.9700, conditional OOD FPR
87/707 = 12.31%, contrast recall 486/576 = 84.38%, retraction F1 0.7580, Qwen OOD
AUROC 0.9427, exact octets 357/576, retraction F1 0.8164, historical rescue
161/576 to 533/576 with 0/4,520 decoys committed, learned-pointer 256K 15/72 =
20.83% with 215/216 pointer first misses, Full-KV 112,236 pass / 112,237 fail,
GATE flat 824.73 MiB through 256K at 12,293 tok/s, 0 counterfactual prefix diffs
(942 events, 240 cuts), 0 parity discrete diffs (3,840 steps, 48 deletes), and the
G5 interrupted-attempt exception (exit 143, 724,004,352 cleanup bytes, excluded).
Also checks manifest, seal chain, split quarantine vs preregistration, freeze
digests, provenance, R4 receipt, mutation inventory and leak hygiene.

## Cleanup

| Item | Status |
| --- | --- |
| Staging clone deleted | yes |
| Fresh-clone verification copy deleted | yes |
| PR state | OPEN, not merged, main untouched |

Receipt written to the sprint scratch directory as
KERNELS_PRETRAINED_EPIGATE_256K_SHIP_RECEIPT.md.
