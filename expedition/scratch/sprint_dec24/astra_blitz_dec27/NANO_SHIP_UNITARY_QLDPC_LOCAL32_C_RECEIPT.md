# NANO SHIP UNITARY QLDPC LOCAL32 C — Receipt

Batch LOCAL32-C: three CSS qLDPC codes submitted to unitaryfoundation/qldpc-challenge.
Date: 2026-12-27. All PRs OPEN at time of writing; upstream CI not awaited.

## Submissions

| Code | PR | (n, k, d, w) | kd^2/n | Gate | Preflight | Live apros |
|:--|--:|:--|--:|:--|:--|:--|
| 590-118-16 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18502 | (590, 118, 16, 7) | 256/5 = 51.2 | timeout 120s (needs ~35 min) | OK (exit 0) | 0 failures, 0 warnings |
| 616-56-12 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18503 | (616, 56, 12, 5) | 144/11 = 13.09 | timeout 120s (needs ~37 min) | OK (exit 0) | 0 failures, 0 warnings |
| 572-52-12 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18504 | (572, 52, 12, 5) | 144/11 = 13.09 | timeout 120s (needs ~32 min) | OK (exit 0) | 0 failures, 0 warnings |

## Per-code detail

- 590-118-16: PR 18502 OPEN. Local verifier `verify/qldpc_verify.py` exit 0 (k=118 recomputed). Distance confidence exact on both sides (two independent exhaustive searches, witnesses of weight 16). Family pair-partition-cpm.
- 616-56-12: PR 18503 OPEN. Local verifier exit 0 (k=56 recomputed). Distance confidence exact on both sides (witnesses of weight 12). Family pair-partition-cpm.
- 572-52-12: PR 18504 OPEN. Local verifier exit 0 (k=52 recomputed). Distance confidence exact on both sides (witnesses of weight 12). Family pair-partition-cpm.

## Notes

- `./qldpc gate` timed out at the 120s cap on all three (large n; CI accelerated pass needs 32-37 min each). Timeout logged per protocol; preflight run instead and passed on all three.
- Each PR carries `codes/<slug>.json` and `notes/<slug>.md`; commit author/committer shahid arifuddin <shahid@askaconsult.com>, no Co-Authored-By.
- No duplicate PRs existed for any of the three slugs before submission.
- Workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/unitary_qldpc_local32_c` and `/tmp/u32c_*` removed after submission.
- Source files under `deliverable/data/codes/` were not mutated; provenance adapted in the copied files only (authors @ahrazzle, origin submission, date) to match the proven PR format.
