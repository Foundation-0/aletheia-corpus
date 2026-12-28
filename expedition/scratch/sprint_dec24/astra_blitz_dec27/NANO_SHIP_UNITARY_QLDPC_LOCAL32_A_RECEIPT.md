# NANO_SHIP_UNITARY_QLDPC_LOCAL32_A_RECEIPT

Batch: LOCAL32-A (Top 5 Break-80 CSS qLDPC Codes)
Target: unitaryfoundation/qldpc-challenge
Date: 2026-12-27

## Results

| # | Code | (n,k,d) | w | kd^2/n | PR | URL |
|---|------|---------|---|--------|-----|-----|
| 1 | 608-156-18 | [[608,156,18]] | 8 | 3159/38 = 83.13 | #18482 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18482 |
| 2 | 616-158-18 | [[616,158,18]] | 8 | 6399/77 = 83.10 | #18483 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18483 |
| 3 | 612-68-18 | [[612,68,18]] | 6 | 36.00 | #18484 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18484 |
| 4 | 640-128-17 | [[640,128,17]] | 7 | 289/5 = 57.80 | #18486 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18486 |
| 5 | 720-60-13 | [[720,60,13]] | 5 | 169/12 = 14.08 | #18488 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18488 |

## Gate Status

All 5 codes: `./qldpc gate` timed out at 180s (estimated 37+ min at n=608-720).
Logged and continued per protocol. Codes format check and cert validation
passed for all 5. Preflight passed for all 5.

## Apros Gate Status

All 5 PR bodies: staged pass (0 failures, 0 warnings) and live pass
(0 failures, 0 warnings, footer once).

## Skipped Codes

None. All 5 codes submitted successfully.

## Cleanup

Workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/unitary_qldpc_local32_a/` removed.
Temp files `/tmp/u32a_*` removed.
