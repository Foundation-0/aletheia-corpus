# NANO_SHIP_UNITARY_QLDPC_LOCAL32_D_RECEIPT

Batch LOCAL32-D submission to unitaryfoundation/qldpc-challenge. 2026-12-28.

## PRs opened

| Code | PR | (n,k,d,w) | kd^2/n | Gate | Preflight | Live apros |
|:--|--:|:--|--:|:--|:--|:--|
| 528-48-12 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18505 | (528,48,12,5) | 144/11 = 13.09 | timeout 120s (CI ~27 min) | OK | 0 fail / 0 warn |
| 506-46-12 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18506 | (506,46,12,5) | 144/11 = 13.09 | timeout 120s (CI ~24 min) | OK | 0 fail / 0 warn |
| 484-44-12 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18509 | (484,44,12,5) | 144/11 = 13.09 | timeout 120s (CI ~22 min) | OK | 0 fail / 0 warn |

All three: pair-partition-cpm family, weight-5 unrestricted track, d_X = d_Z = 12 exact.

## Notes

- Gate timed out at 120s on all three (expected for n >= 480; CI accelerated pass is 22-27 min). Proceeded to preflight per protocol.
- Preflight passed on all three (submission scope, codes format, family-tag, board tests, prose).
- Live PR bodies re-fetched and re-gated: 0 failures, 0 warnings on all three.
- Workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/unitary_qldpc_local32_d` and `/tmp/u32d_*` removed.
