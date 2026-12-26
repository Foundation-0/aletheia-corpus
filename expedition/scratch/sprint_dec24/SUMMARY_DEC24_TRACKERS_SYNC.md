# Dec 24 Trackers & Claim Ledger Sync Receipt (`2026-12-24T18:29Z`)

## Exact Updated Counts
- `cartography/EXPERIMENTATION_QUEUE.md`: **23 / 25 open WIP rows** (K-09 `QUEUED|IN_PROGRESS|READY`; +1 `LPI-328c RUNNING_L40S_S1`, +3 closed rows `LPI-325e CLOSED_PEELED`, `LPI-328a CLOSED_HARD_KILL`, `LPI-328b STAGE1_FAIL/WHY_PEEL`).
- `cartography/PI_INBOX.jsonl`: **327 lines** (+5: `LPI-325e`, `LPI-328a`, `LPI-328b`, `LPI-328c`, shipped PR/comments `LPI-327`; all JSON valid).
- `cartography/PI_IDEAS_LEDGER.md`: **+4 LPI blocks** (`LPI-325e`, `LPI-328a`, `LPI-328b`, `LPI-328c`) + shipped PR/comment note.
- `cartography/claim_ledger.sqlite`: **20 claims / 20 runs / 63 artifacts / 31 evidence rows** (+3 claims `LPI-325e`, `LPI-328a`, `LPI-328b`; `0` existing rows modified/deleted; `PRAGMA integrity_check=ok`).
  - Status counts by claim statement: **FAIL 5** (`LPI-325c`, `LPI-325d`, `LPI-325e`, `LPI-328a`=`HARD_KILL`, `LPI-328b`=`STAGE1_FAIL`), **PARTIAL 4**, **PR_CI_OPEN 6**, **PASS 5**.
  - Latest evidence per claim: `decoy_passed`: `1`=7, `0`=5, `NULL`=8; `perturbation_passed`: `1`=19, `NULL`=1.
- `cartography/COMPUTE_CREDITS.md` (live balances `2026-12-24 18:29Z`): **Hugging Face (`ahrazzle`) `~$7.46`** (`$7.50 - $0.0416` Track B L40S `6b2d62f31ba84414f28f9992`; Track C `<= $1.20` running; `$121.16` superseded; HALO Space backed up & deleted), **Modal (`ahraz-arifuddin`, CLI `v1.7.0`) `$35.00`** (`$0` spent), **Nebius Token Factory `$87.00`** (`$0` spent), **combined war chest `~$129.46`**.

## Scope
- Only `cartography/` trackers + `claim_ledger.sqlite` updated; `publish/aletheia-corpus/`, `scratch/sprint_dec24/crystalline_context_s1/`, and `hermitian_weft_s1/` untouched.
