# Aletheia Stacked PR Base Check (Delta #4)

Local publish tree: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine`
Local branch: `feat/claims-lock-and-planted-faults` (HEAD `26f3c71`)

## PR stack comparison

| PR | Branch | Head SHA | Has claims_lock.py | Has test_claims_lock_r5.py | Touches law2b/sop12 guards |
|----|--------|----------|--------------------|---------------------------|---------------------------|
| #171 | feat/claims-lock-and-planted-faults | ebd17ebbe7 | YES (added) | YES (added) | NO |
| #172 | feat/claims-lock-transitive-digest-main | 0a3e27ca46 | NO | NO | NO (studies/ only) |
| #174 | feat/claims-lock-law2b-sop12-hardening | a8804fc84b | NO | NO | YES (modifies both) |

## Local working tree vs PR heads (changed-line counts on key files)

| File | vs #171 | vs #172 | vs #174 |
|------|---------|---------|---------|
| aletheia/claims_lock.py | 262 | file absent | file absent |
| aletheia/cli.py | 209 | — | — |
| aletheia/audit_check.py | 62 | — | — |
| tests/test_claims_lock_r5.py | 103 | file absent | file absent |
| aletheia/law2b_rescue_guard.py (untracked) | 377 | — | 428 |
| aletheia/sop12_guard.py (untracked) | 497 | — | 527 |

## Verdict

**#171 (`feat/claims-lock-and-planted-faults` @ ebd17ebbe7) is the matching base.**

- Local branch name is identical to #171's branch name.
- Local commits e7fbbec + 26f3c71 mirror #171's commits 0e44240 + ebd17eb (same messages).
- #171 is the ONLY open PR containing aletheia/claims_lock.py and tests/test_claims_lock_r5.py.
- #172 adds only studies/claims_lock_transitive/ (separate Lean study, no overlap with aletheia/ package).
- #174 modifies law2b_rescue_guard.py / sop12_guard.py but is based on main WITHOUT claims_lock.py —
  stacking on #174 would drag the entire claims-lock feature into the diff.

The 6 untracked I3 files (hypothesis_witness.py, law2b_rescue_guard.py, sop12_guard.py,
test_hypothesis_witness_i3.py, test_law2b_rescue_guard_r5.py, test_sop12_guard_r5.py) plus the
15 modified files stack cleanly on top of #171's branch.
