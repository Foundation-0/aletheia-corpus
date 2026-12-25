`aletheia sop12-check` and `aletheia law2b-check` could report `CLEAR` on input they had not examined. This PR closes the gaps found by running both on a large live workspace and on a set of altered inputs.

## What changed

| Input | Before | Now |
|---|---|---|
| Board or transcript over 16 MiB | Refused with an error | The newest whole lines that fit are read. The result says how many earlier bytes were not |
| `FALSIFIED` row in `AUDIT_LOG.md` with an escaped pipe, or a pipe in backticks, in another cell | Skipped | Checked |
| `FALSIFIED` row with an empty id, a form feed or a U+2028 character | Skipped | Checked |
| Verdict `NOT FALSIFIED in arm A; FALSIFIED in arm B` | Skipped | Checked, also in verdict JSON |
| "Should we dispatch ..." and "Shall we queue ..." | Missed | Flagged, as "Should I ..." already was |
| `sop12-check --expedition-dir DIR` and nothing else | `CLEAR`, exit 0 | `CS33_NO_INPUT`, exit 2 |

The last row changes behaviour: a script that passes only a directory will now fail, because that call never read anything. `diagnose --check-sop12` without a board or transcript keeps its exit code and now says `not checked` in the evidence.

On the live workspace, a 19.5 MB board that was refused now scans in about 5 seconds. The audit log check covers 29 falsified rows, up from 23. None of the six extra rows raised an alert.

## How the row check works

Markdown readers disagree about a pipe inside backticks or a formula. The check now splits a row both ways and audits it if either reading closes the claim. A row still counts once.

## Validation

| Check | Result |
|---|---|
| All tests under `tests/`, in three interpreter modes | 497 pass in each mode, none skipped |
| New `tests/test_guard_blind_spots_r5.py` | 16 tests |
| Mutation test of `law2b_rescue_guard.py` | 32 of 32 caught |
| Mutation test of `sop12_guard.py` | 10 of 10 caught |
| Bare `assert` statements in changed files | none |

The mutation tests that CI runs on other modules were left to CI.

## Limits

- Text before the window in a very large board is not read. The result reports the gap and does not fail on it.
- "Should I go ahead?" with no action named is still not flagged.

## Overlap

This merges cleanly with #171. #173 adds a function directly above one that changes here in `aletheia/diagnose.py`, so whichever is merged second needs a small fix that keeps both sides.

> Automated posting by agentic team with human oversight.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
