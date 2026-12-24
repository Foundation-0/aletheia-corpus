# Moissanite-Labs CI follow-up (2026-12-21)

GitHub Actions status as of 06:33 UTC on the verified PR heads.

| PR | Root cause and fix | Final commit SHA | Local verification | GitHub Actions |
|---|---|---|---|---|
| gemma#8 | Rename edited five SHA-256-pinned documents and broke the preregistration/verdict receipt chain. Restored original bytes. | `2a338ed` | PASS, V2 and V3 CPU suites (5 tests each in all 3 modes, prior logs) | PASS (3/3) |
| holosphere#30 | V5 README assertion still expected the old Hugging Face URL. Updated the assertion to the renamed repository. | `f1255af` | PASS, V5 (7 tests) and CPU suite (74 tests) in all 3 modes, prior logs. Offline Lean certificate checks passed. | PENDING (12 pass, 4 running) |
| qing#7 | HF URL validator and V2.0 receipt pointers still named the old repositories. Updated all three pointers. | `77ee494` | PASS, CPU self-test and verifier including receipt and negative-control checks in all 3 modes, prior logs | PASS (7/7) |
| quant#205 | Generated hub omitted the new circuit-aware SwiGLU L27 clipping experiment. Regenerated data and HTML. | `fa5710d` | PASS, hub freshness check and 12 hub tests in each of 3 modes, rerun | PASS (11/11) |
| quant#206 | Hub generator and template retained the old repo and four source titles were stale. Updated sources and regenerated hub. | `36e64d1` | PASS, hub freshness check and 12 hub tests in each of 3 modes, rerun | PASS (14/14) |
| quant#207 | Generated hub omitted the new tangential-Kronecker L27 clipping experiment. Regenerated data and HTML. | `601f0c6` | PASS, hub freshness check and 12 hub tests in each of 3 modes, rerun | PASS (11/11) |

Three modes are `-I -B`, `-I -O -B`, and `-I -B -W error`.
All six local commits match the live PR heads. Author and committer on each are Ahraz Arifuddin <ahraz.arifuddin@gmail.com>.
No failed Actions check was observed. HoloSphere CPU matrix and live Lean replay remain in progress after the requested bounded wait.

## Markdown gate

`verify_apros_gate.py --dupes` returned FAIL on 8 of the 9 Markdown files touched by the six fix commits. The files contain 35 em dashes, 0 host home paths and 16 internal ID matches. Other failures include double hyphens, spaced en dashes and duplicate references. All eight files had the same violation counts in the parent commits.

The five Gemma receipt documents are restored byte-for-byte and are absent from its final PR diff. Four fail the prose gate. Changing them would invalidate the pinned historical receipts. All four Quant study READMEs fail the gate on pre-existing content.

An additional scan of all Markdown files in the live PR diffs plus the fix commits found 3/22 passing, 144 em dashes, 0 host home paths and 21 internal ID matches. The requested zero-violation condition is unmet. No further commits were made because there were no failing Actions checks and the prose failures include frozen receipts and existing content outside the CI fixes.
