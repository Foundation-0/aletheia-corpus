# NANO SHIP RECEIPT: coding-tables-exact-lower-bounds (Brouwer distance-10)

- PR: https://github.com/Foundation-0/math0/pull/397
- Repo: Foundation-0/math0, base main, head study/coding-tables-exact-lower-bounds
- Commit SHA: 082222591d42b2cf9d25e3cea845d0cb57474af9
- Author: shahid arifuddin <shahid@askaconsult.com> (no Co-Authored-By, no vendor/CLI names)

## Checksums
- Source deliverable `sha256sum -c SHA256SUMS`: 20/20 OK (verified before copy, after copy, and again at end; source untouched).
- Committed tree via `git archive HEAD:studies/coding-tables-exact-lower-bounds`: 20/20 OK.
- Staged files matched every entry in SHA256SUMS plus SHA256SUMS itself; zero junk files.

## Apros prose gate (verify_apros_gate.py --dupes --strict)
- Staged body (/tmp/pr59_brouwer_d10_body.md): 0 failures, 0 warnings.
- Live PR body (/tmp/pr59_brouwer_d10_live.md): 0 failures, 0 warnings; exactly one closing line.

## CI checks (all pass)
| Check | Status | Duration |
|---|---|---|
| Analyze (actions) | pass | 44s |
| Analyze (python) | pass | 1m16s |
| CodeQL | pass | 2s |

## Contents shipped
Two explicit weight-8 distance-10 binary constant-weight codes improving Brouwer's table:
A(57,10,8) >= 2,916 (+11 over 2,905) and A(60,10,8) >= 3,149 (+3 over 3,146);
9,206,596 pairs verified across independent Python and C++17 implementations;
204 zero-axiom Init-only Lean 4.37.1 theorems; 36 corruption-rejection checks.
Optimality remains open (gap to each upper bound unchanged).

## Cleanup
Removed clone cache, staged/live body files, and tree-check dir. Source deliverable confirmed intact (20/20 OK).
