# NANO SHIP RECEIPT — CodeQL int-overflow fix, PR #83

- PR: https://github.com/Moissanite-Labs/weft-loom/pull/83 (branch `feat/meridian-e2e-graph-bridge`)
- Commits: `cf5c00b` (original head) + `44c8e71` (fix, clean follow-up, no force-push; author shahid arifuddin <shahid@askaconsult.com>, no Co-Authored-By/vendor names)

## Files patched (under `experiments/meridian-e2e-graph-bridge/`)
- `src/baselines.hpp` — 14 sites (lines 40, 78, 106, 129, 138, 167, 182, 188, 210, 221, 224, 227, 235, 304)
- `src/learn.hpp` — 10 sites (lines 6, 21, 29, 66, 69, 70, 71, 80, 81, 82)
- `src/soft.hpp` — 2 sites (lines 10, 33)
- `SHA256SUMS` — only the 3 modified-header checksum lines updated; other 147 intact

## Fix count and method
- 26 `cpp/int-overflow` alerts fixed (matches the 26 check-run annotations); one operand of each flagged `int * int` product cast to `std::size_t` so products evaluate in 64-bit before conversion. No algorithm, index-value, or CLI change; all other `int*int` patterns in `src/` verified structurally exempt per the query semantics.

## Verification
- Local CodeQL 2.27.7 positive control: original code reproduces exactly 26 alerts at the same file:line as GitHub; fixed code yields 0.
- Strict build `-std=c++17 -Wall -Wextra -Werror -ffp-contract=off -O3` clean (experiment, gradients, ASan/UBSan variants).
- Full `./reproduce.sh` EXIT=0: byte-identical `cmp` of all `results/` files, gradient parity, certify.py "verified 120 images, max finite difference error 2.5578248269431114e-09", controls.py, ASan/UBSan quick run clean, Lean `lake build --wfail` 143 zero-axiom theorems + `leanchecker --fresh` pass.
- L=2,048 invariants unchanged: full/braid3/braid4/soft/all guarded 8,000/8,000; attention 344, rtn3 691, rtn4 1,747 (of 8,000) — identical to original PR.
- `sha256sum -c SHA256SUMS`: 150/150 OK in tree; `git archive HEAD:… | tar -x` + check: 150/150 OK, exit 0.
- Hygiene on PR diff: zero internal IDs, `/home/` paths, `.html`, Co-Authored-By, vendor/model/CLI names in added lines.

## Final `gh pr checks 83` (exit 0, 100% GREEN)
| Check | Result |
| --- | --- |
| CodeQL | pass ("No new alerts in code changed by this pull request") |
| Analyze (actions) | pass |
| Analyze (c-cpp) | pass |
| Analyze (javascript-typescript) | pass |
| Analyze (python) | pass |
| audit-ledger-tooling | pass |
| indexes | pass |
| siliconcordat-cut-bundle | pass |

Open code-scanning alerts on branch: 0. Temp clone and all local CodeQL artifacts removed.
