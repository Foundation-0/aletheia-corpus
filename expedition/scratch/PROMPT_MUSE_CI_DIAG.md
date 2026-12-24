You are running a fast read-only GitHub REST API diagnostic (NO git commits, NO PR writes, NO code changes). Use Python `urllib.request` with `User-Agent: aletheia-cidiag` against public GitHub REST API.

Inspect and write `./ci_diag_receipt.txt` (<= 30 lines, factual, zero host paths):
1. For each of these 4 PRs, fetch `/repos/{owner}/{repo}/commits/{sha}/check-runs` and `/repos/{owner}/{repo}/commits/{sha}/status` and list ANY check-run whose `conclusion` is not `success` (or `status != completed`), plus exact check name, conclusion, and output title/summary (first 120 chars):
   - `Foundation-0/aletheia` PR #163 (`3317b9bb80d56a9d234970e386cca134d897009a`)
   - `dcherrera/tensorswarm` PR #28 (`0815b4bae894c75553c456ce4ab01f54c14fc5f0`)
   - `dcherrera/Foundry` PR #81 (`0362c8983014f0f1fb1af9d2372c1e4521aedf2f`)
   - `dcherrera/Pantheon` PR #1 (`eade2286307a2d941400ef84e03726a01ab8457f`)
2. Also inspect the `studies/` and `.github/workflows/` file paths on `main` of `Foundation-0/bi0` and `Foundation-0/gfq-codes` (so we know exact CI workflow expectations for Pure-`Init` Lean 4 PRs in both repos).

Write ONLY `./ci_diag_receipt.txt` in CWD and remove any temporary script after running.
