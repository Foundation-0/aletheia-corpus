Fast read-only GitHub REST API check (`urllib.request`, `User-Agent: aletheia-cicheck`). Write `./aletheia163_ci_receipt.txt` (<= 25 lines) checking:
1. `Foundation-0/aletheia` PR #163 (`3317b9bb80d56a9d234970e386cca134d897009a`): list all check-runs (name, status, conclusion, and for any non-success check fetch its workflow run job steps via `/repos/Foundation-0/aletheia/actions/jobs/{check_run_id}` to report the exact failing step name!).
2. `Foundation-0/math0` PR #129 (`8c08622fc84181b612fa76dc6a084c385aeaf706`): pass/fail/pending count and any non-success check names.
3. `Foundation-0/math0` PR #130 (`5ff3fc197e54769c7ad09781c283e069fee21eb6`): pass/fail/pending count and any non-success check names.
Write ONLY `./aletheia163_ci_receipt.txt` in CWD and delete any temp script.
