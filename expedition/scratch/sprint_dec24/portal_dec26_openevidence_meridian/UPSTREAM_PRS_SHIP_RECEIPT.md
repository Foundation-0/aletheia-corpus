# Upstream PRs Ship Receipt

Date: 2026-12-26. Both PRs open, pushed from forks under ahrazzle.

## PR 1: openevidence/meridian

- URL: https://github.com/openevidence/meridian/pull/32 (OPEN)
- Branch: fix/certified-knn-and-distance-safety (fork ahrazzle/meridian)
- Base: main @ 6ec58e6878096b4f0f9e2225643f21d25f6c5c4e (matched BASE_COMMIT exactly)
- Head commit: a57da123b789c96f937a8d3cf6c85d0ff3e6b816
- Patches applied: 01-benchmark-distances through 05-landmark-route (5/5, git apply --index --whitespace=error)
- Diff: 11 files changed, 286 insertions(+), 67 deletions(-)
- git diff --cached --check: clean (0 errors)
- py_compile (python3 -I -B): 10/10 modified .py files OK, 0 errors
- apros gate (verify_apros_gate.py --dupes --strict): staged body 0/0, live body 0/0
- Footer "> Automated posting by agentic team with human oversight.": exactly 1 in staged and live body

## PR 2: openevidence/fulcrum

- URL: https://github.com/openevidence/fulcrum/pull/25 (OPEN)
- Branch: fix/evalue-reciprocal-bound (fork ahrazzle/fulcrum)
- Base: main @ b14f9496d8181734f7839481c58412b92eb4f881 (matched BASE_COMMIT exactly)
- Head commit: 883ff587f41ab3d0ea4f7f6b2592311dcc1a98b3
- Patches applied: 01-mean-evidence (1/1, git apply --index --whitespace=error)
- Diff: 3 files changed, 105 insertions(+), 10 deletions(-)
- git diff --cached --check: clean (0 errors)
- py_compile (python3 -I -B): 2/2 modified .py files OK, 0 errors
- apros gate (verify_apros_gate.py --dupes --strict): staged body 0/0, live body 0/0
- Footer "> Automated posting by agentic team with human oversight.": exactly 1 in staged and live body

## Notes

- No packages installed, no virtualenvs created, pytest not re-run (prior results in deliverable/upstream_prs/*/pytest_results.json).
- Commits carry no AI trailers or internal IDs.
- /tmp cleanup done: ship clones, venv_meridian, body/live/title scratch files removed.
