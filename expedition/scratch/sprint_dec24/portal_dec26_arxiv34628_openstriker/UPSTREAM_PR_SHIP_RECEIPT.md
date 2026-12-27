# Upstream PR Ship Receipt

- **Live PR:** https://github.com/Toolbloxindex/OpenStriker/pull/1
- **Branch:** `fix/verify-dual-json-gate-and-playbook07` on `ahrazzle/OpenStriker`
- **Commit 1:** `809f6795681d0b0a050933c0836bbb96aa7b6fc5` Reject inexact and ambiguous JSON numbers in LP dual certificate verifier
- **Commit 2:** `2eb8015f45418bb150c54eb7d40ede99252c8916` Correct playbook 07 enclosure recipes and watchdog command
- **Base:** `f6fab57` (upstream `main`, synced before branching)
- **Local tests (Python 3.14.8):** 37/37 pass (original tree: 33)
- **Preflight:** 2 gates passed, 0 failed
- **Mutations:** 6/6 invalid certificates rejected
- **CI workflow:** all 13 commands from `.github/workflows/ci.yml` run locally, all exit 0
- **Red-on-original:** certificate test fails 11/14 (8 wrong acceptances, 3 message changes); all 3 playbook tests fail
- **Local apros gate:** 0 failures, 0 warnings (`--dupes --strict`)
- **Live apros gate:** 0 failures, 0 warnings (fetched via `gh api`, body identical to local)
- **P2 fixes applied:** softened "cannot drift apart" to "extracts and executes the Python code blocks"; Checks section now lists only commands actually run on Python 3.14.8
