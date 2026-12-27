# PR Ship Receipt: AsyncCore-ZeroSkip

- PR: https://github.com/Foundation-0/silic0n/pull/17 (OPEN, base `main`)
- Branch: `feat/asynccore-zeroskip-energy-obstruction`
- Commit SHA: `66a7d5dc276554fa2f6101de4f0cdc6af0008089`
- Path in repo: `studies/asynccore-zeroskip/` (23 files)
- SHA256SUMS: 22/22 OK in source `deliverable/` and re-verified 22/22 after copy
- Hygiene: 0 em-dashes (U+2014), 0 `/home/` paths, 0 internal IDs in all `.md`
- apros gate on study docs: ENERGY.md 0/0, FINDINGS.md 0 failures (2 length warnings), METHODS.md 0 failures (17 length warnings); all exit 0, files sealed so unedited
- Sanity: `py_compile` OK on energy.py, stress.py, yosys_verify_zeroskip.py; full SAT suite not re-run
- PR body gate (local): 0 failure(s), 0 warning(s)
- CI checks: none reported on branch (repo has no checks configured for this PR)
- Live PR body gate (fetched via `gh pr view --json body`): 0 failure(s), 0 warning(s)
- Automated disclosure line present exactly once at bottom of live body
- Cleanup: `/tmp/ship_silic0n_zeroskip` and `/tmp/zeroskip_*.md` removed
