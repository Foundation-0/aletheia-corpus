# PR Ship Receipt: SMRCert-Q
- PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/35 (`feat/smr-cert-q` -> `main`)
- Commit: `f5523ef80c06e64edb02e405c65e42a9a0cddbeb`
- PR number is 35, not 34; #34 was taken by another submission first.
- Directory: `studies/smr-cert-q/` (repo convention; no `tracks/` dir exists).
- Sealed source: `sha256sum -c SHA256SUMS` 10/10 OK (pre-copy and post-copy).
- apros gate on README.md / FINDINGS.md / METHODS.md (`--dupes --strict`): 0/0 PASS each.
- CI all green (push and pull_request runs): checksum 4-7 s, verify-pinned 17 s,
  verify-optimized 13-19 s, verify-warnings-as-errors 17-19 s, hunt-verify 6 s,
  mutation-tests 2m24s (slowest job).
- Five exact CI commands ran as a parallel matrix; local sequential total was ~124 s on
  16 cores, so the 60 s target holds per job, not sequentially.
- Local pre-push run of all five commands: exit 0 each, zero `__pycache__`/`.pyc` left.
- apros pre-post (`/tmp/smr_pr_body.md`, `--dupes --strict`): 0/0 PASS, exit 0.
- apros live read-back (`gh pr view 35 --json body`): 0/0 PASS; matches local plus a
  trailing newline GitHub appends.
- Hygiene: zero secrets, `/home/` paths, em-dashes, internal IDs in staged files. Grep
  hits were false positives: "Round" (docstring verb), "token" (mutation variable),
  `set --` (shell in README code fence).
- Clone `/tmp/definition_smr_ship` removed after push.
