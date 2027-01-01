# PR H Receipt — math0 Zilber-Pink Unlikely Intersections

- PR: https://github.com/Foundation-0/math0/pull/627 (OPEN)
- Branch: `feat/zilber-pink-unlikely-intersections` off `origin/main` (89833275)
- Commit: `ece6aed9b643647cacf67ce32d5ad6d207dc749f`
- Path: `studies/zilber_pink_unlikely_intersections/` (6 files, +5723 lines)

## Verification (all in fresh clone /tmp/pr_h_math0_zilber_pink)

- Source artifacts: `sha256sum -c` 6/6 OK before staging; 4274-line Lean file,
  154 theorems, `sorry`/`native_decide` only in doc comment (zero in code).
- Guarded `lean` build (host_resource_guard, pool lean): RC=0, 0 errors, 0 warnings.
- Guarded `leanchecker --fresh ZilberPinkUnlikelyIntersectionBridge`: RC=0, silent
  (guard verified to pass output through and propagate exit codes); olean removed after.
- Dual R4 verifiers, 3 modes each (`-I -B`, `-I -O -B`, `-I -B -W error`):
  all RC=0, stdout byte-identical across modes (cmp clean).
  - primary stdout sha256: `f60ad5adf490c2484b49fd8be928b6fe5e5ade6957f751037121445ddd6810e4`
    (2739 checks, 12/12 negative controls killed)
  - independent stdout sha256: `e8c2d5eb2b944bb25152bf95c93b2cb153c478f3c6520397fff951e688a9b820`
    (423 checks, 14/14 tamper mutations killed)
  - AST scan: 0 bare `assert`, 0 float literals in both verifiers.
- `SHA256SUMS.txt` re-sealed over the 5 committed files; `sha256sum -c` 5/5 OK.
  Source-file hashes unchanged from source seal; README hash
  `9698f3e7f5960011e941e69c3c40fcc79527ff4331e606cb607af0fb031e3748`.
- Hygiene: no `[REDACTED_SECRET:unix_home_path]` paths, internal IDs, or vendor names in committed files.
- apros gate `--dupes --strict`: README 0/0, monograph 0/0, PR title 0/0, PR body 0/0.
- Live read-back: `gh pr view 627 --json body` -> gate 0/0 (PASS, RC=0).
- Code-scanning default setup: `not-configured` (read-only check; no workflows touched).

## Notes

- README.md authored for this PR (source dir had none); written in repo study style.
- Automated-posting blockquote placed at top of PR body per task instruction.
