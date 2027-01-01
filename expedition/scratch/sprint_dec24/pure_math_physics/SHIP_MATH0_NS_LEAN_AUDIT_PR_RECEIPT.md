# Navier-Stokes Lean audit PR receipt

- PR: https://github.com/Foundation-0/math0/pull/585
- Commit: `442151b3a1781e2b710dc34f0754aadd1a3e53de`
- Branch: `studies/navier-stokes-lean-audit-and-ratchet-thresholds`
- Three-mode stdout SHA-256: `a65bca8f1f6d2fa0d7aac571eecc300f08f7836f7cc117ad4a05699f266f442d`
- All 46,506 checks passed in each mode; each stderr was 0 bytes.
- `sha256sum -c SHA256SUMS.txt`: all six entries OK.
- `apros --dupes --strict`: 0 failures, 0 warnings; live PR body also passed.
- LEAKS=0 for prohibited paths, campaign IDs and listed model names; the explicitly required upstream repository name is retained.
- PYCACHE=0 in the clone; audit syntax and help passed.
- Sparse checkout audit passed required checks; 460 imports were unavailable in that invocation.
- Lean compilation and kernel verification were not performed.
