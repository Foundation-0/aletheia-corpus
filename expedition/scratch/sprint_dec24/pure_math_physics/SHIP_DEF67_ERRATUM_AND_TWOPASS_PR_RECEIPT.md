# Ship receipt: PR #67 erratum and two-pass analytic PR #70

- PR #67 erratum commit: `229ebbb867e7d7821e04d53397a5fc89fd30ff1f` on branch `studies/dec31-operator-convergence-and-rotated-contraction` (single-pass Wick-Bernoulli prefactor 16 -> 4 in README.md, OPERATOR_CONVERGENCE_ATLAS.md, verify_operator_convergence.py; SHA256SUMS.txt regenerated).
- PR #67 erratum comment: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/67#issuecomment-8268487513 (gate 0/0 on live text).
- PR #67 negative control: restoring factor 16 fails RC=1 at "absolute single-pass threshold".
- PR #67 re-verification: 3 modes RC=0, 0 B stderr, PYCACHE=0, byte-identical stdout SHA-256 `76ef19d52ae33be79f45415446b8aeb2052fcdc078ce83b506ae961cbc11aa2b`; `TOTAL_CHECKS=82311 NULL_CONTROLS=80971 FAILURES=0`; `sha256sum -c SHA256SUMS.txt` passes 4/4.
- New PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/70 (OPEN), commit `321604cd325ade1267c5c096fa9281141131ca7f` on branch `studies/twopass-analytic-sufficiency-and-3d-cascades` from `main`.
- New study verification: 3 modes RC=0, 0 B stderr, PYCACHE=0, byte-identical stdout SHA-256 `7215e7bec0838b150b256a9966930c84f660fbb7dda017355a3df72ab6d0951a`; `TOTAL_CHECKS=35307 MATCHED_NULLS=2072 FAILURES=0`.
- New study file SHA-256: README.md `dec1a416a1e16bfa2371320c7bbd9a05ef00ad7712122d7dc59f9e76ac79a0da`, TWOPASS_ANALYTIC_THEOREMS.md `459b99cab8b1b5c8f37ff2f8243e07d189d0a926aedb9f755a14474fc1615e27`, RECURSIVE_WHY_PEEL_TWOPASS_ANALYTIC.md `08d43d279ec1597d212a2da8e0e292f6d527850ae80466cea8f521f559e9b1fa`, verify_twopass_analytic_theorems.py `e3d989ca6eb33cc8d6efec55e6985c22c3a68b3595ef82e914eac1f32abd72bb`; `sha256sum -c SHA256SUMS.txt` passes 4/4.
- Prose gate `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings on all staged .md files, the live PR #67 comment and the live PR #70 body.
- Staged copies scrubbed clean: zero host paths, usernames, campaign IDs, model/vendor names, em/en dashes; `SOP27_` renamed to `RECURSIVE_`; the PR #67 erratum appendix was removed from the staged theorems file (that erratum is now applied by the commit above); paragraphs reflowed with blank lines only (whitespace-normalized content verified identical) to satisfy the 420-character gate rule.
- Source directory untouched. Both clones deleted. `NO_FORCED_LINK` to continuum instability retained in both shipments.
