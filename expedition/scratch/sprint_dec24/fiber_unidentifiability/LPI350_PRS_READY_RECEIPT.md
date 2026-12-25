# LPI-350 local PRs ready

- math0 worktree `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_fiber_wt`
- Branch `feat/fiber-unidentifiability-why-peel`, commit `6d22b434d444638474b9ad62f3a242ebe36e6916`, origin/main base `f19431067fd71efa4540faccb4a250ad9f1cebfe`.
- Guarded `lake build Math0.FiberUnidentifiability` RC=0. Final rebuild and `lake env leanchecker --fresh Math0.FiberUnidentifiability` RC=0.
- Axiom audit. 21 declarations use `propext`, `Classical.choice`, `Quot.sound`. Two controls have empty dependency lists.
- math0 verifier. 14 suites, 43,664 exact rational checks, 159 pairs, zero failures. Public transcript SHA-256 `9bb9567fdaaed3c2936422f0cd3efcb87ba2c1499f675d4dc098a906015a1075`.
- The supplied transcript SHA-256 is `6115adec4e8592030241c42c988d238063df61cfa885ad893e81b3cadad66789`. Public label edits change its digest. The packaged `--sources` check passed.
- Coverage with T0 provenance. 44 harvested, 36 published matches, 8 explicitly accounted for, 0 silently dropped, 0 accounting errors.

- quotient-lp-bounds worktree `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qlp_fiber_wt`
- Branch `feat/one-sided-fiber-diameter-bound`, commit `2be009c885a06519f8c8b2d587166e94eb318c7b`, origin/main base `0b490a456caf0bb81157b758ef9528699796d906`.
- `lake build QuotientFiberDiameter` RC=0. `lake env leanchecker --fresh QuotientFiberDiameter` RC=0.
- Axiom audit. All five declarations use only `propext`, `Classical.choice`, `Quot.sound`. Lean checks the general shortfall bound and the matching unit-cube certificates. The writeup proves the general affine-cube result.
- Quotient verifier SHA-256 `e60ad480a726a866f9bd2683c102af19a2bbbe3ad2160a0b6bc652cd66efb345`. All exact rational certificates and all 39 existing tests passed.

- Parity in both worktrees. Three `-I -B` runs, one `-I -O -B` run and one `-I -B -W error` run. Byte-identical output with empty stderr.
- `verify_apros_gate.py --dupes` RC=0 across both public documents and both PR bodies. Zero failures, zero warnings and zero hygiene leaks.
- Drafts. [math0 PR body](MATH0_FIBER_PR_BODY.md) and [quotient-lp-bounds PR body](QLP_FIBER_PR_BODY.md).
- CPU-only. Both worktrees clean. Both commits local.
