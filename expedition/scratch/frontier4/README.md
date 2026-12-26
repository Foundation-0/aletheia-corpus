# Frontier 4 review files

[The short report](../FINDINGS_ASTRA_FRONTIER4_OPEN_MATH_DEC12.md) distinguishes mathematical proposals from exact checks and outstanding work. The [local ledger](verification/AUDIT_LOG.md) does not certify priority.

## Branches and evidence

The first four diffs were checked individually against solved-conjectures main at `080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5`. They are independent review targets. The point-charges diff uses `78593688680e58315d763928da7d4614c4f4b911`.

| Local branch | Head | Review |
|---|---|---|
| `feat/brown-mol-exact-threshold` | `4c18b862b` | [Draft](brown/PR_DRAFT.md) · [diff](brown/threshold.patch) · [site merge](brown/site.log) · [pre-existing PR 1668](https://github.com/1337isnot1337/solved-conjectures/pull/1668) |
| `review/triangular-extrema` | `b64f4e4c1` | [Supplement](arithmetic/INERT.md) · [diff](arithmetic/triangular.patch) |
| `review/shifted-range` | `9ae99ad24` | [Profile](arithmetic/MA_PROFILE.md) · [diff](arithmetic/shifted.patch) · [attribution](arithmetic/README.md) |
| `review/six-speed-field-input` | `062b7b165` | [Replay](speeds/README.md) · [diff](speeds/input.patch) |
| `studies/four-charge-shape-inertia` | `0a78a00e8` | [Study](coulomb/README.md) · [diff](coulomb/point-charges.patch) · [Lean receipt](coulomb/lean.log) |

The [Conway bound](grand/CROSSINGS.md), [multiple colourings](speeds/PACKING.md) and [VC lemma](speeds/VC.md) are research notes here. The [earlier crossing argument](grand/PROOF.md) includes attribution and the separate Hadamard check. No public submission was made in this work.

## Verification

From this directory the following command audits the ledger, Python and Lean sources and runs eight scripts in three isolated modes. [Audit JSON](../FRONTIER4_AUDIT_DEC12.json) records the exact options and transcripts by digest. [SHA-256 manifest](../FRONTIER4_SHA256_DEC12.txt) covers this directory, the report and the audit JSON, relative to the parent directory.

```sh
aletheia audit-check . --strict-ancestors --strict-unseeded --strict-novelty --lean-audit --safety-scan --timeout 300 --json --scripts \
    arithmetic/verify.py brown/verify.py coulomb/verify.py grand/verify.py grand/refinement.py grand/crossings.py speeds/verify.py speeds/replay_fields.py
```

Use the existing workspace layout for the Brown–Mol source comparison and mutation suite. The field replay defaults to the review worktree `/tmp/frontier4-speeds` and the prime transcript cache `/tmp/sixspeeds-data`. If the worktree has expired, recreate it from the pinned commit in the solved-conjectures clone. Missing cache entries are generated with the original C++ producer, which can require a larger timeout. [Field instructions](speeds/README.md) include the alternative explicit paths.

The audit's Lean scan is static. For the separate kernel check use the [Lean 4.36.0 instructions](coulomb/README.md) inside a shell holding the pool lock, for instance `flock /tmp/astra_lean_pool.lock bash`, and exit that shell when finished. Only the quartic sign estimate has a kernel proof. The written studies use the stated analytical, geometric and prior-work inputs.
