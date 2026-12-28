# Post receipt: RTX 3080 replay comment on Moissanite-Labs/kernels#64

**Posted and verified on 27 December 2026, 17:31 UTC.**

## Live comment

| Item | Value |
|---|---|
| URL | https://github.com/Moissanite-Labs/kernels/pull/64#issuecomment-8126280373 |
| Comment ID | `8126280373` |
| Repository | `Moissanite-Labs/kernels`, PR #64 |
| Posted from | `COMMENT_KERNELS64_RTX3080.md` via `gh pr comment 64 --body-file` |
| SHA-256 of posted comment body | `50e23551d12ad832e949aa5d75f2b38a1c2cde0a445ab9ccec07d64264f6336d` |

## Pre-post gate checks (fail-closed)

| Check | Result |
|---|---|
| `verify_apros_gate.py --dupes --strict` on staged comment | PASS, exit 0, **0 failure(s), 0 warning(s)** |
| Disclosure footers in staged comment | 0 |
| Internal tracking IDs (`LPI-`, `SOP-`, `V19`, `Track S`, `CS-`, `K-06`, `AUDIT-`) | 0 |
| `/home/` paths | 0 |
| Em-dashes (`—`) | 0 |
| Model/vendor/CLI names | 0 |
| Staged SHA-256 vs hardware receipt | match (`50e23551...`) |
| Thread footer check (live PR body + comments) | PR body already contains 1 disclosure footer; 0 in comments. Posting without a footer satisfies once-per-thread with zero duplicates. |

## Live read-back verification

| Check | Result |
|---|---|
| Fetch via `gh api repos/Moissanite-Labs/kernels/issues/comments/8126280373` | success |
| `verify_apros_gate.py --dupes --strict` on live body | PASS, exit 0, **0 failure(s), 0 warning(s)** |
| Live body vs staged file | byte-identical (`cmp` clean) |
| SHA-256 of live body | `50e23551d12ad832e949aa5d75f2b38a1c2cde0a445ab9ccec07d64264f6336d` (matches staged) |

Note: a first read-back through `gh api --jq .body` showed one extra trailing newline; that was a `jq` output artifact. Re-fetching the raw JSON field bytes confirmed the stored body is byte-identical to the staged file.

## Cleanup

Temporary directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/post_k64_rtx3080/` removed; existence check confirmed gone.
