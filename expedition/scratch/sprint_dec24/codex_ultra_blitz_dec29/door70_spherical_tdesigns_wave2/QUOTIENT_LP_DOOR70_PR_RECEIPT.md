# Quotient-LP Door 70 PR Receipt

Live PR: https://github.com/Foundation-0/quotient-lp-bounds/pull/44 (state: OPEN)
Repo: Foundation-0/quotient-lp-bounds
Branch: `feat/spherical-designs-high-strength`
Commit SHA: `06380c59c827da1294c3c5aee7d40668d15f4af8` (verified: live `headRefOid` matches local HEAD exactly)
Committed: 83 files under `studies/spherical-designs-high-strength/`, zero logs, caches, `.lake/`, `lake-manifest.json` or `__pycache__`.

## Lean 4.37.1 verification (exact committed bytes)

- Toolchain: `leanprover/lean4:v4.37.1` (`lean/lean-toolchain`), module `SphericalDesignsCert` (`lean/lakefile.toml`), imports only `Init`.
- `lake build` under `host_resource_guard.py --exec --pool lean --min-mem-gib 10`: "Build completed successfully (5 jobs)", guard RC=0.
- `lake env leanchecker --fresh --verbose SphericalDesignsCert` under the same guard: output "replaying SphericalDesignsCert with --fresh", `LEANCHECKER_RC=0`, guard RC=0.
- Theorem count: 58 (`theorem`/`lemma` declarations). Source grep: 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`.
- `.lake/` and `lake-manifest.json` deleted immediately after the pass; not committed.

## R4 parity receipt (not re-run; no .py or certificate file was modified)

- Receipt SHA (all three modes byte-identical): `7daf72b4197f6f8c7e7a6d6cc075286b43e96a91ea1b7a68af60e92cfbd89974`
- Modes: `-I -B`, `-I -O -B`, `-I -B -W error` -> PASS, three byte-identical proof and mutation receipts.
- `r4_run1.out`, `r4_run2.out` and the committed `R4.txt` are byte-identical (file SHA-256 `5a73350bced5f22cdb90e0bc186b22a8692d8357f2a72fd28984315582fa0c7d`).
- Mutations rejected: 211 (S2) + 161 (higher-sphere) + 25 (SIC) = 397 total, in each mode.

## SHA256SUMS

- 82 entries covering exactly the 82 committed files other than `SHA256SUMS` itself; `sha256sum -c SHA256SUMS` all OK after removal of the `lean/lake-manifest.json` entry.

## apros prose gate (live)

- Gate script: `~/.gemini/config/skills/apros/scripts/verify_apros_gate.py` (the path in the resume brief, `~/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py`, does not exist).
- Pre-post on staged `README.md`, `pr_title.txt`, `pr_body.md` with `--dupes --strict`: 0 failures, 0 warnings.
- Live re-check on `gh pr view 44` fetched title + body (byte-identical to the staged files) with `--dupes --strict`: 0 failures, 0 warnings, RC=0.
- Staged study files grepped clean for `/home/` paths, internal IDs (`Door *`, `META-*`, `CLOUD_*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), em dashes and `@`-mentions. Note: `REPORT.md`/`HIGHER.md`/`SIC.md` cite the same source URL once inline and once in the retrieval-record table (with UTC time and SHA-256 digest); that is citation plus retrieval record, not duplicate-reference filler, so those files were left byte-identical to the certified copies.

## Cleanup

- `$HOME/.cache/pr_stage/quotient-lp-door70` deleted (`rm -rf`) after the live PR verification.
- PR title: "feat(studies): exact spherical t-designs on S2/S3/S4 with 51 strict reductions, 5 algebraic SIC-POVMs and 58 Lean 4.37.1 theorems"
