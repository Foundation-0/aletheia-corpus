# NANO SHIP RECEIPT: LPI-405 hybrid graph/ML transfer study

- PR: https://github.com/Moissanite-Labs/weft-loom/pull/73 (#73)
- Repo: Moissanite-Labs/weft-loom, base `main`
- Branch: `study/hybrid-graph-layer-transfer`
- Commit SHA: 9ff6ba51c44d97e02684ab64ae6eaa8612ad4302
- Target path: `studies/hybrid-graph-layer-transfer/`
- File count: 44 (43 checksummed + SHA256SUMS itself)
- Staged `SHA256SUMS`: 43/43 OK, 0 failures
- Forbidden content scan: 0 `/home/` paths, 0 internal IDs, 0 em-dashes, 0 `.lake/`/`__pycache__`/`.pyc`/`.html`
- Staged file apros gate (FINDINGS.md, README.md, HYBRID_GRAPH_TRANSFER_REPORT.md): 0 failures, 0 warnings each
- PR body draft apros gate (`--dupes --strict`): 0 failures, 0 warnings
- PR body live read-back gate (`--dupes --strict`): 0 failures, 0 warnings; body byte-identical to draft (trailing newline normalised by GitHub)

## Live CI (all pass)

| Check | Result |
|:--|:--|
| CodeQL / Analyze (actions) | pass |
| CodeQL / Analyze (c-cpp) | pass |
| CodeQL / Analyze (javascript-typescript) | pass |
| CodeQL / Analyze (python) | pass |
| CodeQL | pass |
| audit-ledger-tooling | pass |
| indexes | pass |
| siliconcordat-cut-bundle | pass |

## Cleanup

- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi405/` removed completely (verified absent).
- Source deliverable re-verified after shipping: `sha256sum -c SHA256SUMS` 43/43 OK, untouched.
