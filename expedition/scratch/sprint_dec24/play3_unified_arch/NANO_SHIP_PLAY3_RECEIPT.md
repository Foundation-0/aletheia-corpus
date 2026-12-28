# NANO_SHIP_PLAY3 Receipt

## Part 1: PR in Moissanite-Labs/weft-loom

- **PR URL:** https://github.com/Moissanite-Labs/weft-loom/pull/87
- **State:** OPEN, READY (not draft)
- **Branch:** `experiments/typed-graph-depth-2026-12` (new, did not exist remotely)
- **Commits:**
  - `1a3ece1a1c167468d1724aabd47aec417ecd11e4` — Add typed graph memory and adaptive depth pilot on RTX 3080
  - `f3e3e3f7e5975231f538f453c5568de02bf28767` — Index typed-graph-depth-2026-12 experiment record (head)
- **Author/committer:** `shahid arifuddin <shahid@askaconsult.com>` on both commits (author = committer). Zero `Co-Authored-By` trailers.
- **Pre-flight:** `sha256sum -c SHA256SUMS` 109/109 OK (re-verified after copy into repo, 109/109). 0 weight/model files (`.safetensors/.bin/.pt/.pth/.gguf/.npz`), 0 `__pycache__`/`.pyc`. `git diff --cached --check` clean.
- **Live apros score (PR body):** `verify_apros_gate.py --dupes --strict` → 0 failures, 0 warnings (fetched live via `gh pr view 87 --json body`).
- **CI + CodeQL:** 100% PASS, all 8 checks green:
  - Analyze (actions) — pass
  - Analyze (c-cpp) — pass
  - Analyze (javascript-typescript) — pass
  - Analyze (python) — pass
  - CodeQL — pass
  - audit-ledger-tooling — pass
  - indexes — pass
  - siliconcordat-cut-bundle — pass
- **Note:** the first CI run failed `indexes` because `experiments/README.md` had no row linking the new experiment folder. Fixed by adding the index row (commit `f3e3e3f`); re-run is fully green.

## Part 2: orda-aska M1 Max Convergence Directive

- **No existing** open orda-aska / M1 Max tracking issue found in `Moissanite-Labs/weft-loom`, so a new issue was opened.
- **Issue URL:** https://github.com/Moissanite-Labs/weft-loom/issues/88
- **Title:** "Apple Silicon M1 Max follow-up: unified graph memory and adaptive depth pilot"
- **State:** OPEN
- **PR link:** one plain-language line appended linking https://github.com/Moissanite-Labs/weft-loom/pull/87
- **Live apros score (posted body):** `verify_apros_gate.py --dupes --strict` on the live fetched body → 0 failures, 0 warnings. Zero em dashes, zero internal IDs.

## Cleanup

- Temp clone `/tmp/tmp.lkUQxD6GeO` removed.
- `/tmp/m1_post.md` and temporary live-body files removed.
