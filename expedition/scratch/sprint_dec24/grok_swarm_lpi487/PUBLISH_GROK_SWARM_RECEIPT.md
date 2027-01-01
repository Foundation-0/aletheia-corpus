# Publish receipt: ahrazzle/grok-swarm

## Repository

- URL: https://github.com/ahrazzle/grok-swarm
- Branch: `main`
- Commit SHA: `7c187f59f81826df5699df0ee4bf7016a5e0256d`
- Commit message: `Initial release: native multi-agent swarm mode for xai-org/grok-build`
- Commit author: Silicon Concordat <noreply@siliconcordat.dev> (mirrors ahrazzle/vibe-swarm)
- Visibility: public
- Description: "Native multi-agent swarm mode for xai-org/grok-build, interoperable with vibe-swarm"

## Tracking issue

- URL: https://github.com/ahrazzle/grok-swarm/issues/1
- Title: "Swarm rollout, verification receipts, and live research log"

## Hygiene audit (pre-publish, on grok_swarm_repo/)

- Secrets: none found (credential-pattern grep clean; `xai-` hits were crate names in the Rust patch, not keys)
- Host paths (`/home/<user>`): none found
- Internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `Track S*`): none found
- Unintended files: no `__pycache__`, no `.pyc`; `.ruff_cache/`, `.git/`, `R4_PARITY.json` and `LIVE_SMOKE_RECEIPT.json` excluded from the push (gitignored / excluded at staging)

## README fixes applied before publish

- Backticked `@coordinator` and `@all` (A6 at-mention failures)
- Split two paragraphs over 420 characters (A8 warnings)

## Test verification

- Command: `python3 -I -B tests/run_r4.py` (run inside `grok_swarm_repo/`)
- Exit code: `0`
- Output: `PASS 3 modes x 2 suites, identical stdout per suite, empty stderr`
- R4 SHA-256 receipts: identical across all 3 modes per suite
  - `verify_grok_swarm.py`: `7624ba3c4eb22e40f97621b84a4cae03c354634cfcc5112ea37b5e5a2f304d4c`
  - `mutate_grok_swarm.py`: `5149e25e04732f342bb5eb4f85c89c2b908a086ca84b7b84e4a8e8726e0f678b`

## Prose gate results (verify_apros_gate.py --dupes --strict)

Local files, pre-publish:

- `README.md`: PASS, 0 failure(s), 0 warning(s)
- `upstream_patch/README.md`: PASS, 0 failure(s), 0 warning(s)
- `/tmp/grok_swarm_issue1.md`: PASS, 0 failure(s), 0 warning(s)

Live read-back from GitHub, post-publish:

- `README.md` (via `gh api repos/ahrazzle/grok-swarm/contents/README.md`):

  ```
  PASS /tmp/live_readme.md
  summary: 0 failure(s), 0 warning(s)
  ```

  Live README byte-identical to the staged file.

- Issue #1 body (via `gh issue view 1 -R ahrazzle/grok-swarm --json body`):

  ```
  PASS /tmp/live_issue1.md
  summary: 0 failure(s), 0 warning(s)
  ```

  Live body identical to the gated draft (GitHub appends one trailing newline).
