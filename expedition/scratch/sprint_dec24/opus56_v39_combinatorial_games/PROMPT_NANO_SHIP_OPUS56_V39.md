You are shipping a fully verified, audited pure-mathematics study as a Ready (non-draft) PR to `[REDACTED_SECRET:private_org_ref]`.

EXECUTION RULE (CRITICAL):
- NEVER call `self.wait` or sleep/poll inside loops longer than bounded `gh pr checks --watch`! Run synchronous bash commands cleanly.
- ALWAYS keep `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`.
- NEVER modify the read-only source deliverable directory! Copy it into a clean temporary clone `/tmp/ship_cgt_definition_pr` and delete `/tmp/ship_cgt_definition_pr` + `/tmp/pr_*cgt*.md` when done.

SOURCE DELIVERABLE (READ-ONLY):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v39_combinatorial_games/deliverable/`

TARGET REPO & BRANCH:
- Repo: `[REDACTED_SECRET:private_org_ref]` (base `main`)
- Branch: `studies/combinatorial-games-nimbers-dyadics`
- Target path inside repo: `studies/combinatorial-games-nimbers-dyadics/`
- PR type: Ready (non-draft), matching `[REDACTED_SECRET:private_org_ref]#61`–`#63`.
- Author: `shahid arifuddin <shahid@askaconsult.com>` (`git config user.name "shahid arifuddin"` and `git config user.email "shahid@askaconsult.com"`). ZERO `Co-Authored-By` trailers!
- Commit title: `Add exact Lean 4.37.1 combinatorial games, nimbers and dyadics study`

MANDATORY PRE-PUSH CHECKLIST:
1. Clone `https://github.com/[REDACTED_SECRET:private_org_ref].git` (or via `gh repo clone [REDACTED_SECRET:private_org_ref] /tmp/ship_cgt_definition_pr -- --depth 1`), create branch `studies/combinatorial-games-nimbers-dyadics` off `origin/main`.
2. Copy all files from the source deliverable into `studies/combinatorial-games-nimbers-dyadics/` (preserving dotfiles like `.gitignore`, verifying ZERO `.lake/`, ZERO `__pycache__/`, ZERO `.pyc`, ZERO `.log`).
3. Verify inside `studies/combinatorial-games-nimbers-dyadics/`:
   - `sha256sum -c SHA256SUMS` exits 0 (`22/22 OK`), and `git status` shows all 23 files (22 hashed + `SHA256SUMS`) staged cleanly with none silently gitignored!
   - Grep all files in `studies/combinatorial-games-nimbers-dyadics/` for forbidden patterns: `/home/`, `/Users/`, em dashes (`—`), internal IDs (`OPUS56`, `V39`, `Track S`, `EXP-Q`, `LPI-`, `SOP-`, `CS-`, `AUDIT-`), model/vendor/CLI/agent names. Must be ZERO.
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR body!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/combinatorial-games-nimbers-dyadics/README.md studies/combinatorial-games-nimbers-dyadics/FINDINGS.md --dupes --strict` -> must be `0/0`.
4. Draft a crisp, direct PR description in Raz's voice to `/tmp/pr_body_cgt.md`:
   - ZERO em dashes (`—`), ZERO stock openings, ZERO internal IDs, ZERO host paths, ZERO model/vendor/CLI names.
   - Summarize the five unified formal pillars (`422` public `Init`-only Lean 4.37.1 theorems, `30` axiom-free, `0` forbidden axioms, `lake build --wfail` 0 warnings, `leanchecker --fresh` exit 0): Sprague-Grundy + Bouton, full Conway Nim-product `⊗` field laws on all natural numbers + exact closure (`m = 0` or `m = 2^k`) and field (`n = 2^(2^k)`) classifications, subtraction-game periodicity & zero-float Wythoff Beatty theorem with explicit reply move, Conway partizan order/group laws + dyadics + simplicity + number avoidance + every all-small game `< 1/2^n`, and verified certificate kernel with `824/824` Lean==Python exact fault-code parity (3-mode byte-identical stdlib Python, negative controls & tamper resistance).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr_body_cgt.md --dupes --strict` -> MUST be `0/0` BEFORE creating the PR!
5. Commit, push branch, and create the Ready PR with `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head studies/combinatorial-games-nimbers-dyadics --title "Add exact Lean 4.37.1 combinatorial games, nimbers and dyadics study" --body-file /tmp/pr_body_cgt.md`.
6. LIVE VERIFICATION:
   - Read back the live PR body (`gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > /tmp/pr_live_cgt.md`) and run `verify_apros_gate.py /tmp/pr_live_cgt.md --dupes --strict` -> MUST be `0/0`!
   - Wait for CI checks (`gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref] --watch` or bounded check until complete) and confirm 100% green (`verify` PASS, exit 0)!
7. CLEANUP & RECEIPT:
   - Remove `/tmp/ship_cgt_definition_pr`, `/tmp/pr_body_cgt.md`, `/tmp/pr_live_cgt.md`.
   - Write concise receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v39_combinatorial_games/NANO_SHIP_OPUS56_V39_RECEIPT.md`
     with PR number, URL, branch, commit SHA, file/SHA256SUMS counts, hygiene zeros, `apros 0/0` staged & live read-back, CI check summary, and temp cleanup confirmation.
