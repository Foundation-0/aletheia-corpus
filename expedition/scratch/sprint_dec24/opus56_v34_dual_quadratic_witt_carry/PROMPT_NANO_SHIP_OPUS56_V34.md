You are shipping a fully verified, audited pure-mathematics study as a Draft PR to `Foundation-0/math0`.

EXECUTION RULE (CRITICAL):
- NEVER call `self.wait` or sleep/poll inside loops longer than bounded `gh pr checks --watch`! Run synchronous bash commands cleanly.
- ALWAYS keep `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`.
- NEVER modify the read-only source deliverable directory! Copy it into a clean temporary clone `/tmp/ship_witt_carry_math0_pr` and delete `/tmp/ship_witt_carry_math0_pr` + `/tmp/pr_*witt_carry*.md` when done.

SOURCE DELIVERABLE (READ-ONLY):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/deliverable/`

TARGET REPO & BRANCH:
- Repo: `Foundation-0/math0` (base `main`)
- Branch: `studies/witt-carry-dual-quadratic-sieve`
- Target path inside repo: `studies/witt-carry-dual-quadratic-sieve/`
- PR type: Draft (`--draft`), matching `Foundation-0/math0#433` and `#434`.
- Author: `shahid arifuddin <shahid@askaconsult.com>` (`git config user.name "shahid arifuddin"` and `git config user.email "shahid@askaconsult.com"`). ZERO `Co-Authored-By` trailers!
- Commit title: `Add dual quadratic Witt carry sieve and exotic kernel study`

MANDATORY PRE-PUSH CHECKLIST:
1. Clone `Foundation-0/math0` (`gh repo clone Foundation-0/math0 /tmp/ship_witt_carry_math0_pr -- --depth 1`), create branch `studies/witt-carry-dual-quadratic-sieve` off `origin/main`.
2. Copy all files from the source deliverable into `studies/witt-carry-dual-quadratic-sieve/` (preserving dotfiles if any, verifying ZERO `.lake/`, ZERO `__pycache__/`, ZERO `.pyc`, ZERO `.log`).
3. Verify inside `studies/witt-carry-dual-quadratic-sieve/`:
   - `sha256sum -c SHA256SUMS` exits 0 (`21/21 OK`), and `git status` shows all 22 files (21 hashed + `SHA256SUMS`) staged cleanly with none silently gitignored!
   - Grep all files in `studies/witt-carry-dual-quadratic-sieve/` for forbidden patterns: `/home/`, `/Users/`, em dashes (`—`), internal IDs (`OPUS56`, `V34`, `Track S`, `EXP-Q`, `LPI-`, `SOP-`, `CS-`, `AUDIT-`), model/vendor/CLI/agent names. Must be ZERO.
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR body!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/witt-carry-dual-quadratic-sieve/README.md studies/witt-carry-dual-quadratic-sieve/FINDINGS.md --dupes --strict` -> must be `0/0`.
4. Draft a crisp, direct PR description in Raz's voice to `/tmp/pr_body_witt_carry.md`:
   - ZERO em dashes (`—`), ZERO stock openings, ZERO internal IDs, ZERO host paths, ZERO model/vendor/CLI names.
   - Summarize honestly: `93` `Init`-only Lean 4.37.1 theorems (`lake build --wfail` 0 warnings, `leanchecker --fresh` exit 0, `0` forbidden axioms) proving carry-pairing linearity (`carry_pairing_linear`), lift congruence (`phi_congr`), universal order-2 collapse for all `Delta`, and order-3 universal collapse for `Delta <= 3`; exact dual sieve across `2,064,755` dual tensors (order-3 and order-4 shapes at `p = 2, 3, 5`) with `0` carry separations; genuine exotic relation witnesses strictly outside the fibre-relation span (`L = 0000000001101011` on `2x2x2x2 p=2` with `|S| = 9`, `dim K = 2`, `dim R = 0`, and `2x2x3x3 p=2` with `|S| = 81`, `dim K = 59`, `dim R = 55`, both `0` hits); independent zero-shared-code verifier `src/verify.py` byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`; and explicit open boundaries (`order-3 Delta >= 4`, `order >= 4`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr_body_witt_carry.md --dupes --strict` -> MUST be `0/0` BEFORE creating the PR!
5. Commit, push branch, and create the Draft PR with `gh pr create --draft --repo Foundation-0/math0 --base main --head studies/witt-carry-dual-quadratic-sieve --title "Add dual quadratic Witt carry sieve and exotic kernel study" --body-file /tmp/pr_body_witt_carry.md`.
6. LIVE VERIFICATION:
   - Read back the live PR body (`gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr_live_witt_carry.md`) and run `verify_apros_gate.py /tmp/pr_live_witt_carry.md --dupes --strict` -> MUST be `0/0`!
   - Wait for CI + CodeQL checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) and confirm 100% green (`Analyze (actions)`, `Analyze (python)`, `CodeQL` PASS, exit 0)!
7. CLEANUP & RECEIPT:
   - Remove `/tmp/ship_witt_carry_math0_pr`, `/tmp/pr_body_witt_carry.md`, `/tmp/pr_live_witt_carry.md`.
   - Write concise receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/NANO_SHIP_OPUS56_V34_RECEIPT.md`
     with PR number, URL, branch, commit SHA, file/SHA256SUMS counts, hygiene zeros, `apros 0/0` staged & live read-back, CI+CodeQL check summary, and temp cleanup confirmation.
