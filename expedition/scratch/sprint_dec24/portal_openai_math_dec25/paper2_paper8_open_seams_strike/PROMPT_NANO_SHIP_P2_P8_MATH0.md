# Ship Audited Study to `Foundation-0/math0`: OpenAI Dec-25 Papers 2 & 8 Open Seams

You are a careful PR-shipping engineer. Your sole task is to apply the minor hygiene fixes from the cross-family audit and open ONE clean, CI-passing PR to `Foundation-0/math0`.

## Mandatory First Read (`SOP-24` External Writing Gate)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE editing any markdown or writing the PR body. All user-facing markdown files AND the PR body MUST pass:
`python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict`
with `0` violations (`0/0`), zero em-dashes (U+2014), zero `/home/` paths, and zero internal IDs (`Track S*`, `LPI-*`, `SOP-*`, `EXP-Q*`, `KG-*`, `CS-*`, `Why-Peel`, `Cross-Family Audit`).

## Source Material
- Audited deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/paper2_paper8_open_seams_strike/deliverable/`
- Audit verdict (read lines 1-41 for exact minor fixes): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/paper2_paper8_open_seams_strike/AUDIT_FLASH_VERDICT.md`

## Step-by-Step Procedure
1. **Fresh Clone & Repo Convention Check:**
   - Clone `Foundation-0/math0` cleanly into `/tmp/ship_math0_p2p8` (`gh repo clone Foundation-0/math0 /tmp/ship_math0_p2p8 -- --depth=20`).
   - Inspect existing directories (`ls`, `git log -n 8 --oneline`, and `.github/workflows/` if any) to match the exact directory convention used for recent studies (e.g. `studies/openai-dec25-p2-p8-seams/` or wherever recent studies live).
   - Create a fresh branch off `main`, e.g. `study/p2-p8-open-seams`.
2. **Copy Deliverable & Apply Audit Hygiene Fixes:**
   - Copy all files from `deliverable/` into the target study directory in `/tmp/ship_math0_p2p8`.
   - Note: check `extract.py` / `check.sh` — if `check.sh` references a local scratch TeX path that won't exist in CI or on another machine, make sure `verify_p2_p8_seams.py` and `replay_lean.sh` run cleanly standalone (do NOT leave `[REDACTED_SECRET:unix_home_path]/...` paths in ANY file in the PR, including `.py`, `.sh`, `.md`, `.json`, `.txt`! Grep the entire study folder for `/home/` and `shahid` — must be 0 matches!).
   - Fix `PAPER2_PAPER8_SEAMS_REPORT.md` lines ~50, 271, 340, 423, 425 (and scan all `.md` files):
     - Replace `[REDACTED_SECRET:unix_home_path]/Projects/siliquant/...` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/siliconcordat-weft/...` with clean public conceptual descriptions (no machine paths, no internal repo/project names like `SiliQuant`/`Weft` unless publicly linked, and remove `Why-Peel`, `Cross-Family Audit` codenames).
     - Ensure honest Law-4 scope statements stay intact verbatim (P2 proved relative to the paper's stated inputs; P8 generator gluing remains an open obstruction; Walsh fixed-sign lifting theorem proved with $2^k-k-1$ coboundary bits and $2N$ affine lifts).
   - Check `README.md`, `FINDINGS.md`, `PAPER2_PAPER8_SEAMS_REPORT.md` with `verify_apros_gate.py <file> --dupes --strict` until every single one passes `0/0`.
   - Also check `source_lines.txt` (147 KB) — verify it contains zero `/home/` paths and zero secrets, and verify whether `verify_p2_p8_seams.py` depends on `source_lines.txt` (keep it if required for exact digest replay, otherwise verify!).
3. **Re-Verify & Re-Seal Checksums:**
   - Run 3-mode Python parity inside the PR study directory:
     - `python3 -I -B verify_p2_p8_seams.py`
     - `python3 -I -O -B verify_p2_p8_seams.py`
     - `python3 -I -B -W error verify_p2_p8_seams.py`
     confirming exit 0 and byte-identical output/receipt.
   - Verify 0 bare `assert`s in all `.py` files.
   - Run Lean verification (`./replay_lean.sh` or `lean` + `$HOME/.local/bin/leanchecker --fresh`) and confirm exit 0 and zero `sorry`/`axiom`/`native_decide`/`unsafe`.
   - Regenerate `SHA256SUMS` covering all files in the study directory (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits 0!
   - Confirm `grep -rn "/home/\|shahid\|LPI-\|SOP-\|Track S\|Why-Peel" <study_dir>` returns ZERO matches!
4. **Commit, Push, Open PR & Verify Live:**
   - Draft the PR body in `/tmp/ship_math0_p2p8_pr_body.md` following `apros` (Raz's concise, grounded technical voice; exact results, verification counts, scope caveats, zero em-dashes, and ending with the exact footer on its own line: `> Automated posting by agentic team with human oversight.`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/ship_math0_p2p8_pr_body.md --dupes --strict` -> MUST be `0/0`!
   - Commit, push branch to `origin`, open PR with `gh pr create --repo Foundation-0/math0 --base main --head study/p2-p8-open-seams ...`.
   - Fetch the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/live_pr_body.md` and run `verify_apros_gate.py /tmp/live_pr_body.md --dupes --strict` -> confirm `0/0`!
   - Check CI runs (`gh pr checks <num> --repo Foundation-0/math0`, waiting briefly if checks are queued, max 90s).
   - Remove `/tmp/ship_math0_p2p8`, `/tmp/ship_math0_p2p8_pr_body.md`, and `/tmp/live_pr_body.md` before finishing.
5. **Write Receipt:**
   Write a concise shipping receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/paper2_paper8_open_seams_strike/NANO_SHIP_MATH0_RECEIPT.md`
   containing: PR URL, branch name, commit SHA, target path, `SHA256SUMS` count, 3-mode parity result, Lean replay result, `apros` local + live read-back results (`0/0`), and CI status.
