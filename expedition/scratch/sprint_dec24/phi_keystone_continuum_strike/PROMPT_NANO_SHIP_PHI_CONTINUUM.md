# Ship Audited Study to `Foundation-0/continuum`: Golden-Ratio ($\varphi$) Keystone Continuum Study

You are a careful PR-shipping engineer. Your sole task is to fix the 5 prose/hygiene violations caught by the cross-family audit and open ONE clean, CI-passing PR to `Foundation-0/continuum`.

## Mandatory First Read (`SOP-24` External Writing Gate)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE editing any markdown or writing the PR body. Every user-facing markdown file (`README.md`, `FINDINGS.md`, `DESIGN.md`, `PHI_KEYSTONE_CONTINUUM_REPORT.md`) AND the PR body MUST pass:
`python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict`
with **0 failures** (`0/0` errors; also split any paragraphs exceeding 420 chars where practical so warnings are minimal/zero), zero em-dashes (U+2014), zero `/home/` paths, and zero internal IDs (`LPI-*`, `Track S*`, `SOP-*`, `CS-*`, `EXP-*`).

## Source Material
- Audited deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone_continuum_strike/deliverable/`
- Audit verdict with exact line numbers to fix: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone_continuum_strike/AUDIT_FLASH_VERDICT.md`

## Step-by-Step Procedure
1. **Fresh Clone & Repo Convention Check:**
   - Clone `Foundation-0/continuum` cleanly into `/tmp/ship_continuum_phi_keystone` (`gh repo clone Foundation-0/continuum /tmp/ship_continuum_phi_keystone -- --depth=20`).
   - Inspect existing directories (`ls`, `git log -n 8 --oneline`, `.github/workflows/`) to match the exact directory convention used for studies in `Foundation-0/continuum` (e.g., `studies/phi-keystone-continuum/` or wherever existing studies live).
   - Create a fresh branch off `main`: `study/phi-keystone-continuum`.
2. **Copy Deliverable & Fix All 5 Blocking Hygiene Items:**
   - Copy all files from `deliverable/` into the target study directory.
   - Fix all 5 blocking items identified in `AUDIT_FLASH_VERDICT.md`:
     1. `README.md:10` — replace the absolute `[REDACTED_SECRET:unix_home_path]/...` path with a relative path (e.g. `cd studies/phi-keystone-continuum`).
     2. `PHI_KEYSTONE_CONTINUUM_REPORT.md:9` — remove `[REDACTED_SECRET:unix_home_path]/Projects/` host path.
     3. `PHI_KEYSTONE_CONTINUUM_REPORT.md:45,46` — replace em-dashes (U+2014) in the table rows with clean ASCII.
     4. `PHI_KEYSTONE_CONTINUUM_REPORT.md:251` — remove internal ID `SOP-25/27`.
     5. Scan ALL files in the study directory (`grep -rn "/home/\|shahid\|LPI-\|SOP-\|Track S\|CS-\|EXP-Q" <study_dir>`) — MUST return **0 matches**!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, `DESIGN.md`, and `PHI_KEYSTONE_CONTINUUM_REPORT.md` — confirm **0 failures** on every single file!
3. **Re-Verify Code, Lean & Checksums:**
   - Run `bash replay_python.sh` AND verify 3-mode parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) exits 0 with byte-identical output matching `receipt.json` and 0 bare `assert`s.
   - Run `bash replay_lean.sh` (and verify Lean 4 + `$HOME/.local/bin/leanchecker --fresh` exit 0, 34 theorems, zero `sorry`/`axiom`/`native_decide`/`unsafe`).
   - Regenerate `SHA256SUMS` covering all files in the study directory (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits 0!
4. **Commit, Push, Open PR & Verify Live:**
   - Draft the PR body in `/tmp/ship_continuum_phi_pr_body.md` following `apros` (Raz's grounded, direct voice; clear 3-way breakdown of verified advantages, tradeoffs/obstructions, and falsified numerology; exact theorem & control counts; zero em-dashes; ending with `> Automated posting by agentic team with human oversight.` on its own line).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/ship_continuum_phi_pr_body.md --dupes --strict` -> MUST pass with 0 failures!
   - Commit, push branch to `origin`, open PR with `gh pr create --repo Foundation-0/continuum --base main --head study/phi-keystone-continuum ...`.
   - Read back the live PR body via `gh pr view <num> --repo Foundation-0/continuum --json body --jq .body > /tmp/live_phi_pr_body.md` and run `verify_apros_gate.py /tmp/live_phi_pr_body.md --dupes --strict` -> confirm 0 failures!
   - Check CI runs (`gh pr checks <num> --repo Foundation-0/continuum`, wait briefly up to 90s if queued).
   - Remove `/tmp/ship_continuum_phi_keystone`, `/tmp/ship_continuum_phi_pr_body.md`, and `/tmp/live_phi_pr_body.md` before finishing.
5. **Write Receipt:**
   Write a concise receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone_continuum_strike/NANO_SHIP_CONTINUUM_RECEIPT.md`
   containing: PR URL, branch, commit SHA, target path, `SHA256SUMS` count, Python 3-mode parity, Lean fresh kernel replay, `apros` local + live read-back results, and CI status.
