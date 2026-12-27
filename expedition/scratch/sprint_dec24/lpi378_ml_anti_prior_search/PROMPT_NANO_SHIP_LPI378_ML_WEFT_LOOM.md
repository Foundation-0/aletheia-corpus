# Ship Audited Study to `Moissanite-Labs/weft-loom`: Blind-Primitive 1-Bit Local Update-Rule Discovery

You are a careful PR-shipping engineer. Your sole task is to open ONE clean, CI-passing PR to `Moissanite-Labs/weft-loom` containing our audited blind-primitive 1-bit local learning study.

## Mandatory First Read (`SOP-24` External Writing Gate)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing the PR body or editing any markdown. All user-facing markdown files AND the PR body MUST pass:
`python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict`
with **0 failures**, zero em-dashes (U+2014), zero `/home/` paths, and zero internal IDs (`LPI-*`, `Track S*`, `SOP-*`, `CS-*`, `EXP-*`, `KG-*`).

## Source Material
- Audited deliverable (`PASS`, 21/21 checksums, 25/25 Lean theorems, 0 bare asserts, 7/7 apros PASS):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_ml_anti_prior_search/deliverable/`
- Audit verdict:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_ml_anti_prior_search/AUDIT_FLASH_VERDICT.md`

## Step-by-Step Procedure
1. **Fresh Clone & Repo Convention Check:**
   - Clone `Moissanite-Labs/weft-loom` cleanly into `/tmp/ship_weft_loom_1bit` (`gh repo clone Moissanite-Labs/weft-loom /tmp/ship_weft_loom_1bit -- --depth=20`).
   - Inspect existing directories (`ls`, `git log -n 10 --oneline`, `.github/workflows/`) to match the exact directory convention used for studies in `Moissanite-Labs/weft-loom` (e.g. `studies/blind-primitive-1bit-local-learning/`).
   - Create a fresh branch off `main`: `study/blind-primitive-1bit-local-learning`.
2. **Copy Deliverable Cleanly (ZERO Build Caches / Binary Blobs):**
   - Copy all sealed files from `deliverable/` into the target study directory.
   - Ensure NO `.lake/` directory, NO `.olean` build outputs, NO `__pycache__/`, and NO compiled C++ binaries are committed (only source, Lean files, JSON receipts, and markdown covered by `SHA256SUMS`).
   - Run `sha256sum -c SHA256SUMS` inside the target study directory -> confirm `21/21 OK`!
   - Grep the entire target study directory for `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, and em-dashes `\u2014` -> MUST be 0 matches!
   - Run `verify_apros_gate.py <file> --dupes --strict` on all 7 markdown files (`README.md`, `FINDINGS.md`, `METHODS.md`, `PROTOCOL.md`, `CONFIRMATION.md`, `REPRODUCE.md`, `WHY_PEEL_AND_THEOREMS.md`) -> confirm 0 failures on all 7!
3. **Re-Verify Python Parity (3 Modes) & Lean Check:**
   - Run `verify_exact_q.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` -> confirm exit 0 and byte-identical output!
   - Confirm 0 bare `assert`s in all `.py` files.
   - Check if any CI workflow runs Python tests across `studies/` and make sure our new folder passes cleanly (do NOT leave `lean/.lake/` untracked or committed after any verification!).
4. **Commit, Push, Open PR & Verify Live:**
   - Draft the PR body in `/tmp/ship_weft_loom_1bit_pr_body.md` following `apros` (Raz's grounded, direct voice; clear summary of the blind search across 2,084 programs, 91.44% vs gated SGD 86.80% / Adam 88.68% / CHL 88.02% / FA 88.57% with exact Holm p-values, the exposed straight-through derivative gate pathology where ungated SGD hits 92.16%, honest scope boundaries on master weights/parity/direct 1-bit writes, 25 Lean theorems + 91,520 scalar & 176 binary trajectory exact integer checks; zero em-dashes; ending with `> Automated posting by agentic team with human oversight.` on its own line).
   - Verify `verify_apros_gate.py /tmp/ship_weft_loom_1bit_pr_body.md --dupes --strict` -> 0 failures!
   - Commit, push branch to `origin`, open PR with `gh pr create --repo Moissanite-Labs/weft-loom --base main --head study/blind-primitive-1bit-local-learning ...`.
   - Fetch the live PR body via `gh pr view <num> --repo Moissanite-Labs/weft-loom --json body --jq .body > /tmp/live_weft_loom_pr_body.md` and run `verify_apros_gate.py /tmp/live_weft_loom_pr_body.md --dupes --strict` -> confirm 0 failures!
   - Check CI status (`gh pr checks <num> --repo Moissanite-Labs/weft-loom`, wait up to 90s if queued).
   - Remove `/tmp/ship_weft_loom_1bit`, `/tmp/ship_weft_loom_1bit_pr_body.md`, and `/tmp/live_weft_loom_pr_body.md` before finishing.
5. **Write Receipt:**
   Write a concise shipping receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_ml_anti_prior_search/NANO_SHIP_WEFT_LOOM_RECEIPT.md`
   containing: PR URL, branch, commit SHA, target path, `SHA256SUMS` count, 3-mode parity, `apros` local + live read-back results, and CI status.
