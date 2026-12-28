# Ship `studies/packing-gyro-fab-ml-transfer/` to `Moissanite-Labs/weft-loom` (PR #38)

You are shipping a pre-verified, blinded-audit-passed (`7/7 PASS`, `0` defects) deliverable directory into `Moissanite-Labs/weft-loom` as a clean Pull Request.

## Inputs (Read Only — Do NOT modify source!)
- Source deliverable directory:
  `$HOME/Projects/expedition/scratch/sprint_dec24/lpi410_v19_packing_gyro_fab_ml_transfer/deliverable/`
- Blinded audit verdict (for facts/counts only; do NOT copy model/vendor/CLI names or internal IDs into the PR!):
  `$HOME/Projects/expedition/scratch/sprint_dec24/lpi410_v19_packing_gyro_fab_ml_transfer/AUDIT_FLASH_LPI410_VERDICT.md`
- Mandatory external writing skill (READ FIRST):
  `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Output Receipt
- Write `$HOME/Projects/expedition/scratch/sprint_dec24/lpi410_v19_packing_gyro_fab_ml_transfer/NANO_SHIP_LPI410_RECEIPT.md`

## Exact Steps
1. **Verify Source Integrity (Read-Only):**
   - In source deliverable, confirm `sha256sum -c SHA256SUMS` reports `49/49 OK`, `find . -type f | wc -l` is `50`, and there are `0` `.lake/`, `__pycache__/`, `.pyc`, or `.html` files.
   - Verify `README.md`, `FINDINGS.md`, `REPORT.md` each pass:
     `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict` (`0 failure(s), 0 warning(s)`).
2. **Fresh Clone & Branch in SSD Temp Dir:**
   - Create `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi410/` and clone `Moissanite-Labs/weft-loom` (`gh repo clone Moissanite-Labs/weft-loom ...`).
   - Create branch `feat/packing-gyro-fab-ml-transfer` from `origin/main`.
   - Copy the entire deliverable cleanly into `studies/packing-gyro-fab-ml-transfer/` (preserve executable bits on `.sh` if any, verify `49/49 OK` inside `studies/packing-gyro-fab-ml-transfer/` via `sha256sum -c SHA256SUMS`, confirm `TOTAL_FILES=50` and `0` `.lake/`/`__pycache__/`).
   - Check `git status` shows ONLY `studies/packing-gyro-fab-ml-transfer/` (do NOT touch existing repo files or CI workflows).
3. **Draft PR Title & Body (`apros 0/0` STRICT):**
   - Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Reference the companion pure-math PR `[[REDACTED_SECRET:private_org_ref]#59](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/59)`.
   - Report exact verified counts from `deliverable/README.md` and `deliverable/FINDINGS.md`:
     - `489` `Init`-only Lean 4.37.1 theorems (`454` reused from the `[REDACTED_SECRET:private_org_ref]#59` companion library + `35` new transfer theorems, `40` axiom-free; `lake build --wfail` and fresh kernel replay `rc=0`)
     - `20` contrasts across `16` paired seeds (`18/20` Holm rejections; `202` left / `102` right / `16` tie; `45,492` exact CSV rows; 3-mode Python determinism `-I -B`, `-I -O -B`, `-I -B -W error`)
     - Key concrete findings & reversals (golden-ratio online indexing beating 3 schedules `16/16` yet reversing `16/16` when count is known; $A_2/\mathbb{Z}^2$ `14/16` and $D_4/\mathbb{Z}^4$ `16/16` vs scalar winning `16/16` sparse blocks and FCC beating BCC `12/16` against the density-order forecast at adjusted $p = 2517/16384$; 6-contact lattice beating 8-contact BCC `531` vs `630` of `1,024` guards; `496/496` explicit trials raising energy vs midpoint conserving; middle axis flipping `16/16` and summable damping stalling; additive-vs-reductive model editing strictly separating `26`, `13`, and `38`-entry targets with 2nd-round pruning tying 1st `16/16`)
     - Honest scope (`N0`/`N1`, synthetic CPU-only benchmarks, no real LLM weights or GPU claims).
   - End the PR body with the once-per-thread footer on its own final line:
     `> Automated posting by agentic team with human oversight.`
   - **STRICT BANS:** Zero internal IDs (`LPI-`, `V19`, `SOP-`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`), zero `/home/` paths, zero em-dashes (`—`), zero model/vendor/CLI names.
   - Save body to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi410/PR_BODY.md` and run:
     `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi410/PR_BODY.md --dupes --strict`
     Iterate until **`0 failure(s), 0 warning(s)`**!
4. **Commit, Push, Open PR, Live Read-Back & CI Verification:**
   - Commit with a clean message (no internal IDs, no model/CLI names) and push `feat/packing-gyro-fab-ml-transfer` to `origin`.
   - Open PR via `gh pr create --repo Moissanite-Labs/weft-loom --base main --head feat/packing-gyro-fab-ml-transfer --title "..." --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi410/PR_BODY.md`.
   - Read back the live PR body via `gh pr view <num> -R Moissanite-Labs/weft-loom --json body --jq .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi410/LIVE_BODY.md` and run `verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi410/LIVE_BODY.md --dupes --strict` — confirm `0 failure(s), 0 warning(s)` and exactly `1` disclosure footer.
   - Wait for GitHub Actions CI checks (`gh pr checks <num> -R Moissanite-Labs/weft-loom --watch`, or poll cleanly up to 5 minutes) and verify ALL checks (including CodeQL) pass green!
5. **Cleanup & Receipt:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi410/` completely and confirm absence.
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/lpi410_v19_packing_gyro_fab_ml_transfer/NANO_SHIP_LPI410_RECEIPT.md` containing:
     - Exact PR URL, PR number, branch name, and head commit SHA
     - Exact file count (`50`) and `SHA256SUMS` verification (`49/49 OK`)
     - Pre-post AND live read-back `verify_apros_gate.py --dupes --strict` results (`0/0`)
     - Full CI check table (`gh pr checks` final status)
     - Temp dir cleanup confirmation.
