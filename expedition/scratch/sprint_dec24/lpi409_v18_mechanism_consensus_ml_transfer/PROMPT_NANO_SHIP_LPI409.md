# Ship Verified Deliverable as PR to `Moissanite-Labs/weft-loom`

Ship the audited deliverable from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi409_v18_mechanism_consensus_ml_transfer/deliverable`
into `Moissanite-Labs/weft-loom` under `studies/mechanism-consensus-ml-transfer/` on branch `studies/mechanism-consensus-ml-transfer` (base `main`).

## Strict Rules
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR title and body.
- Work inside a fresh clone at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi409` (remove with `chmod -R u+w` then `rm -rf` after CI passes!).
- NEVER modify the source deliverable directory. NEVER run `pkill`, `killall`, or `leanchecker --help`.
- Use `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `python3 -I -B`.

## Exact Steps
1. **Fresh Clone & Stage:**
   - `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi409 && git clone --depth 1 https://github.com/Moissanite-Labs/weft-loom.git [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi409`
   - Create branch `studies/mechanism-consensus-ml-transfer` off `main`.
   - Copy all files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi409_v18_mechanism_consensus_ml_transfer/deliverable/` into `studies/mechanism-consensus-ml-transfer/` (excluding any `.lake/`, `__pycache__/`, `.pyc`, `.html`).
2. **Pre-Commit Verification inside Staged Clone:**
   - Run `cd studies/mechanism-consensus-ml-transfer && sha256sum -c SHA256SUMS` -> confirm `54/54 OK` and `cmp` byte-identical to source `SHA256SUMS`.
   - Confirm 0 `.html`, 0 `.lake/`, 0 `__pycache__/`, 0 `/home/` host paths, 0 em-dashes (U+2014), 0 internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), 0 vendor/model/CLI names.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `MECHANISM_CONSENSUS_ML_TRANSFER_REPORT.md` -> confirm `0` failures, `0` warnings each.
3. **Commit, Push & Open PR:**
   - Commit cleanly (`Add mechanism, matching, and consensus multi-agent transfer study`) and push branch `studies/mechanism-consensus-ml-transfer`.
   - Draft crisp PR body (in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi409/pr_body.md`) in clean `apros` prose citing:
     - Exact path `studies/mechanism-consensus-ml-transfer/` and companion pure-math PR `[REDACTED_SECRET:private_org_ref]#58`
     - Exact verified numbers from `FINDINGS.md` (580 `Init`-only Lean 4.37.1 theorems: 560 source + 20 new, fresh `leanchecker --fresh` replay clean, 20 preregistered contrasts / 16 paired seeds -> 14 wins / 3 ties / 3 reversals, 17/17 non-tied Holm passes; key empirical results: single-peaked median 0 lies vs plurality 247 / Borda 288 / runoff 114; Clarke 0 solo lies vs equal rebate 796 / 2-loser collusion; greedy 441 blocking pairs vs deferred acceptance 0 and exact 257/3,072 multi-partner receivers; `2q > n + f` vs `q = 2f + 1` allowing 165 conflicts and 14 even with non-equivocating shared log)
     - Law-4 novelty/scope (`N0`/`N1`, synthetic CPU study, neither model accuracy nor network speed)
     - Zero internal IDs, zero host paths, zero em-dashes, zero vendor/model/CLI names
     - Exact once-per-thread footer at the bottom:
       `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi409/pr_body.md --dupes --strict` -> confirm **0 failures, 0 warnings** pre-post!
   - Open PR via `gh pr create --repo Moissanite-Labs/weft-loom --base main --head studies/mechanism-consensus-ml-transfer --title "Add mechanism, matching, and consensus multi-agent transfer study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi409/pr_body.md`.
4. **Live Read-Back & CI Verification:**
   - Fetch live PR body via `gh pr view <num> --repo Moissanite-Labs/weft-loom --json body --jq .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi409/live_body.md` and run `verify_apros_gate.py --dupes --strict` -> confirm **0 failures, 0 warnings**, footer present exactly once!
   - Wait for ALL GitHub Actions / CodeQL checks via `gh pr checks <num> --repo Moissanite-Labs/weft-loom --watch` and confirm every check passes!
5. **Cleanup & Receipt:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi409` (`chmod -R u+w` then `rm -rf`) and confirm absent.
   - Write compact receipt (`<= 25` lines, `<= 2200` B) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi409_v18_mechanism_consensus_ml_transfer/NANO_SHIP_LPI409_RECEIPT.md`
     with exact PR URL, PR #, commit SHA, file/SHA-256 counts, pre-post + live read-back `apros 0/0`, CI checks list, and cleanup confirmation.
