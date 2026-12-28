# Task: Ship PR #41 — Stage-2 Control-to-ML Formal Transfer to `Moissanite-Labs/weft-loom`

You are a clean PR-shipping engineer. Ship the blinded-audited (`7/7 PASS`, 0 blocking defects) Stage-2 Control-to-ML Formal Transfer study to `Moissanite-Labs/weft-loom` under `studies/control-ml-transfer/`.

## Source Deliverable (READ-ONLY — NEVER mutate!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi411_v20_control_ml_transfer/deliverable/`
- Expected manifest: `69/69 OK` via `sha256sum -c SHA256SUMS` (70 files total including `SHA256SUMS`).

## Target Repo & Branch
- Target repo: `Moissanite-Labs/weft-loom`
- Target path inside repo: `studies/control-ml-transfer/`
- Branch name: `study/control-ml-transfer`
- Work ONLY in an isolated temporary clone under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr41_weft_loom_control_ml/` (NEVER touch `[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/repos/weft-loom/`). Remove the temp clone after PR creation + CI check.

## Strict Rules
1. **Zero secrets, zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero internal IDs** (`LPI-*`, `Track S*`, `EXP-Q*`, `SOP-*`, `CS-*`, `AUDIT-*`, `PR #41`, `sprint_dec24`, `aletheia`, model/vendor/CLI names).
2. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first. Write a crisp, technical, Raz-voice PR title and PR body (NO em-dashes, NO stock intros, NO internal tags, NO model/vendor names, British spelling consistent with Raz's register, honest synthetic CPU-only scope note) ending with the exact once-per-thread footer:
   `> Automated posting by agentic team with human oversight.`
3. Run the canonical gate on your PR body markdown file BEFORE opening the PR:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr41_body.md --dupes --strict`
   Must exit 0 with 0 failures and 0 warnings!
4. Copy the deliverable cleanly (`cp -a`), verify NO `.lake/`, `__pycache__/`, `.pyc`, `.o`, or `.html` files exist, and verify `(cd studies/control-ml-transfer && sha256sum -c SHA256SUMS)` prints 69/69 OK.
5. Check whether `Moissanite-Labs/weft-loom` already has an open PR for `studies/control-ml-transfer` (`gh pr list --repo Moissanite-Labs/weft-loom --state open`). If none, commit cleanly, push branch `study/control-ml-transfer`, and open the PR via `gh pr create`.
6. **Live Read-Back Verification:** After `gh pr create`, fetch the live PR body via `gh pr view <num> --repo Moissanite-Labs/weft-loom --json body -q .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr41_live_body.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr41_live_body.md --dupes --strict` (must exit 0, 0 warnings!).
7. Check `gh pr checks <num> --repo Moissanite-Labs/weft-loom` (wait up to 90s if pending) and record exact CI status, PR URL, commit SHA, file count, and SHA256SUMS count.
8. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr41_weft_loom_control_ml/`, `pr41_body.md`, and `pr41_live_body.md`.
9. Write your concise receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi411_v20_control_ml_transfer/NANO_SHIP_LPI411_RECEIPT.md`
   including: PR URL, PR number, branch, head commit SHA, `sha256sum -c SHA256SUMS` count (69/69), pre-post + live-readback `verify_apros_gate.py` results, and `gh pr checks` summary.
