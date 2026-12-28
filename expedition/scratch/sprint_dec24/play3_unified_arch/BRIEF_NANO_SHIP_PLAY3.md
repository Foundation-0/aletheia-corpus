# Brief: NANO_SHIP_PLAY3 (Ship Play 3 Pilot PR to `Moissanite-Labs/weft-loom` + Post `orda-aska` M1 Max Convergence Directive)

**CRITICAL VIBE TOOL RULE:** NEVER call `self.wait`; run synchronous bash commands only.

The independent 7-gate blinded audit returned **VERDICT: PASS (`R1=0, R2=0`, `109/109 SHA256SUMS`, `apros 0/0`, `0` weights, `0` leaks)**.

## Source Files
- Deliverable root: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/deliverable/`
- Proposed PR body: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/PR_BODY.md`
- M1 Max guidance post: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/deliverable/M1_MAX_CONVERGENCE_DIRECTIVE.md`

## Part 1: Open PR in `Moissanite-Labs/weft-loom` (`experiments/typed-graph-depth-2026-12/`)
1. Pre-flight verify:
   - `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/deliverable && sha256sum -c SHA256SUMS)` -> 109/109 OK
   - Confirm 0 `.safetensors/.bin/.pt/.pth/.gguf/.npz` files and 0 `__pycache__`/`.pyc` files inside `deliverable/`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on `PR_BODY.md` and `deliverable/M1_MAX_CONVERGENCE_DIRECTIVE.md` -> 0 errors, 0 warnings.
2. Fresh shallow clone of `Moissanite-Labs/weft-loom` (`--depth 1 --branch main`) into a temp dir `work=$(mktemp -d)`.
3. Configure git strictly:
   - `git config user.name "shahid arifuddin"`
   - `git config user.email "shahid@askaconsult.com"`
   - ZERO `Co-Authored-By` trailers!
4. Create branch `experiments/typed-graph-depth-2026-12`, confirm `experiments/typed-graph-depth-2026-12` does not already exist, copy `deliverable/` into `experiments/typed-graph-depth-2026-12/`, re-verify `(cd experiments/typed-graph-depth-2026-12 && sha256sum -c SHA256SUMS)` and `git diff --cached --check`.
5. Commit (`"Add typed graph memory and adaptive depth pilot on RTX 3080"`) and push `-u origin experiments/typed-graph-depth-2026-12`.
6. Open READY PR (NOT draft):
   ```bash
   gh pr create -R Moissanite-Labs/weft-loom --base main --head experiments/typed-graph-depth-2026-12 \
     --title "Add typed graph memory and adaptive depth pilot" \
     --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/PR_BODY.md
   ```
7. Fetch live PR body via `gh pr view <NUM> -R Moissanite-Labs/weft-loom --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` -> confirm `0/0`.
8. Wait for ALL CI + CodeQL checks on the new PR to settle (`gh pr checks <NUM> -R Moissanite-Labs/weft-loom --watch` or clean bash poll loop up to 8 min) and confirm 100% PASS!

## Part 2: Post the `orda-aska` Apple Silicon M1 Max Convergence Directive on GitHub
1. Inspect `gh issue list -R Moissanite-Labs/weft-loom --state open --limit 25` to see if there is an existing active M1 Max / `orda-aska` ping-pong tracking issue in `Moissanite-Labs/weft-loom`.
2. Read `deliverable/M1_MAX_CONVERGENCE_DIRECTIVE.md` carefully. Note: if the text has a placeholder or does not yet include the live URL of the PR you just opened in Part 1, prepend or append ONE clean plain-language line linking directly to the live `Moissanite-Labs/weft-loom#<NUM>` PR URL, and re-run `verify_apros_gate.py --dupes --strict` on the exact final body file in `/tmp/m1_post.md` BEFORE posting (must pass `0` errors, `0` warnings, ZERO internal IDs, ZERO em dashes!).
3. Post the directive cleanly:
   - If there is an open dedicated `orda-aska` / M1 Max guidance issue in `Moissanite-Labs/weft-loom`, post it as a comment there; OTHERWISE open a clean new GitHub issue in `Moissanite-Labs/weft-loom` titled `"Apple Silicon M1 Max follow-up: unified graph memory and adaptive depth pilot"` using `--body-file /tmp/m1_post.md`.
4. Fetch the live posted issue/comment body and confirm `verify_apros_gate.py --dupes --strict` returns `0/0`!
5. Clean up temp directories (`rm -rf "$work" /tmp/m1_post.md`).

## Deliverable
Write a crisp receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/NANO_SHIP_PLAY3_RECEIPT.md` containing:
- Live PR URL (`https://github.com/Moissanite-Labs/weft-loom/pull/<NUM>`), branch, commit SHA, author/committer check, live `apros` score, full CI + CodeQL check status.
- Live GitHub URL of the posted `orda-aska` M1 Max convergence directive (issue or comment URL), live `apros` score (`0/0`).
