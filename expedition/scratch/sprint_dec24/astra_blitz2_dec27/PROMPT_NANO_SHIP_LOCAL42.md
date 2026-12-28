# Task: Ship Audited Post-Transformer (`Loxo-Rel` + Avian Sync + Graph Co-Layer) Deliverable to `Moissanite-Labs/weft-loom` (PR #83)

You are a meticulous build-in-public release engineer. Ship the audited deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local42_post_transformer_loxo_avian_graph/deliverable/`
to `Moissanite-Labs/weft-loom` as a clean, CI-green PR responding to issue `#61` (`experiments/meridian-loxo-avian-graph-block/`).

## Strict Shipping Protocol
1. **READ-ONLY on source tree!** Never modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local42_post_transformer_loxo_avian_graph/deliverable/`.
2. **Isolated Workspace:** Clone `https://github.com/Moissanite-Labs/weft-loom.git` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr83_weft_loom_meridian_graph/`. Check existing `experiments/` naming and confirm `experiments/meridian-loxo-avian-graph-block/` does NOT exist on `main`.
3. **Copy & Public Hygiene Scrub (CRITICAL):**
   - Create branch `feat/meridian-loxo-avian-graph-block` from `origin/main`.
   - Copy the full deliverable tree into `experiments/meridian-loxo-avian-graph-block/`.
   - **Address Blinded Audit Point 6 Advisory:** Inspect `experiments/meridian-loxo-avian-graph-block/POST_PAUSE_PYTORCH_TRAINING_PLAN.md` (and all `.md` files) for any lowercase internal workspace paths/IDs like `lpi392_...`, `local42`, `sprint_dec24`, or `scratch/...`. Scrub/generalize them into clean public references (e.g., referencing `Moissanite-Labs/weft-loom#61` and public studies) without altering any mathematical claim or verified number. (Do NOT break code/Lean module names or filenames if referenced by `reproduce.sh` / `lakefile.lean`, only scrub internal workspace path strings in prose!)
   - Recompute `SHA256SUMS` inside `experiments/meridian-loxo-avian-graph-block/` (excluding `SHA256SUMS` itself, zero `__pycache__`, zero `.o` or compiled binaries). Verify `cd experiments/meridian-loxo-avian-graph-block && sha256sum -c SHA256SUMS` (`100%` OK!).
   - Re-run verification in the staged copy (with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`): run `verify_apros_gate.py <md> --dupes --strict` (`0` failures, `0` warnings) on ALL `.md` files inside `experiments/meridian-loxo-avian-graph-block/`, and ensure zero untracked build clutter remains after verifying `reproduce.sh` / tests (clean any temporary compiled binaries not in `SHA256SUMS`).
4. **Commit & Archive Integrity Check:**
   - Stage with `git add -f experiments/meridian-loxo-avian-graph-block` (verify `git status --short` contains ONLY the exact `SHA256SUMS`-listed files + `SHA256SUMS`).
   - Commit with author/committer `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, clean public commit message: `Add Loxo-Rel, avian sync, and deterministic graph co-layer block`).
   - Verify `git archive HEAD:experiments/meridian-loxo-avian-graph-block | tar -x -C /tmp/pr83_check && (cd /tmp/pr83_check && sha256sum -c SHA256SUMS)` exits `0` (`100%` OK!).
5. **PR Body (`apros` Strict Gate) & Push:**
   - Draft PR body to `/tmp/pr83_body.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (Raz's direct voice, referencing `Moissanite-Labs/weft-loom#61`, exact verified metrics: `4,144/4,144` exact across lengths `16..4,096`, `S_5` decoder learned from 60 length-16 sequences, `523,337 tok/s` at `L=8,192` CPU `5.05 MB`, `2.284e-9` max grad error, `28` Lean 4.37.1 `Init`-only theorems `leanchecker --fresh` PASS, explicit honest limits; zero internal IDs, zero `LOCAL42`, zero `/home/` paths, zero em dashes, zero model/vendor/CLI names). End with the exact footer line ONCE:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr83_body.md --dupes --strict` (`0` failures, `0` warnings).
   - Push branch to `origin`, open PR via `gh pr create --repo Moissanite-Labs/weft-loom --base main --head feat/meridian-loxo-avian-graph-block --title "Add Loxo-Rel, avian sync, and deterministic graph co-layer block" --body-file /tmp/pr83_body.md`.
   - Read back live PR body via `gh pr view <num> --repo Moissanite-Labs/weft-loom --json body --jq .body > /tmp/pr83_live.md` and run `verify_apros_gate.py /tmp/pr83_live.md --dupes --strict` (`0` failures, `0` warnings, footer once).
   - Watch CI via `gh pr checks <num> --repo Moissanite-Labs/weft-loom --watch` (up to 4 min; verify all checks pass).
6. **Clean Teardown & Receipt (`<= 35 lines`):**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr83_weft_loom_meridian_graph` (`chmod -R u+w` first) and `/tmp/pr83_*`.
   - Re-verify original source `SHA256SUMS` untouched (`31/31` OK).
   - Write receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local42_post_transformer_loxo_avian_graph/NANO_SHIP_LOCAL42_RECEIPT.md`
     with PR URL, commit SHA, `SHA256SUMS` count & archive verify, staged+live `apros` gate result, and CI status.
