# Task: Ship Audited `EquiQuant` + `ClockGate` + `Anti-Flip` + `TensorInterp-IR` Deliverable to `Moissanite-Labs/weft-loom` (PR #86)

You are a meticulous build-in-public release engineer. The independent blinded audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local45_ultra_equiquant_clockgate_blood_ir/deliverable/` passed **7/7** with ZERO blockers! Ship it to **`Moissanite-Labs/weft-loom`** as a clean, CI-green PR under `experiments/equiquant-clockgate-tensorinterp-ir/`.

## Strict Shipping Protocol
1. **READ-ONLY on source tree!** NEVER modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local45_ultra_equiquant_clockgate_blood_ir/deliverable/`.
2. **Isolated Workspace:**
   - Clone `https://github.com/Moissanite-Labs/weft-loom.git` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr86_weft_loom_equiquant_clockgate`.
   - Create branch `feat/equiquant-clockgate-tensorinterp-ir` from `origin/main`.
   - Copy the full deliverable tree into `experiments/equiquant-clockgate-tensorinterp-ir/`.
   - **CRITICAL CI CHECK (`indexes`):** Inspect `experiments/README.md` and add a matching row linking to `experiments/equiquant-clockgate-tensorinterp-ir/` (status `pilot`, matching the exact existing table format in `experiments/README.md` so the `indexes` CI check passes on the first run!).
3. **Public Hygiene & Integrity Check:**
   - Verify `grep -rnE "sprint_dec|local45|LOCAL45|LPI-|EXP-Q|SOP-|CS-|Track S|/home/|\.html|Co-Authored-By" experiments/equiquant-clockgate-tensorinterp-ir/` returns 0 matches.
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` returns `0 failures, 0 warnings` on ALL `.md` files in `experiments/equiquant-clockgate-tensorinterp-ir/`.
   - Zero `__pycache__`, zero `.o`, zero `.lake/`, zero binaries.
4. **Commit & Archive Integrity Check:**
   - Stage with `git add -f experiments/equiquant-clockgate-tensorinterp-ir experiments/README.md`.
   - Commit with author/committer `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, clean subject: `Add ClockGate, EquiQuant, Anti-Flip, and TensorInterp-IR verifier with Lean proofs`).
   - Verify `git archive HEAD:experiments/equiquant-clockgate-tensorinterp-ir | tar -x -C /tmp/pr86_check && (cd /tmp/pr86_check && sha256sum -c SHA256SUMS)` exits 0 (38/38 OK).
5. **PR Body (`apros` Strict Gate), Push & CI Watch:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Draft PR body to `/tmp/pr86_body.md` in Raz's voice summarizing exact verified scope: `ClockGate` saving `77.90%` (L1, `2.14x` Python / `1.88x` C++) and `78.27%` (Fisher-Rao) steps across `15,840` sequences (`348,480` full steps) with `0` prediction flips vs `1,280`/`1,897` flips on entropy/logit controls; guarded `EquiQuant`/`Anti-Flip` scoring `32/32` across `5/4/3/2` bits where uniform controls oscillate `32/0/32/0`; `TensorInterp-IR` rejecting `1,355/1,355` tampered edits; `87` zero-axiom `Init`-only Lean 4.37.1 theorems (`DecisionBounds`, `leanchecker --fresh` PASS); synthetic/fixed-loop scope stated honestly; zero internal IDs, zero em dashes, zero `.html`, zero model/vendor/CLI names. End with the exact footer line once:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr86_body.md --dupes --strict` (`0 failures, 0 warnings`).
   - Push branch `feat/equiquant-clockgate-tensorinterp-ir` to `origin`, open PR via `gh pr create --repo Moissanite-Labs/weft-loom --base main --head feat/equiquant-clockgate-tensorinterp-ir --title "Add ClockGate, EquiQuant, Anti-Flip, and TensorInterp-IR verifier with Lean proofs" --body-file /tmp/pr86_body.md`.
   - Read back live PR body via `gh pr view <num> --repo Moissanite-Labs/weft-loom --json body --jq .body > /tmp/pr86_live.md` and verify `verify_apros_gate.py /tmp/pr86_live.md --dupes --strict` (`0 failures, 0 warnings`).
   - Watch CI via `gh pr checks <num> --repo Moissanite-Labs/weft-loom --watch` (up to 4 min; verify all checks pass).
6. **Clean Teardown & Receipt (`<= 35 lines`):**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr86_weft_loom_equiquant_clockgate` (`chmod -R u+w` first) and `/tmp/pr86_*`.
   - Re-verify original source `SHA256SUMS` untouched (`38/38 OK`).
   - Write receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local45_ultra_equiquant_clockgate_blood_ir/NANO_SHIP_LOCAL45_RECEIPT.md`
