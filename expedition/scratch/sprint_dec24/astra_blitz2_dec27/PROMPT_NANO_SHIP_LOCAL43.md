# Task: Ship Audited Programmable Cartridges + Trace Isolation + HKV Deliverable to `Moissanite-Labs/weft-loom` (PR #84)

You are a meticulous build-in-public release engineer. Ship the audited deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local43_cartridges_trace_hkv_engine/deliverable/`
to `Moissanite-Labs/weft-loom` as a clean, CI-green PR under `experiments/programmable-cartridges-trace-hkv/` responding to issue `#61`.

## Strict Shipping Protocol
1. **READ-ONLY on source tree!** Never modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local43_cartridges_trace_hkv_engine/deliverable/`.
2. **Isolated Workspace:** Clone `https://github.com/Moissanite-Labs/weft-loom.git` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr84_weft_loom_cartridges_hkv/`. Confirm `experiments/programmable-cartridges-trace-hkv/` does NOT exist on `main`.
3. **Copy & Public Hygiene Check:**
   - Create branch `feat/programmable-cartridges-trace-hkv` from `origin/main`.
   - Copy the full deliverable tree into `experiments/programmable-cartridges-trace-hkv/`.
   - Check all `.md` files in the copied tree for any lowercase internal workspace path references (like `weft_loom_pr61/SUMMARY.md`, `local43`, `lpi...`, `scratch/`). Replace any internal workspace path strings cleanly with public references (e.g., `Moissanite-Labs/weft-loom#61`) without altering code/Lean module names or any verified numbers. If any `.md` file is edited, recompute `SHA256SUMS` inside `experiments/programmable-cartridges-trace-hkv/` (excluding `SHA256SUMS` itself) and re-verify `sha256sum -c SHA256SUMS` (`100%` OK!).
   - Verify `verify_apros_gate.py <md> --dupes --strict` (`0` failures, `0` warnings) on ALL `.md` files in the copied directory. Zero `__pycache__`, zero `.o`, zero untracked clutter.
4. **Commit & Archive Integrity Check:**
   - Stage with `git add -f experiments/programmable-cartridges-trace-hkv` (verify `git status --short` lists ONLY `SHA256SUMS` + exact checksummed files).
   - Commit with author/committer `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, message: `Add programmable cartridges, trace isolation, and HKV engine`).
   - Verify `git archive HEAD:experiments/programmable-cartridges-trace-hkv | tar -x -C /tmp/pr84_check && (cd /tmp/pr84_check && sha256sum -c SHA256SUMS)` exits `0` (`100%` OK!).
5. **PR Body (`apros` Strict Gate) & Push:**
   - Draft PR body to `/tmp/pr84_body.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (Raz's direct voice, referencing `Moissanite-Labs/weft-loom#61`, exact verified metrics: `21/21` C++17 `-Wall -Wextra -Werror` + ASan/UBSan tests, matching-cartridge rel-err `< 6e-16` across 5 seeds, `51,186` exact rational KV rows across 13 layouts `4x..16x` with `< 2.06e-6` worst attention L1 at `8x`, coherence sensor `155/155` sign reversals vs `39/155` matched shuffled null, `18` Lean 4.37.1 `Init`-only theorems `leanchecker --fresh` PASS, explicit honest limits; zero internal IDs, zero `LOCAL43`, zero `/home/` paths, zero em dashes, zero model/vendor/CLI names). End with the exact footer line ONCE:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr84_body.md --dupes --strict` (`0` failures, `0` warnings).
   - Push branch to `origin`, open PR via `gh pr create --repo Moissanite-Labs/weft-loom --base main --head feat/programmable-cartridges-trace-hkv --title "Add programmable cartridges, trace isolation, and HKV engine" --body-file /tmp/pr84_body.md`.
   - Read back live PR body via `gh pr view <num> --repo Moissanite-Labs/weft-loom --json body --jq .body > /tmp/pr84_live.md` and run `verify_apros_gate.py /tmp/pr84_live.md --dupes --strict` (`0` failures, `0` warnings, footer once).
   - Watch CI via `gh pr checks <num> --repo Moissanite-Labs/weft-loom --watch` (up to 4 min; verify all checks pass).
6. **Clean Teardown & Receipt (`<= 35 lines`):**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr84_weft_loom_cartridges_hkv` (`chmod -R u+w` first) and `/tmp/pr84_*`.
   - Re-verify original source `SHA256SUMS` untouched (`20/20` OK).
   - Write receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local43_cartridges_trace_hkv_engine/NANO_SHIP_LOCAL43_RECEIPT.md`
     with PR URL, commit SHA, `SHA256SUMS` count & archive verify, staged+live `apros` gate result, and CI status.
