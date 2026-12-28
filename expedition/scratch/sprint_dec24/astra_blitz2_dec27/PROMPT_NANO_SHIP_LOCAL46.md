# Task: Ship Audited `Meridian` End-to-End Learnable Graph-Bridge Deliverable to `Moissanite-Labs/weft-loom` (PR #87)

You are a meticulous build-in-public release engineer. The independent blinded audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local46_ultra_meridian_e2e_bridge/deliverable/` passed **7/7** with ZERO blockers! Ship it to **`Moissanite-Labs/weft-loom`** as a clean, CI-green PR under `experiments/meridian-e2e-graph-bridge/`.

## Strict Shipping Protocol
1. **READ-ONLY on source tree!** NEVER modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local46_ultra_meridian_e2e_bridge/deliverable/`.
2. **Isolated Workspace:**
   - Clone `https://github.com/Moissanite-Labs/weft-loom.git` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr87_weft_loom_meridian_e2e`.
   - Create branch `feat/meridian-e2e-graph-bridge` from `origin/main`.
   - Copy the full deliverable tree into `experiments/meridian-e2e-graph-bridge/`.
   - **CRITICAL CI CHECK (`indexes`):** Inspect `experiments/README.md` and add a matching row linking to `experiments/meridian-e2e-graph-bridge/` (status `pilot`, matching the exact existing table format in `experiments/README.md` so the `indexes` CI check passes on the first run!).
3. **Public Hygiene & Integrity Check:**
   - Verify `grep -rnE "sprint_dec|local46|LOCAL46|LPI-|EXP-Q|SOP-|CS-|Track S|/home/|\.html|Co-Authored-By" experiments/meridian-e2e-graph-bridge/` returns 0 matches.
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` returns `0 failures, 0 warnings` on ALL `.md` files in `experiments/meridian-e2e-graph-bridge/`.
   - Zero `__pycache__`, zero `.o`, zero `.lake/`, zero binaries.
4. **Commit & Archive Integrity Check:**
   - Stage with `git add -f experiments/meridian-e2e-graph-bridge experiments/README.md`.
   - Commit with author/committer `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, clean subject: `Add Meridian end-to-end learnable graph-bridge trainer with quantized bounds and Lean proofs`).
   - Verify `git archive HEAD:experiments/meridian-e2e-graph-bridge | tar -x -C /tmp/pr87_check && (cd /tmp/pr87_check && sha256sum -c SHA256SUMS)` exits 0 (150/150 OK).
5. **PR Body (`apros` Strict Gate), Push & CI Watch:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Draft PR body to `/tmp/pr87_body.md` in Raz's voice summarizing exact verified scope: trained on `200` examples of `<= 16` tokens (`10` seeds across 4 domains), Full, Soft, Guarded 3-bit (`2.6000 bpw` pooled), and Guarded 4-bit (`3.6340 bpw` pooled) all reach `8,000/8,000` (`100%`) at `L=2,048` vs Attention `344/8,000` (`4.30%`), Uniform 3-bit `691/8,000`, and Uniform 4-bit `1,747/8,000`; C++17 strict + ASan/UBSan reaches `192.2M tok/s` cached stream at `L=8,192` in `< 0.72 MB`; max finite-difference grad error `2.558e-9`; `143` zero-axiom `Init`-only Lean 4.37.1 theorems (`Meridian`, `leanchecker --fresh` PASS); synthetic finite benchmark scope stated honestly; zero internal IDs, zero em dashes, zero `.html`, zero model/vendor/CLI names. End with the exact footer line once:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr87_body.md --dupes --strict` (`0 failures, 0 warnings`).
   - Push branch `feat/meridian-e2e-graph-bridge` to `origin`, open PR via `gh pr create --repo Moissanite-Labs/weft-loom --base main --head feat/meridian-e2e-graph-bridge --title "Add Meridian end-to-end learnable graph-bridge trainer with quantized bounds and Lean proofs" --body-file /tmp/pr87_body.md`.
   - Read back live PR body via `gh pr view <num> --repo Moissanite-Labs/weft-loom --json body --jq .body > /tmp/pr87_live.md` and verify `verify_apros_gate.py /tmp/pr87_live.md --dupes --strict` (`0 failures, 0 warnings`).
   - Watch CI via `gh pr checks <num> --repo Moissanite-Labs/weft-loom --watch` (up to 4 min; verify all checks pass).
6. **Clean Teardown & Receipt (`<= 35 lines`):**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr87_weft_loom_meridian_e2e` (`chmod -R u+w` first) and `/tmp/pr87_*`.
   - Re-verify original source `SHA256SUMS` untouched (`150/150 OK`).
   - Write receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local46_ultra_meridian_e2e_bridge/NANO_SHIP_LOCAL46_RECEIPT.md`
