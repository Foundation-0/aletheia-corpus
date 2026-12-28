# Task: Ship Audited `CascadeElites` Evolutionary Search & Cascade Verification Deliverable to `Moissanite-Labs/weft-loom` (PR #88)

You are a meticulous build-in-public release engineer. The independent blinded audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local50_fast_ultra_openevolve_forge/deliverable/` passed **7/7** with ZERO blockers! Ship it to **`Moissanite-Labs/weft-loom`** as a clean, CI-green PR under `experiments/cascade-elites-forge/`.

## Strict Shipping Protocol
1. **READ-ONLY on source tree!** NEVER modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local50_fast_ultra_openevolve_forge/deliverable/`.
2. **Isolated Workspace:**
   - Clone `https://github.com/Moissanite-Labs/weft-loom.git` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr88_weft_loom_cascade_elites`.
   - Create branch `feat/cascade-elites-forge` from `origin/main`.
   - Copy the full deliverable tree into `experiments/cascade-elites-forge/`.
   - **CRITICAL CI CHECK (`indexes`):** Inspect `experiments/README.md` and add a matching row linking to `experiments/cascade-elites-forge/` (status `pilot`, matching the exact existing table format in `experiments/README.md` so the `indexes` CI check passes on the first run!).
3. **Public Hygiene & Integrity Check:**
   - Verify `grep -rnE "sprint_dec|local50|LOCAL50|LPI-|EXP-Q|SOP-|CS-|Track S|/home/|\.html|Co-Authored-By" experiments/cascade-elites-forge/` returns 0 matches.
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` returns `0 failures, 0 warnings` on ALL `.md` files in `experiments/cascade-elites-forge/`.
   - Zero `__pycache__`, zero `.o`, zero `.lake/`, zero binaries.
4. **Commit & Archive Integrity Check:**
   - Stage with `git add -f experiments/cascade-elites-forge experiments/README.md`.
   - Commit with author/committer `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, clean subject: `Add CascadeElites MAP-Elites and 4-stage cascade search engine with Lean proofs`).
   - Verify `git archive HEAD:experiments/cascade-elites-forge | tar -x -C /tmp/pr88_check && (cd /tmp/pr88_check && sha256sum -c SHA256SUMS)` exits 0 (47/47 OK).
5. **PR Body (`apros` Strict Gate), Push & CI Watch:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Draft PR body to `/tmp/pr88_body.md` in Raz's voice summarizing exact verified scope: standalone Python + C++17 (`-Wall -Wextra -Werror`, ASan/UBSan clean) `CascadeElites` MAP-Elites + 4-stage verification cascade + counterexample-feedback search engine; won 6/6 equal-CPU-time aggregate comparisons across 32 paired seeds (`-10.73%`/`-29.40%` 3-bit held-out error, `-7.09%`/`-33.88%` 4-bit held-out error, retained all 8 matrix-circuit niches reaching the 177-addition family minimum 17 times vs 2 for hill climbing and 4 for random); Stage-1 cascade saved `6,128,640` coordinate evaluations net of proxy costs while Stage-2 quarantined the reward-hacking candidate; `19` zero-axiom `Init`-only Lean 4.37.1 theorems (`leanchecker --fresh` PASS); synthetic-matrix scope and proposal-rate tradeoff stated honestly; zero internal IDs, zero em dashes, zero `.html`, zero model/vendor/CLI names. End with the exact footer line once:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr88_body.md --dupes --strict` (`0 failures, 0 warnings`).
   - Push branch `feat/cascade-elites-forge` to `origin`, open PR via `gh pr create --repo Moissanite-Labs/weft-loom --base main --head feat/cascade-elites-forge --title "Add CascadeElites MAP-Elites and 4-stage cascade search engine with Lean proofs" --body-file /tmp/pr88_body.md`.
   - Read back live PR body via `gh pr view <num> --repo Moissanite-Labs/weft-loom --json body --jq .body > /tmp/pr88_live.md` and verify `verify_apros_gate.py /tmp/pr88_live.md --dupes --strict` (`0 failures, 0 warnings`).
   - Watch CI via `gh pr checks <num> --repo Moissanite-Labs/weft-loom --watch` (up to 4 min; verify all checks pass).
6. **Clean Teardown & Receipt (`<= 35 lines`):**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr88_weft_loom_cascade_elites` (`chmod -R u+w` first) and `/tmp/pr88_*`.
   - Re-verify original source `SHA256SUMS` untouched (`47/47 OK`).
   - Write receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local50_fast_ultra_openevolve_forge/NANO_SHIP_LOCAL50_RECEIPT.md`
