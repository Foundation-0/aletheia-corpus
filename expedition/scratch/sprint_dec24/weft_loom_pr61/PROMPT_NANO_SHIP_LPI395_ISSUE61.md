Ship the audited graph-conditioned inference pilot study as a clean pull request to `Moissanite-Labs/weft-loom`, and post a concise, verified summary comment linking the PR on Issue `Moissanite-Labs/weft-loom#61`.

## Source Deliverable (DO NOT MODIFY SOURCE FILES)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/deliverable`
- Target repository: `Moissanite-Labs/weft-loom`
- Target branch: `study/graph-conditioned-reconfigurable-inference`
- Target path inside repo: `studies/graph-conditioned-reconfigurable-inference/`
- Target issue for linked summary comment: `Moissanite-Labs/weft-loom#61`
- Expected receipt file (write when done): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/NANO_SHIP_LPI395_ISSUE61_RECEIPT.md`

## Mandatory Steps (Execute Carefully)
1. **Read the external prose skill first:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so the PR title, PR body, and Issue #61 comment strictly match the required voice, British spelling, concision, and formatting rules.
2. **Pre-flight source checksum check:** Run `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/deliverable && sha256sum -c SHA256SUMS)` and confirm `40/40 OK`. Do NOT modify any file inside `deliverable/`.
3. **Fresh isolated clone on SSD (NOT `/tmp`):**
   - `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi395_issue61 [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_issue61_keep && mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi395_issue61`
   - `gh repo clone Moissanite-Labs/weft-loom [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi395_issue61/repo -- --depth 1`
   - Check `git branch -r` and `gh pr list --repo Moissanite-Labs/weft-loom --state open` to confirm no PR already exists for `studies/graph-conditioned-reconfigurable-inference/`. Also check existing comments on Issue #61 (`gh issue view 61 --repo Moissanite-Labs/weft-loom --comments`) to see whether the automated-posting footer has already appeared in that issue thread (remember: once-per-thread footer rule — include `> Automated posting by agentic team with human oversight.` at the end of the Issue #61 comment ONLY if it does not already appear in the thread, and ALWAYS include it at the end of the new PR body!).
4. **Stage files cleanly on branch `study/graph-conditioned-reconfigurable-inference`:**
   - `git checkout -b study/graph-conditioned-reconfigurable-inference`
   - `mkdir -p studies/graph-conditioned-reconfigurable-inference`
   - Copy all 40 files listed in `SHA256SUMS` PLUS `SHA256SUMS` itself (41 files total) into `studies/graph-conditioned-reconfigurable-inference/` preserving subdirectories (`experiments/`, `lean/`, `notes/`). Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.zip`, or temp files are staged!
   - Verify `(cd studies/graph-conditioned-reconfigurable-inference && sha256sum -c SHA256SUMS)` gives `40/40 OK`.
   - Verify prose gate on copied docs: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/graph-conditioned-reconfigurable-inference/README.md studies/graph-conditioned-reconfigurable-inference/FINDINGS.md studies/graph-conditioned-reconfigurable-inference/DESIGN_NOTE.md studies/graph-conditioned-reconfigurable-inference/GRAPH_CONDITIONED_INFERENCE_REPORT.md studies/graph-conditioned-reconfigurable-inference/notes/index.md --dupes --strict` (`0` failures, `0` warnings).
5. **Draft & gate the PR body:**
   - Write to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi395_issue61/PR_BODY.md`.
   - Ground strictly in `deliverable/FINDINGS.md` and `deliverable/README.md`:
     - Replays the Issue #61 CPU pilot across 8 paired seeds (512 held-out expressions, 33,344 traces): learned graph rewiring (`512/512`), matched fixed tape (`512/512`), and nearest-example retrieval (`512/512`) all tied, removing the case for attributing the gain to graph rewiring (left fold `241/512`, random reductions `164/512`; raw sign-test `p = 1/128` for 8/8 signs over left fold, all 870 Holm-adjusted `p = 1`).
     - Reports the full registered gate table honestly: `H1 FAILED`, `H2 FAILED`, `H3 FEASIBILITY-ONLY`, `H4 PASSED` (marginal rank bounds + diminishing returns for stacked observations), `H5 FAILED` (two rank-8 maps carry 8 and 4 directions at gain 1; conditional gain and switching bounds passed), `H6 PASSED` (rectified circuits agree on every proper subset while third differences separate `1` vs `0`), `H7 FAILED` (caching and recompiling each retained `96/96` vs `73/96` for rewiring + skill adapter).
     - Notes sensor erasure recovery (fixed sensors lose both signs at 1 of 8 addresses; reading a neighbouring sensor recovers `8/8`; an erased-sensor selector gets `0/8`) and the open gap between exact channel budgets and the old training record.
     - Notes verification: 38 `Init`-only Lean 4 theorems in `GraphCapacityObstructions.lean` (`lake build` clean, `leanchecker --fresh` exit 0, zero axioms used, zero `sorry`), 3-mode Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical with independent shunting-yard stack evaluator, and `40/40` `SHA256SUMS`.
     - Reference `Relates to #61` (do NOT write `Closes #61` since the broader research proposal in Issue #61 remains open!).
   - Strict hygiene: ZERO internal IDs (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014), ZERO model/vendor/CLI names.
   - End the PR body with `> Automated posting by agentic team with human oversight.` as its final line.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi395_issue61/PR_BODY.md --dupes --strict` until `0` failures and `0` warnings!
6. **Commit, push, open PR, and verify live PR read-back + CI:**
   - Commit with a clean conventional message, push `origin study/graph-conditioned-reconfigurable-inference`, and create PR against `main` via `gh pr create --repo Moissanite-Labs/weft-loom --base main --head study/graph-conditioned-reconfigurable-inference --title "<clean title>" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi395_issue61/PR_BODY.md`.
   - Read back the live PR body and gate it with `verify_apros_gate.py --dupes --strict` (`0` failures).
7. **Post verified summary comment on Issue `Moissanite-Labs/weft-loom#61`:**
   - Draft `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi395_issue61/ISSUE61_COMMENT.md` linking the newly opened PR URL, summarizing the matched CPU pilot findings (`H1, H2, H5, H7 FAILED`; `H3 FEASIBILITY-ONLY`; `H4` and `H6 PASSED`; 38 axiom-free Lean 4 theorems; sensor erasure recovery `8/8` vs `7/8` vs `0/8`) in concise, direct Raz prose (apply the once-per-thread footer rule checked in Step 3).
   - Gate `ISSUE61_COMMENT.md` with `verify_apros_gate.py --dupes --strict` (`0` failures, `0` warnings) BEFORE posting!
   - Post via `gh issue comment 61 --repo Moissanite-Labs/weft-loom --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi395_issue61/ISSUE61_COMMENT.md`.
   - Read back the live comment body and verify with `verify_apros_gate.py --dupes --strict` (`0` failures).
8. **CI check, cleanup, and receipt:**
   - Check `gh pr checks <num> --repo Moissanite-Labs/weft-loom` (wait up to ~120s for fast CI checks to settle; do not hang).
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi395_issue61`.
   - Re-confirm source deliverable `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/deliverable && sha256sum -c SHA256SUMS)` is `40/40 OK`.
   - Write concise receipt (`<=35` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/NANO_SHIP_LPI395_ISSUE61_RECEIPT.md` with PR URL, PR number, commit SHA, Issue #61 comment URL, `SHA256SUMS` status, local + live `apros` gate results (PR + comment), and CI status.

## Strict Safety Rules
- NEVER run `pkill` or `killall`.
- NEVER run `leanchecker --help`.
- NEVER modify anything inside `deliverable/`.
