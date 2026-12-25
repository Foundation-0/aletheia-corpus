Open one concise, collegial GitHub issue on `nrdxp/grounding-necessity` (NO fork, NO PR, NO redistribution) reporting the two verified `docs/paper.qmd` exposition precision items against the Lean 4 theorems, strictly following **SOP-23** and **SOP-24 (`apros`)**.

1. **ZERO GPU** (`CUDA_VISIBLE_DEVICES=""`). Check `gh issue list -R nrdxp/grounding-necessity --state all` first to verify no duplicate issue exists.
2. Read `$HOME/Projects/expedition/scratch/sprint_dec24/NRDXP_UPSTREAM_PR_RECEIPT.md`, `$HOME/Projects/expedition/scratch/sprint_dec24/nrdxp_grounding_necessity/FINDINGS.md`, `$HOME/.agents/skills/apros/SKILL.md`, and `$HOME/.agents/skills/apros/references/clean-writing.md`.
3. Draft a concise, warm, technically exact issue covering ONLY the two verified precision alignments between `docs/paper.qmd` and the Lean proofs (`main@1e8cddc0`):
   - `docs/paper.qmd:214-215`: distinguish full-input Bayes performance from the companion's certifiability given context (referencing `Grounding/Bridge.lean` / `Grounding/GroundingBounds.lean`).
   - `docs/paper.qmd:79` and `:394`: condition the persistence / closed-loop statement on channel closure (whether new external data enters outside the input boundary, matching `Grounding/InfoTheory.lean` and `Grounding/GroundingBounds.lean`).
   - Zero self-promotion, zero unsolicited repo links, zero `/home/<user>` paths, zero internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `AUDIT-*`), zero model/CLI/agent names, zero em dashes.
   - End with the mandatory footnote: `> Automated posting by agentic team with human oversight.`
4. Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes <issue_body.md>` and require **`exit 0` (`0` errors, `0` warnings)**.
5. Create the issue via `gh issue create -R nrdxp/grounding-necessity --title ... --body-file ...`.
6. Update `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` with the live issue URL, and write `$HOME/Projects/expedition/scratch/sprint_dec24/NRDXP_UPSTREAM_ISSUE_RECEIPT.md` (`<=15L`) with the issue URL and `verify_apros_gate.py --dupes` exit status.
