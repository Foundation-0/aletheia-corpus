# Brief: Upstream Peer PR & Issue Replies Preparation for amshaker/GroupMamba (MIT)

STRICT CONSTRAINTS:
- Strict H4 compliance: ZERO Claude references. No local CUDA (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` for all Python runs).
- Do NOT run `git push`, `gh pr create`, or `gh issue comment`. Prepare the verified branch, test, diffs, and `apros`-gated markdown files locally for coordinator inspection and shipping.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting `PR_BODY.md`, `ISSUE5_COMMENT.md`, and `ISSUE6_COMMENT.md`.

WORKSPACE:
- Source excavation findings:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/author_graph/FINDINGS.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/author_graph/AUTHOR_GRAPH_REPORT.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/author_graph/groupmamba_issues.txt`
- Target staging repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/upstream_prs/GroupMamba`
- Docs directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/upstream_prs/GroupMamba_docs`

TASKS:
1. Clone `https://github.com/amshaker/GroupMamba.git` cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/upstream_prs/GroupMamba` and inspect open PRs and issues `#1, #2, #4, #5, #6` via `gh` with `--jq` to confirm no existing PR already fixes `csms6s.py:108,185` and no maintainer reply already closed `#5` or `#6`.
2. Create clean branch `fix/cross-scan-nonsquare-backward`.
3. Verify the exact bug in `csms6s.py` (search all occurrences across the repo — e.g. `classification/models/csms6s.py`, `detection/`, `segmentation/`! Check EVERY copy of `csms6s.py` in the repo so we don't miss duplicate copies across tasks!).
   - Measure BEFORE fix on CPU (`$HOME/.venvs/aletheia-gpu/bin/python3`, `CUDA_VISIBLE_DEVICES=""`) using `torch.autograd.gradcheck` and finite-difference gradient error on non-square shapes `(3, 5)` and `(4, 6)` AND square shape `(4, 4)` across `CrossScan_1..4`!
   - Apply the surgical `(H, W) -> (W, H)` fix in `CrossScan_2.backward` and `CrossScan_4.backward` (in every verified copy of `csms6s.py` that has the bug — verify line-by-line!).
   - Measure AFTER fix: confirm `max_grad_err -> 0.0` (exact `gradcheck` pass) on non-square `(3, 5)`, `(4, 6)`, `(7, 11)` AND bit-for-bit invariance on square `(4, 4)`!
4. Add a minimal standalone CPU `unittest` regression test (no CUDA / `mamba_ssm` dependency required to run!) verifying forward + backward `gradcheck` on square and non-square `(H, W)` tensors for all `CrossScan_*` classes. Verify in 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).
5. Draft 3 external markdown files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/upstream_prs/GroupMamba_docs/`:
   - `PR_BODY.md`: plain-language, evidence-led PR body (exact file/line root cause, before/after table on `(3,5)`, `(4,6)`, `(4,4)`, repro command, exact note on which files changed, zero em-dashes, zero flattery/hype/openers, zero internal IDs, zero `[REDACTED_SECRET:unix_home_path]` host paths, ending with `> Automated posting by agentic team with human oversight.`).
   - `ISSUE5_COMMENT.md`: concise, direct code-backed answer to Issue `#5` citing exact file/line (the Hadamard skip connection) + footnote (only if Issue `#5` is still open and unanswered!).
   - `ISSUE6_COMMENT.md`: concise, direct code-backed answer to Issue `#6` citing exact file/line (`SS2D` 4-way Mamba-1 selective scan with `d_state=1`, not Mamba-2 SSD) + footnote (only if Issue `#6` is still open and unanswered!).
6. Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes <file>` on all 3 markdown files -> MUST exit 0 on every one!
7. Commit the clean fix + test on `fix/cross-scan-nonsquare-backward` (do NOT push) and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/upstream_prs/GroupMamba_docs/FINDINGS.md` (`<=25L`) with commit SHA, files touched, before/after grad errors, R4 results, gate RC=0 receipts, and SHA-256 hashes.
