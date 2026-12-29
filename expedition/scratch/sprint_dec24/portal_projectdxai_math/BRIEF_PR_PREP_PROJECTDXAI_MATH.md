# Prepare Audited Upstream PR Package for `ProjectDXAI/math` (DO NOT PUSH OR OPEN PR YET)

Target repo: `https://github.com/ProjectDXAI/math` (already cloned at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/repo_math`, HEAD `606354db541ace136a7a037a8bf54792108f9d57`).
License: custom `LICENSE` (MIT for code/Lean/Python + CC BY 4.0 for papers/docs), 0 open PRs, 0 open issues.

## Scope: One Razor-Clean, High-Value Maintenance PR (Wiring Paper XL + Host-Path Hygiene)
Inspect `repo_math/` thoroughly and prepare a MINIMAL, surgical patch in a clean staging copy under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/pr_prep/`
(NEVER modify `repo_math/` directly — clone a clean shallow copy into `pr_prep/work_copy`, verify everything there, extract `pr_prep/patch.diff`, verify clean apply/reverse-apply, and delete `pr_prep/work_copy` or keep clean with zero untracked junk!).

Check and include ONLY verified, 100%-passing fixes:
1. **Remove absolute host-path leak** in `verifiers/offdiagonal_matroid_4kernel_receipt.json` (line 4: `[REDACTED_SECRET:macos_users_path]/...`) — check if `verifiers/verify_offdiagonal_matroid_4kernel.py` writes an absolute path (`Path(...).resolve()`) and, if so, make it emit a repo-relative path cleanly and verify the verifier passes 100% after the change!
2. **Wire Paper XL (`40_offdiagonal_quotient_matroid_filtrations_and_shell_refutations`, `hexagon:2612.10743`)** into:
   - `verifiers/run_all.py` (ONLY if `run_all.py` runs fast & clean with Paper XL's verifier(s) added — verify exact exit code 0!)
   - `.github/workflows/verify.yml` (add Paper XL's Python verifier(s) and nested Lean package check matching the exact existing workflow syntax — inspect `.github/workflows/verify.yml` carefully so zero syntax or version mismatch!)
   - Root `README.md` (add the 40th row matching exact table format) and `proof-guide.md` and `CITATION.cff` (ONLY if they have exact per-paper lists/counts that stopped at Paper XXXIX — check exact formatting first!)
   - DO NOT touch any paper TeX/PDF, do NOT rewrite prose, do NOT touch `LICENSE` (leave license choices strictly to the maintainer; optionally mention the dangling `paper/main.pdf` path in a brief note in the PR body if helpful, never edit `LICENSE` unsolicited!).
3. **Verification:**
   - Run the affected Python verifiers (`verify_offdiagonal_quotient_matroid_filtrations.py`, `verify_offdiagonal_matroid_4kernel.py` if fast without full 227-module rebuild — wrap any `lean` check in `host_resource_guard.py --exec --pool lean --wait-seconds 900`) and record exact before/after output in `pr_prep/test_output.log`.
   - Confirm `git apply --check pr_prep/patch.diff` and `git apply -R --check pr_prep/patch.diff` both exit 0 on a fresh untouched clone.
   - Confirm ZERO host paths (`/home/`, `/Users/`), ZERO internal IDs (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `AUDIT-`, `CS-`, `KG-`), ZERO secrets, ZERO stray files in `pr_prep/patch.diff`.
4. **External Prose (`pr_prep/pr_body.md`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Draft a concise, respectful, technical PR body in Raz's voice (`pr_prep/pr_body.md`): clear summary of what was wired and why, exact local verification commands/results, zero em dashes (`—`), zero host paths, zero internal IDs, zero AI/model mentions.
   - Gate with: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/pr_prep/pr_body.md` -> MUST exit 0 with `0 failure(s), 0 warning(s)`.
   - Re-verify `gh pr list --repo ProjectDXAI/math --state open` and `gh issue list --repo ProjectDXAI/math --state open` are empty.
   - DO NOT fork, push, or open any PR/issue yet!

## Deliverable
Write a concise prep summary (`<= 25` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/PR_PREP_SUMMARY.md`
with exact file list touched, SHA-256 of `patch.diff` and `pr_body.md`, exact verification results, and `READY_FOR_BLINDED_AUDIT`.
