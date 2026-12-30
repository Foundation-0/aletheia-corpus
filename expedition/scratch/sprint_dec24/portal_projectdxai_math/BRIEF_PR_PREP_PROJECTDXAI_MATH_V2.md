# Prepare Surgical Upstream PR Package for `ProjectDXAI/math` (FAST CPU-ONLY, DO NOT PUSH/OPEN PR)

Target repo: `https://github.com/ProjectDXAI/math` (already cloned at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/repo_math`, HEAD `606354db541ace136a7a037a8bf54792108f9d57`).
License: custom `LICENSE` (MIT code/Lean/Python + CC BY 4.0 docs), 0 open PRs, 0 open issues.

CRITICAL TIME GUARD: DO NOT run `verifiers/run_all.py` over all 42 verifiers (that times out!). Run ONLY the two Paper XL verifiers (`verify_offdiagonal_quotient_matroid_filtrations.py` ~2.5s and `verify_offdiagonal_matroid_4kernel.py` ~25s, wrapping any `lean` call in `host_resource_guard.py --exec --pool lean --wait-seconds 300`) plus `python3 -I -B -m py_compile verifiers/run_all.py`!

## Scope: Minimal, Surgical Maintenance Patch in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/pr_prep/`
Create a fresh clean local clone from `repo_math` (or shallow clone of `https://github.com/ProjectDXAI/math`) inside `pr_prep/work_copy`, apply ONLY these verified surgical fixes, verify locally, extract `pr_prep/patch.diff`, verify clean apply/reverse-apply, and delete `pr_prep/work_copy` completely before finishing:

1. **Remove absolute host path leak (`[REDACTED_SECRET:macos_users_path]/...`)** in `verifiers/offdiagonal_matroid_4kernel_receipt.json` (line 4) AND inspect `verifiers/verify_offdiagonal_matroid_4kernel.py` to make it emit a clean repo-relative path (`lean_bundle/offdiagonal_quotient_matroid_filtrations`) instead of `str(Path(...).resolve())` so re-running the verifier reproduces the clean relative path cleanly!
2. **Wire Paper XL (`40_offdiagonal_quotient_matroid_filtrations_and_shell_refutations`, `hexagon:2612.10743`)** matching exact existing style in:
   - `README.md` (add Paper XL row + update `39 -> 40` counts only where explicitly stale)
   - `proof-guide.md` (if it lists Papers I..XXXIX sequentially, add Paper XL cleanly)
   - `CITATION.cff` (if it lists individual papers or counts; inspect first and skip if not applicable)
   - `.github/workflows/verify.yml` (add Paper XL's two Python verifiers matching exact existing CI syntax; check YAML validity with `python3 -I -B`!)
   - `verifiers/run_all.py` (add Paper XL's verifier(s) matching exact existing script structure; syntax-check with `py_compile` and verify `--list` or dry-run if supported, DO NOT execute all 42 verifiers!)
   - Do NOT edit `LICENSE` or any paper TeX/PDF.
3. **Verification:**
   - Run `python3 -I -B verifiers/verify_offdiagonal_quotient_matroid_filtrations.py` (must PASS, `1,359,330` checks) and `python3 -I -B verifiers/verify_offdiagonal_matroid_4kernel.py` (wrap in `host_resource_guard.py --exec --pool lean --wait-seconds 300`, must PASS `18/18` thms, `axioms=[]`, `5/5` faults, AND verify the generated receipt JSON has ZERO `/Users/` or `/home/` host paths!). Save outputs to `pr_prep/test_output.log`.
   - Confirm `git apply --check pr_prep/patch.diff` and `git apply -R --check pr_prep/patch.diff` both exit 0 on an untouched copy.
   - Scan `pr_prep/patch.diff` for ZERO host paths (`/home/`, `/Users/`), ZERO internal IDs (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `AUDIT-`, `CS-`, `KG-`), ZERO secrets, ZERO stray files.
4. **External Prose (`pr_prep/pr_body.md`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Write a crisp, concise PR body (`pr_prep/pr_body.md`) in Raz's voice: summary of Paper XL wiring + relative-path receipt hygiene, exact local verification commands/counts, ZERO em dashes (`—`), ZERO host paths, ZERO internal IDs, ZERO AI/model mentions.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/pr_prep/pr_body.md` -> MUST exit 0 (`0 failure(s), 0 warning(s)`).
   - Delete `pr_prep/work_copy` completely. DO NOT fork, push, or open any PR/issue!

## Deliverable
Write a crisp summary (`<= 25` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/PR_PREP_SUMMARY.md`
with exact touched files, SHA-256 of `patch.diff` and `pr_body.md`, exact verifier outputs, `apros 0/0`, and `READY_FOR_BLINDED_AUDIT`.
