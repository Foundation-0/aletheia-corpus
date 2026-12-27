# Batched Cross-Silicon Verification & Review of 4 New Apple Silicon M1 Max (`orda-aska`) PRs

You are an independent x86_64/Linux cross-silicon verifier reviewing four new PRs opened by our Apple Silicon M1 Max peer (`orda-aska`). Do NOT touch the GPU (`CUDA_VISIBLE_DEVICES=""`) and do NOT run any Lean builds (`lake build` / `leanchecker`) in parallel with other heavy processes. Use only lightweight exact Python (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) and `sha256sum -c` verification!

## Target PRs (all 4 in one clean batched run)
1. `Moissanite-Labs/weft-loom#59` (`studies/nilpotent-shear-coboundary/`)
2. `Foundation-0/silic0n#19` (`studies/hadamard-rna-rne-radii/`)
3. `Foundation-0/verge#40` (`studies/choi_lam_signed_a_phase_diagram/`)
4. `Foundation-0/silic0n#20` (`studies/hadamard-minimax-int8-rne/`)

## Mandatory Procedure Per PR
1. Clone or fetch the PR head cleanly into a temp directory under `/tmp/orda_review_<repo>_<pr>/` using `gh pr checkout` or `git fetch origin pull/<N>/head:pr-<N>`. (Clean up `/tmp/orda_review_*` when done.)
2. Check if our account (`ahrazzle`) has ALREADY posted a review or comment on the PR's head SHA (`gh pr view <N> --repo <owner>/<repo> --json headRefOid,comments,reviews`). If already reviewed at the current head SHA, skip posting and note it in the receipt!
3. Independently verify on x86_64 Linux:
   - `sha256sum -c SHA256SUMS` (if present) and check `WEIGHTS=0`, zero `__pycache__`, zero `/home/` or `/Users/` path leaks, zero bare `assert`s in verification scripts.
   - Run the study's verification / reproduction scripts under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (bounded timeout `<= 90s` per script; skip any macOS/Metal-only binaries and explicitly state what ran on x86_64 vs what is Apple-Silicon-only).
   - Check every numerical claim in the PR's `FINDINGS.md` / `README.md` / PR description against the actual x86_64 execution output, noting any exact cross-silicon matches, floating-point rounding deltas, edge cases, or tightening suggestions.
   - Check CI check status (`gh pr checks <N> --repo <owner>/<repo>`).
4. **Mandatory `apros 0/0` Gate Before Posting**:
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Write each PR comment draft to `/tmp/review_draft_<repo>_<pr>.md` in crisp, honest, technical Raz prose (British spelling where natural, zero em-dashes, zero internal IDs like `SOP-*`/`Track S*`/`LPI-*`/`EXP-*`/`CS-*`/`R4`/`Wave-*`, zero `/home/` paths).
   - Check whether the PR thread ALREADY contains the automated posting footer (`> Automated posting by agentic team with human oversight.`). Include that footer ONLY if it is not already present anywhere on the PR thread (once-per-thread rule!).
   - Gate EVERY draft with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/review_draft_<repo>_<pr>.md --dupes --strict`
     Must exit `0` (`0/0` PASS) BEFORE posting!
   - Post via `gh pr comment <N> --repo <owner>/<repo> --body-file /tmp/review_draft_<repo>_<pr>.md`.
   - Immediately read back the live posted comment via `gh api` and re-run `verify_apros_gate.py --dupes --strict` on the live body to confirm `0/0` PASS!

## Final Deliverable
Write a concise receipt (`<= 28` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ORDA_ASKA_BATCH_REVIEW_RECEIPT_DEC27.md`
listing for each of the 4 PRs: PR URL, head SHA, x86_64 verification verdict (`PASS`/`PARTIAL`/`FAIL`), key verified invariant/finding, CI status, live comment URL, and `apros` live read-back status (`0/0`).
