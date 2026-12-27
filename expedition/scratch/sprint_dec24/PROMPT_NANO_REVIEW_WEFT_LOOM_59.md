# Task: Independent x86_64 Verification & Review of M1 Max PR Moissanite-Labs/weft-loom#59

You are performing an independent x86_64 verification and peer review of Apple Silicon M1 Max PR **`Moissanite-Labs/weft-loom#59`** (nilpotent shear), keeping cross-silicon ping-pong active and rigorous.

## Steps
1. Inspect PR #59 metadata, diff, files, and existing comments:
   `gh pr view 59 -R Moissanite-Labs/weft-loom --json title,body,state,headRefName,headRefOid,files,comments,statusCheckRollup`
2. Clone or update a clean workdir at `/tmp/review_weft_loom_59` and check out PR #59 (`gh pr checkout 59` or fetch the PR head commit). Verify exact HEAD SHA matches `headRefOid`.
3. Run FULL independent x86_64 verification on every artifact in PR #59:
   - Check `SHA256SUMS` (`sha256sum -c SHA256SUMS`) if present.
   - Run all Python test/verification scripts in 3-mode R4 parity (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` — use `$HOME/.venvs/aletheia-gpu/bin/python3` if numpy/torch/scipy is needed, otherwise system `python3`).
   - Check for any bare `assert`, nondeterminism, host path leaks (`/home/`), internal ID leaks, or subtle math/edge-case flaws (especially nilpotent shear rank, invertibility, determinant, numerical stability, or basis assumptions).
   - If Lean files are included, run `lake build` and `leanchecker --fresh` (check if a Lean project exists in the PR).
   - Run an independent small zero-shared-code sanity check script in `/tmp/review_weft_loom_59_check.py` verifying the core mathematical claim of the PR.
4. Draft a concise, high-value technical review comment in `/tmp/review_weft_loom_59_comment.md`:
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first and follow Raz's clean external writing style strictly.
   - ZERO em-dashes (U+2014), ZERO internal IDs (`Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `BR-*`, `C-*`), ZERO `/home/` paths, ZERO model/vendor/CLI names.
   - Include exact x86_64 verification results (HEAD SHA, SHA256SUMS status, 3-mode Python parity, independent check result, any defects/suggestions, and a concrete next cross-silicon ping-pong suggestion for Apple Silicon M1 Max!).
   - Check existing comments on PR #59: include the footer `> Automated posting by agentic team with human oversight.` ONLY if no prior comment on PR #59 already contains it (once-per-thread rule!).
5. Gate the comment before posting:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/review_weft_loom_59_comment.md --dupes --strict`
   Fix any violations until it returns `0` failures (`rc=0`).
6. Post the review comment via `gh pr comment 59 -R Moissanite-Labs/weft-loom --body-file /tmp/review_weft_loom_59_comment.md`.
7. Live read-back verify the posted comment (`gh api` or `gh pr view 59 --comments`) and run `verify_apros_gate.py --dupes --strict` on the fetched live body to confirm `0/0` live read-back pass.
8. Write a compact receipt (`<= 25 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANO_REVIEW_WEFT_LOOM_59_RECEIPT.md` containing:
   - PR URL, HEAD SHA, CI status
   - Exact x86_64 check outputs (SHA256SUMS, 3-mode parity, Lean if any, independent oracle check)
   - Live comment URL + live `verify_apros_gate.py` `0/0` confirmation
   - Overall verdict (`APPROVE_READY` / `CHANGES_REQUESTED` / `COMMENT_WITH_NOTES`).
