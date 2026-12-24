# Foundation-0/math0 Open PR Review-Fix Sweep (All Unmerged PRs with Requested Changes)

You are executing a thorough, zero-regression review-fix pass across **ALL currently open (unmerged) PRs on `https://github.com/Foundation-0/math0`** that have reviewer feedback or `CHANGES_REQUESTED`.

## Strict Guardrails
- **Target repo:** `Foundation-0/math0` ONLY (public branch-protected repo — push directly to each open PR's existing head branch; NEVER push to `main`, NEVER merge PRs yourself, NEVER open duplicate PRs).
- **NO `lake build` or Lean compilation** (host `MemAvailable < 8 GiB`; if a reviewer requested a Lean proof fix, inspect carefully — apply exact syntax/source fixes if safe & verified by source audit, OR honestly note in the PR reply if full `lake build` is deferred on host RAM and verify any Pure-`Init` / exact-Q claims strictly). Wait: if `MemAvailable` has recovered to `>= 10 GiB` when you check `free -m`, you may run bounded Lean checks via `host_resource_guard.py`; otherwise keep `LAKE_BUILDS=0` and note that honestly!
- **Clone hygiene:** Clone `https://github.com/Foundation-0/math0.git` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/math0_review_fixes/` (fetch all open PR branches), do all work inside that isolated workdir, and `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/math0_review_fixes/` cleanly before finishing.
- **Git identity & clean commits:** Set local repo `user.name = "Ahraz Arifuddin"` and `user.email = "shahid@askaconsult.com"`. ZERO `Co-Authored-By` trailers, ZERO AI/model/vendor mentions, ZERO internal IDs (`Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`), ZERO `/home/<user>` host paths.
- **External prose (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `source-examples.md` if present) and apply Raz's voice to all PR prose edits, README updates, and PR reply comments (`--body-file - <<'EOF'` for `gh pr comment`).
- **Verification hygiene (`Law 3` & `R4`):**
  - Never rubber-stamp or blindly apply a reviewer comment if it introduces a mathematical error — independently verify every mathematical point from first principles (`int`, `fractions.Fraction`, SymPy via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` if needed)!
  - Every modified/touched Python verifier script MUST have **0 bare `assert`s**, **`PYTHONDONTWRITEBYTECODE=1`**, `0` `__pycache__` artifacts, and pass **`3x -I` parity**:
    1. `python3 -I -B <script>`
    2. `python3 -I -O -B <script>`
    3. `python3 -I -B -W error <script>`
    (using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` for scripts requiring SymPy/NumPy/SciPy, with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
  - Whenever any file inside a PR study directory changes, **re-run its verifier**, **regenerate any deterministic cert JSON if outputs change**, **regenerate and verify `SHA256SUMS` (`sha256sum -c SHA256SUMS`)**, and run **`$HOME/.local/bin/aletheia audit-check --safety-scan`** on the modified study directory!

## Step-by-Step Procedure
1. **Enumerate ALL Open PRs & Reviews on `Foundation-0/math0`:**
   - Use `gh pr list --repo Foundation-0/math0 --state open --json number,title,headRefName,reviewDecision,url` to list every open PR.
   - For EVERY open PR, fetch ALL review summaries, inline review comments, and PR issue comments via `gh api`:
     - `repos/Foundation-0/math0/pulls/<N>/reviews`
     - `repos/Foundation-0/math0/pulls/<N>/comments`
     - `repos/Foundation-0/math0/issues/<N>/comments`
   - Identify every PR that has `CHANGES_REQUESTED`, unresolved review threads, or actionable reviewer feedback (also check whether any recently updated PR already addressed older reviews vs still has unaddressed items!).
2. **Resolve EVERY Requested Change Thoroughly (PR by PR):**
   For each PR needing fixes:
   - Checkout its exact head branch cleanly (`git fetch origin <branch> && git checkout -B <branch> origin/<branch>`).
   - List every single reviewer point (both top-level review body and line-level inline comments) and verify each one mathematically and mechanically against the actual files in the branch.
   - Apply clean, surgical, complete fixes addressing EVERY valid point:
     - Mathematical corrections, edge-case guards, tighter/honest scope wording, missing proofs/citations, verifier script fixes, `SHA256SUMS` / manifest updates, README/report clarity, hygiene/lint fixes, etc.
     - If a reviewer raised a point where our math is actually right or needs clarification, explain the exact algebraic/verified reason concisely and clearly in the reply (and improve the exposition in the file so no future reader is tripped up).
   - Re-verify the PR's full study folder (`3x -I`, `sha256sum -c SHA256SUMS`, `aletheia audit-check --safety-scan`, `0` bare asserts, `0` pycache, `0` host-path/internal-ID leaks).
   - Check `git status` and `git diff --stat`, commit with a clear, clean commit message (author `Ahraz Arifuddin <shahid@askaconsult.com>`, zero trailers), and push to `origin <branch>`.
   - Post a concise, `apros`-styled PR comment (`gh pr comment <N> --repo Foundation-0/math0 --body-file - <<'EOF'`) summarizing each requested change addressed, exact commit SHA, exact verification status (`3x -I`, `SHA256SUMS`, `audit-check`), and confirming the PR is ready for re-review/merge.
   - Also check whether any CI checks exist on the pushed commit (`gh pr checks <N> --repo Foundation-0/math0` — do not hang waiting forever, just record status).
3. **Check `Foundation-0/math0` Merged PRs & Cross-PR Consistency:**
   - Note briefly in your receipt which PRs were already merged vs open-clean vs fixed-and-pushed in this run, and note if any updated `math0` commits should subsequently be synced into `Foundation-0/ground0#57`!
4. **Update Local Ledger:**
   - Append a concise factual entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` documenting all fixed PRs, SHAs, and verification passes.

## Output Receipt
Write a concise receipt (<= 30 lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_review_fixes_receipt.txt`
listing:
- Total open PRs scanned, how many had requested changes, how many fixed & pushed
- For EACH fixed PR: `PR #<N> | branch | OLD_SHA -> NEW_SHA | summary of reviewer items resolved | 3x-I + SHA256SUMS + audit-check status | comment URL`
- Any open PRs that had NO pending changes requested (or any item genuinely blocked, e.g. needing `lake build`)
- `GROUND0_SYNC_NEEDED=<list of updated math0 PR numbers whose dossiers live in ground0#57>`
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `BARE_ASSERTS=0`, `PATH_LEAKS=0`, `LAKE_BUILDS=0`, `CLEANUP_OK`.
