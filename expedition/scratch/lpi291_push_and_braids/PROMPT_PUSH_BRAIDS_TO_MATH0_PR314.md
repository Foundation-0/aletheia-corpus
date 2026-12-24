# Push Verified Braid A (Universal ALL-omega>=3 + 14 Lean thms), Braid B (Clebsch 2K2 Cut), and Certified sqrt(eps) Stability Upgrade to Foundation-0/math0 PR #314

You are adding three verified follow-up packages to the existing open PR #314 on `Foundation-0/math0` (branch `feat/uniform-odd-girth-spectral-turan-union-closed`).
**CRITICAL:** Do NOT touch `site/`! Do NOT put the git worktree in `/tmp` — create it on disk at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_pr314`.

## Source Artifacts (all under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/`)
1. **Braid A -> `studies/weighted-spectral-turan-rank3/universal_all_omega/`:**
   - `braid_a/BRAID_A_RANK3_CONE_OBJECT.md` -> `REPORT.md`
   - `braid_a/verify_braid_a_exact.py` -> `verify_braid_a_exact.py`
   - `braid_a/BraidAUniversalRank3.lean` -> `BraidAUniversalRank3.lean`
   - `braid_a/braid_a_moments.tsv`, `braid_a/braid_a_moments.svg`, `braid_a/braid_a_spectra.tsv`
   - Add a 3-line summary + link in `studies/weighted-spectral-turan-rank3/README.md`.
2. **Braid B -> `studies/odd-girth-uniform-bound-and-cut-redundancy/clebsch_2k2_cut_and_cone/`:**
   - `braid_b/BRAID_B_PRICING_CLEBSCH_CONE.md` -> `REPORT.md`
   - `braid_b/verify_braid_b_exact.py` -> `verify_braid_b_exact.py`
   - `braid_b/six_flag_squares.json` -> `six_flag_squares.json`
   - Also check `verify_braid_b_exact.py` to make sure it finds `six_flag_squares.json` relative to its own directory (not hardcoded paths).
3. **Certified O(eps^{1/2} N^2) Stability Proof -> `studies/odd-girth-uniform-bound-and-cut-redundancy/SQRT_EPS_STABILITY_PROOF.md`:**
   - Copy `sqrt_eps_audit/AUDIT_SQRT_EPS_STABILITY.md` as `SQRT_EPS_STABILITY_PROOF.md`, and clean any internal meta-audit phrasing (e.g., replace any "candidate" / "audit" / internal tracking IDs / host paths / em-en dashes with clean direct mathematical exposition presenting the certified bound `ed(G) <= n^3 sqrt(2 M_n) sqrt(eps) N^2` with `C_7 < 12368`, `C_9 < 55920`, preserving every exact mathematical inequality and proof step!).
   - Add a 4-line summary + links for Braid B and the certified `sqrt(eps)` stability proof in `studies/odd-girth-uniform-bound-and-cut-redundancy/README.md`.

## Exact Verification & Hygiene Steps
1. Create disk worktree:
   `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 fetch origin && git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree add [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_pr314 feat/uniform-odd-girth-spectral-turan-union-closed`
   Verify `HEAD` matches `origin/feat/uniform-odd-girth-spectral-turan-union-closed` (`d2d90820...`).
2. Copy and clean the files into the two study directories above. Ensure ZERO em/en dashes (`—`/`–`), ZERO `[REDACTED_SECRET:unix_home_path]` host paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Cluster *`, `Track S*`, `KG-*`, `Braid A`/`Braid B` meta-labels replaced with descriptive mathematical titles if appropriate — keep `audit_hygiene.py` 100% happy!), ZERO private repo names, ZERO `__pycache__`.
3. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py` on EVERY added and modified file; fix any reported finding until `ok=True` on all files.
4. Re-verify inside the worktree:
   - `lean` check on `studies/weighted-spectral-turan-rank3/universal_all_omega/BraidAUniversalRank3.lean` (find the active `lean` binary via `which lean` or `$HOME/.elan/bin/lean`; confirm `rc=0`, `0 sorry`, `0` axioms).
   - 3-mode strict R4 (`-I -B`, `-I -O -B`, `-I -B -W error` with `PYTHONDONTWRITEBYTECODE=1`) on both `verify_braid_a_exact.py` and `verify_braid_b_exact.py` (confirm `rc=0` and bit-identical stdout + SHA-256).
   - Confirm zero bare `assert`s in both `.py` files and zero `__pycache__` anywhere in the worktree.
   - Confirm `git diff --name-only` has ZERO edits to `site/`.
5. Commit cleanly (`git add ... && git commit -m "Add universal all-omega>=3 rank-3 Lean proof, 2K2-conditioned Clebsch cut, and sqrt(eps) stability proof"`), push to `origin feat/uniform-odd-girth-spectral-turan-union-closed`, and post a concise, `apros`-clean update comment on PR #314 (`gh pr comment 314 -R Foundation-0/math0 ...`).
6. Remove the disk worktree cleanly (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_pr314`) and verify it is gone.
7. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/RECEIPT_PR_MATH0_BRAIDS.md` (STRICTLY <= 22 lines) with:
   - PR URL (`https://github.com/Foundation-0/math0/pull/314`), pushed commit SHA, comment URL
   - Added/modified files list
   - Lean check result (`BraidAUniversalRank3.lean`, 14 theorems, 0 sorry, 0 axioms)
   - 3-mode R4 stdout SHA-256 for both `verify_braid_a_exact.py` and `verify_braid_b_exact.py`
   - `audit_hygiene.py` status (`ok=True`, 0 issues) and `site/` untouched
   - Worktree removal confirmed
