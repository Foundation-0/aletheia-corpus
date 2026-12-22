# Package `Foundation-0/math0` Study PR: `studies/nonsplit-brouwer-k3-stability/`

You are staging a clean, CI-green, `apros`-compliant git branch in an NVMe worktree for `Foundation-0/math0`. Do NOT push or run `gh pr create` (the coordinator will push and open the PR standalone).

## Step 1 — Read Mandatory Writing Skill & Referee Notes
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and inspect `[REDACTED_SECRET:unix_home_path]/Projects/math0/studies/` + `.github/workflows/` to match exact repo conventions!).
2. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/REFEREE_BROUWER_K3_R2_ASTRA.md` (`37 lines`).

## Step 2 — Create Clean NVMe Worktree
1. In `[REDACTED_SECRET:unix_home_path]/Projects/math0`, create worktree `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_brouwer_k3` on new branch `study/nonsplit-brouwer-k3-stability` from `origin/main` (clean/recreate if already present).

## Step 3 — Stage `studies/nonsplit-brouwer-k3-stability/`
Copy from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3/`:
- `BrouwerK3Sharp.lean`
- `verify_brouwer_k3.py`
- `REPORT_BROUWER_K3.md`
- Plus for full reproducibility (`P1-Reproducibility` in referee report!): `work/bfs_k3_exact.cpp`, `work/gen.hpp`, `work/cert_k3_exact.txt` inside `studies/nonsplit-brouwer-k3-stability/cert/` (and update any path reference in `REPORT_BROUWER_K3.md` cleanly!).

**Apply ALL 6 remaining P1/P2 polish items from `REFEREE_BROUWER_K3_R2_ASTRA.md`:**
1. **P1 (Reproducibility):** Bundle `cert/bfs_k3_exact.cpp`, `cert/gen.hpp`, and `cert/cert_k3_exact.txt`, and clarify in `REPORT_BROUWER_K3.md` that `--cert-file` validates summary counts and index coverage while `bfs_k3_exact.cpp` regenerates the `n <= 10` spectral log.
2. **P1 (Python line 749 overclaim):** Add the missing non-split-blow-up hypothesis in the printed/commented statement near line 749 of `verify_brouwer_k3.py` (noting `H = K_3, Delta = 0` gives `Phi_2 = 0`, while Theorem 10 requires non-split blow-ups).
3. **P2 (Verification count):** Update the reported check count in `REPORT_BROUWER_K3.md` to match the exact output of `verify_brouwer_k3.py` (`329,910` checks!).
4. **P2 (Theorem 6b one-sided phrasing):** Clarify that Theorem 6b is a one-sided limit inequality (citing `H = K_2, Delta = (1,1), l = 2` where blow-ups have gap 3 and `Phi = 4`, while compactness holds unchanged).
5. **P2 (Section 12 line 413 cone equality):** Distinguish the tied case `a = nu_k` where the fraction is `0/0` (noting the cone identity independently supplies equality).
6. **P2 (Evidence scope):** State crisply that 481 of 579 hub comparisons are certified (all 579 non-violated), 1,472 peeling tests check non-violation, exact descent covers `N = 7, k = 2, 3`, and `N = 11..16` are floating-point numerical evidence only.

Write `studies/nonsplit-brouwer-k3-stability/README.md` AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/PR_BODY_BROUWER_K3.md` (do NOT commit `PR_BODY_BROUWER_K3.md` inside the repo!) following **`apros`** strictly:
- Raz's authentic voice (plain, direct, honest about both proved theorems AND the fact that `c_3 > 0` and `c_3 = 2 - sqrt 2` remain open!).
- Cite exact prior art honestly (Kothari-Tudose `arXiv:2606.12197` Brouwer claim without quantitative slack; `arXiv:2607.03388`/`2607.17293` on cographs; Haemers-Mohammadian-Tayfeh-Rezaie 2010 `HMT` for `gap_2 >= 0` and trees).
- ZERO em dashes (`U+2014`), ZERO en dashes (`U+2013`), ZERO model/vendor/CLI/internal names, ZERO `/home/` paths!

## Step 4 — Verification & Clean Local Commit
1. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on `studies/nonsplit-brouwer-k3-stability/README.md`, `studies/nonsplit-brouwer-k3-stability/REPORT_BROUWER_K3.md`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/PR_BODY_BROUWER_K3.md` -> MUST pass with `0F/0W`!
2. Run BOTH Lean 4.36.0 and Lean 4.37.1 (`TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-tmp`) on `BrouwerK3Sharp.lean`, AND run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_brouwer_k3.py` (both standalone AND with `--cert-file cert/cert_k3_exact.txt` if supported)!
3. Verify ZERO `/home/`, ZERO model/vendor/CLI/internal names, ZERO em/en dashes.
4. Commit cleanly in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_brouwer_k3` with:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
5. Return a crisp <=20 line receipt with branch name, commit SHA, file list, `verify_apros_gate.py` result, and Lean/R4 verification status!
