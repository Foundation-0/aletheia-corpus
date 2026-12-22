# Package `Foundation-0/math0` Study PR: `studies/posdiff-small-n-and-lean/`

You are staging a clean, CI-green, `apros`-compliant git branch in an NVMe worktree for `Foundation-0/math0`. Do NOT push or run `gh pr create` (the coordinator will push and open the PR standalone).

## Step 1 — Read Mandatory Writing Skill & Law-4 Prior-Art Summary
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and inspect `[REDACTED_SECRET:unix_home_path]/Projects/math0/studies/` + `.github/workflows/` to match exact repo conventions!).
2. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/PRIOR_ART_POSDIFF_SUMMARY.md` (`19 lines`) — **HONEST LAW-4 ACCOUNTING IS PARAMOUNT HERE!**
   - **What is ALREADY in the 2026 literature (`N1` — DO NOT claim as new!):**
     - Exact exponent `1/2` and `h(n) <= sqrt(n) exp(C sqrt(log n))` (ProofCouncil, `arXiv:2607.09474`, July 2026, Thm A.1; our Twisted Doubling construction matches their separated suspension, with minor technical variant of `2^k` dimension efficiency and explicit constant `4.1`).
     - Universal lower bound `h(n) >= ceil(sqrt(2n-1))` is WEAKER than ProofCouncil Prop A.4 `(1 + sqrt(8n-7))/2` (best known lower bound is `sqrt(n) exp(c sqrt(log n / log log n))` by Sarfraz-Ahmed, Zenodo 23481037, Oct 2026).
     - `h_2(n) = Theta(n^{2/3})` (Freiman-Lev / Granville-Roesler) and fixed-dimension recursion `e_d` (Sarfraz-Ahmed Thm 1.2).
   - **What IS genuinely novel / useful (`N2` candidate & clean packaging):**
     - **Result 6 (`N2` candidate):** Exact small-`n` values **`h(n) = n` for all `n <= 6` and `h(7) = 6` across ALL dimensions `d >= 1`**, certified via exact extreme-vector decision trees (`certs/tree2.txt..tree6.txt`, `232,802` extreme vectors for `n = 6`), with explicit verification of why bounded-box trees are insufficient!
     - **Zero-import Lean 4 formalization (`PosDiffBounds.lean`, Lean 4.36.0 & 4.37.1, 0 `sorry`, 0 `native_decide`, standard axioms only):** standalone mathlib-free formal proof of the `2^k`-dimension Twisted Doubling upper bound, exponent `1/2`, product bound, lower bound, and hexagon witness.

## Step 2 — Create Clean NVMe Worktree
1. In `[REDACTED_SECRET:unix_home_path]/Projects/math0`, create worktree `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_posdiff` on new branch `study/posdiff-small-n-and-lean` from `origin/main`.

## Step 3 — Stage `studies/posdiff-small-n-and-lean/`
Copy from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff/`:
- `PosDiffBounds.lean`
- `verify_posdiff.py`
- `REPORT_POSDIFF.md`
- `certs/tree2.txt`, `certs/tree3.txt`, `certs/tree4.txt`, `certs/tree5.txt`, `certs/tree6.txt` (verify `tree6.txt` size — if `certs/` is large >2 MB, check `du -sh` first and keep clean; DO NOT include discarded `t6a.txt`/`t6b.txt`!).

Update `REPORT_POSDIFF.md` with a crisp top **Prior-Art & Scope Note** explicitly citing ProofCouncil (`arXiv:2607.09474`, July 2026) and Sarfraz-Ahmed (Zenodo 23481037, Oct 2026), clearly distinguishing the independent rediscovery of exponent `1/2` / `e_d` (`N1`, minor `2^k` dimension variant) from the genuinely new exact all-dimension small-`n` certificate (`h(n) = n` for `n <= 6`, `h(7) = 6`) and zero-import Lean 4 proof!

Write `studies/posdiff-small-n-and-lean/README.md` AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/PR_BODY_POSDIFF.md` (do NOT commit `PR_BODY_POSDIFF.md` inside the repo!) strictly in Raz's **`apros`** voice (`0` em/en dashes, `0` model/vendor/CLI/internal names, `0` `/home/` paths!).

## Step 4 — Verification & Clean Local Commit
1. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on `README.md`, `REPORT_POSDIFF.md`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/PR_BODY_POSDIFF.md` -> MUST pass `0F/0W`!
2. Run BOTH Lean 4.36.0 and Lean 4.37.1 (`TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-tmp`) on `PosDiffBounds.lean`, AND 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_posdiff.py` inside the worktree!
3. Check ZERO `/home/`, ZERO model/vendor/CLI/internal names, ZERO em/en dashes.
4. Commit cleanly in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_posdiff` with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
5. Return a crisp <=20 line receipt with branch name, commit SHA, file list, `verify_apros_gate.py` result, and Lean/R4 verification status!
