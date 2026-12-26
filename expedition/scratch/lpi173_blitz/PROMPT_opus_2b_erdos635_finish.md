# Continuation: Finish & Stage Exact Erdős #635 Window Theorem in Foundation-0/math0

You are resuming an interrupted pure-math Lean 4 formalization whose work is ALREADY saved on disk at:
- Workdir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/opus_2_erdos_wave5/work/` (including `lean/T1.lean`, `lean/T2.lean`, `lean/T3.lean`, `mt.c`, `mt2.c`, `mt3.c`, `mt.txt`, `claimB.py`, `claimE.py`, `claimL.py`, `pairrule.py`, `pnl*.py`, `cover.py`, `restricted.py`, `greedy.py`, `mis635.c`)
- Pre-cloned staging repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_opus_erdos_wave5` (already on `origin/main` for `Foundation-0/math0`)

## Your Exact Mission
1. Inspect `work/lean/T3.lean` and your existing computational scripts (`mt3.c`, `claim*.py`, `pnl*.py`) to pick up EXACTLY where the previous run stopped (`T3.lean` already defines `Conflict`, `Admissible`, `card`, `IsMaxCard`, `F t N`, and proves `upper_low` for `N < 4*t` and `upper_mid` for `4*t ≤ N < 6*t`).
2. Complete the full theorem suite in clean Pure-`Init` Lean 4.36.0 (0 `sorry`, 0 custom `axiom`, 0 `native_decide`, `-DwarningAsError=true`, axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`):
   - Finish ALL remaining regimes (e.g., upper bound for $N \ge 6t$ or the exact phase boundary where $F(t,N)$ holds vs transitions — check your exact C/Python findings honestly! If $F(t,N)$ is exact on a sharp window $N < c t$ and transitions beyond $c t$, prove BOTH the exact `IsMaxCard t N (F t N)` on the full exact window AND the sharp transition/witness beyond it — Law 4 honesty, zero overclaiming!).
   - Prove the matching explicit admissible lower-bound construction(s) realizing `F t N` so you get the full `IsMaxCard t N (F t N)` equality theorem (not just upper bounds)!
   - Also check `formal-conjectures` Erdős #635 statement (and check whether any $t=1$ or $t\ge 1$ Erdős #635 corollary follows; document clearly what is proved vs what remains open for Erdős #635).
   - Add a `CheckAxioms.lean` module printing axioms of all main theorems.
3. Build & verify every Lean module under Lean 4.36.0 (`$HOME/.elan/bin/lean` / `lake build`) with `-DwarningAsError=true`, AND run `$HOME/.local/bin/leanchecker -v` AND `$HOME/.local/bin/leanchecker --fresh` on every module (pure-`Init` runs in seconds!).
4. Write an independent zero-shared-code exact integer Python verifier (`verify.py`, 0 `float`, 0 bare `assert` — raise `ValueError` on mismatch) that independently checks exhaustive exact maximum independent sets / admissible sets across hundreds of `(t, N)` pairs + negative controls (conflicting pairs rejected, above-maximum impossible), and verify `3× R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout).
5. Stage cleanly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_opus_erdos_wave5` on a clean descriptive branch (e.g. `feat/erdos-635-window-exact-max-card`), following `Foundation-0/math0` layout, with:
   - Clean `README.md` in crisp mathematical prose (no hype, honest scope, exact formulas, reproduction commands, ZERO internal IDs, ZERO model/CLI/vendor names, ZERO host paths `[REDACTED_SECRET:unix_home_path]`).
   - Author & Committer strictly `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (NO `Co-Authored-By`, NO `.olean`/binaries/build caches).
   - Commit locally ONLY — DO NOT `git push` or `gh pr create`!
6. Write:
   - Clean PR body at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/opus_2_erdos_wave5/PR_BODY.md` (crisp mathematical prose, ZERO leaks/internal IDs/model names).
   - Compact `<=15L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/opus_2_erdos_wave5/RECEIPT.md` with branch name, commit SHA, exact theorem count, `leanchecker -v/--fresh` results, `3× R4` check count, exact window/formula proved, and PR title.
