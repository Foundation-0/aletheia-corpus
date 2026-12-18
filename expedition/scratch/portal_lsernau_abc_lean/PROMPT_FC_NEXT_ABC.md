# Task: Zero-Collision `of_abc` Closure(s) for `google-deepmind/formal-conjectures` (`#208`, `#1108`, `Beal`)

Goal: Pick the highest-value ZERO-collision open target among `FormalConjectures/ErdosProblems/208.lean`, `FormalConjectures/ErdosProblems/1108.lean`, and `FormalConjectures/Wikipedia/BealConjecture.lean`, prove its `of_abc` variant with ZERO `sorry` and `lake build --wfail` PASS, and commit on a clean worktree branch (do NOT push!).

## Step 1 — Collision & Statement Check (Fast!)
1. Run `gh pr list --repo google-deepmind/formal-conjectures --state open --search "208 OR 1108 OR Beal" --limit 30 --json number,title` to confirm ZERO open-PR collisions on the chosen file!
2. Inspect the exact Lean statements in:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/fc_fast_push/FormalConjectures/ErdosProblems/208.lean`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/fc_fast_push/FormalConjectures/ErdosProblems/1108.lean`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/fc_fast_push/FormalConjectures/Wikipedia/BealConjecture.lean`
3. Also check `fc_wt_fermat_catalan/FormalConjectures/Wikipedia/FermatCatalanConjecture.lean` (commit `95faaf9`) for exact `ABC.abc.variants.lt_constant_mul` style & conventions.

## Step 2 — Choose Best Zero-Collision Target(s) & Prove
- Priority 1: **`ErdosProblems/208.lean`** if it asks for the $s_{n+1} - s_n \ll_\varepsilon s_n^\varepsilon$ gap between consecutive squarefree numbers (Granville 1998: if $n+1, \dots, n+h$ are all non-squarefree, pick primes $p_i^2 \mid n+i$; or check the exact statement in `208.lean` — if `208.lean` is directly provable from `abc`, prove it!).
- Priority 2: **`ErdosProblems/1108.lean`** (powerful sums of distinct factorials — check exact statement!).
- Priority 3: **`Wikipedia/BealConjecture.lean`** (finiteness of coprime solutions to $A^x + B^y = C^z$ with $x,y,z \ge 3$ from `abc` — since $1/x + 1/y + 1/z \le 1$, and for $x,y,z \ge 3$ the only $(3,3,3)$ case is ruled out by Fermat's Last Theorem for $n=3$ which is ALREADY in Mathlib `FermatLastTheoremThree`! Wait: for $(x,y,z) \ge 3$ with $(x,y,z) \ne (3,3,3)$, we have $1/x + 1/y + 1/z \le 1/3 + 1/3 + 1/4 = 11/12 < 1$, so `abc` gives finiteness of coprime triples `(A^x, B^y, C^z)` AND `FermatLastTheoremThree` eliminates `(3,3,3)` unconditionally!! That's an AMAZING clean theorem: `beal_conjecture.variants.finite_of_abc` if not colliding with open PRs!).
- Pick ONE clean zero-collision file (do `ErdosProblems/208.lean` if directly closable cleanly in <=200 lines; otherwise `ErdosProblems/1108.lean` or `Wikipedia/BealConjecture.lean` — whichever gives the strongest clean `of_abc` theorem with ZERO open PR collision!).

## Step 3 — Clean Worktree, Build `--wfail`, Axiom Check, Commit
1. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/fc_fast_push`:
   `git worktree add -B feat/next-abc-closure ../fc_wt_next_abc upstream/main` (reuse `.lake` symlink from `fc_wt_fermat_catalan/.lake` or `fc_fast_push/.lake` so build takes <15s!).
2. Verify `lake build --wfail <Module>` (`RC=0`, `0` warnings, `0` `sorry`) AND `#print axioms` shows ONLY `[propext, Classical.choice, Quot.sound]`.
3. Zero internal IDs, zero local paths, no changes to existing conjecture statements.
4. Commit cleanly on `feat/next-abc-closure` (rename branch to descriptive `feat/<target>-of-abc`, do NOT push!).
5. Write `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/FC_NEXT_ABC_READY.md` with branch name, commit SHA, file path, exact theorem signature, axiom check, collision check result, and notes on the other two inspected files.
