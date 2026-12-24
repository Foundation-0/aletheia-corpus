# Task: Formalize Zero-Collision `FermatCatalanConjecture` (+ check #208/#616) `of_abc` for `google-deepmind/formal-conjectures`

Goal: Add clean, sorry-free, CI-passing `of_abc` theorem(s) to `google-deepmind/formal-conjectures` on a fresh branch off `main` (do NOT touch branch `feat/erdos-936-factorial-and-sub-one-of-abc`!).

## Setup (Safe Worktree — Do NOT disturb existing branch!)
1. Inspect git branches/remotes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/fc_fast_push`.
2. Create a clean git worktree at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/fc_wt_fermat_catalan` on a new branch `feat/fermat-catalan-of-abc` branched from `main` (or `upstream/main` — whichever tracks `google-deepmind/formal-conjectures` `main`).
3. Check the EXACT existing contents of:
   - `FormalConjectures/Wikipedia/FermatCatalanConjecture.lean`
   - `FormalConjectures/ErdosProblems/936.lean` (from our PR #10793 branch `feat/erdos-936-factorial-and-sub-one-of-abc` via `git show feat/erdos-936-factorial-and-sub-one-of-abc:FormalConjectures/ErdosProblems/936.lean` — to match the EXACT `FormalConjectures` `AbcConjecture` import, `@[category research solved, AMS ...]`, docstring style, and Lean `v4.34.1` Mathlib API that just passed `formal-conjectures` CI 100% GREEN!)
   - `FormalConjectures/Wikipedia/AbcConjecture.lean` (or wherever `abc_conjecture` is defined)
   - Also briefly inspect `FormalConjectures/ErdosProblems/208.lean` (just 30 lines) to see if it's also a 1-shot `of_abc` corollary.

## Target Proof: `FormalConjectures/Wikipedia/FermatCatalanConjecture.lean`
Prove the `of_abc` variant of Fermat–Catalan matching the exact statement in `FermatCatalanConjecture.lean`!
Mathematical proof sketch (elementary, 100% exact):
- Suppose $a^m + b^n = c^k$ with $a,b,c \ge 1$, $\gcd(a,b,c)=1$ (equivalently pairwise coprime), and $\frac{1}{m} + \frac{1}{n} + \frac{1}{k} < 1$ (with $m,n,k \ge 1$; note $m,n,k \ge 2$ is forced).
- Classical elementary inequality (verify cleanly by case split on the ordered triple $(p \le q \le r)$):
  if $p, q, r \in \mathbb{N}$ satisfy $p,q,r \ge 1$ and $\frac{1}{p} + \frac{1}{q} + \frac{1}{r} < 1$, then $\frac{1}{p} + \frac{1}{q} + \frac{1}{r} \le \frac{41}{42}$ (achieved uniquely by $\{2, 3, 7\}$!).
  Check: $p \ge 4 \implies \le 3/4 < 41/42$; $p = 3 \implies q \ge 3$ and if $q=3$ then $r \ge 4 \implies 11/12 \le 41/42$, if $q \ge 4$ then $\le 1/3 + 1/4 + 1/4 = 5/6 \le 41/42$; $p = 2 \implies q \ge 3$; if $q=3$ then $r \ge 7 \implies \le 1/2 + 1/3 + 1/7 = 41/42$; if $q=4$ then $r \ge 5 \implies \le 19/20 \le 41/42$; if $q \ge 5$ then $\le 1/2 + 2/5 = 9/10 \le 41/42$. Done by `omega` / `norm_num`!
- Now for $A = a^m$, $B = b^n$, $C = c^k$ with $A + B = C$ and $\gcd(A, B) = 1$:
  $\operatorname{rad}(A B C) = \operatorname{rad}(a^m b^n c^k) \le a b c \le C^{1/m} C^{1/n} C^{1/k} = C^{1/m + 1/n + 1/k} \le C^{41/42}$.
- Apply the `abc` conjecture with $\varepsilon = 1/84$ (so $(1 + \varepsilon) \cdot (41/42) = (85/84)(41/42) < 1$):
  there are only finitely many coprime triples $(A, B, C)$ with $A + B = C$ and $C > \operatorname{rad}(ABC)^{1 + 1/84}$ (or $C > K_\varepsilon \operatorname{rad}(ABC)^{1+\varepsilon}$ depending on the exact `abc_conjecture` definition in `FormalConjectures`!).
- Therefore $C = c^k$ is bounded above by a constant $M$ (since $C \le K_\varepsilon C^{41(1+\varepsilon)/42}$ bounds $C$ uniformly, and the finitely many exceptions also have bounded $C$), hence $A, B, C \le M$, so the set of solutions `(a^m, b^n, c^k)` (or exact tuple type in `FermatCatalanConjecture.lean` — CAREFULLY check whether the file quantifies over `(a^m, b^n, c^k)` triples or `(a,b,c,m,n,k)` tuples, since `1^m = 1` gives infinitely many `m` if `a=1` unless `a,b,c` or `{a^m,b^n,c^k}` is guarded! Match the exact statement in `FermatCatalanConjecture.lean`!).

## Verification & Commit
1. Check Lean toolchain in `fc_wt_fermat_catalan/lean-toolchain`. If `fc_fast_push/.lake` already has cached Mathlib `.olean`s, symlink or build `FormalConjectures.Wikipedia.FermatCatalanConjecture` cleanly! Do NOT download multi-GB cache from scratch if it would time out; check `ls -la fc_fast_push/.lake` first! If `fc_fast_push/.lake` has Mathlib built, symlink `.lake` or run `lake build FormalConjectures.Wikipedia.FermatCatalanConjecture` (`RC=0`, `0` `sorry`, `0` warnings).
2. Ensure zero internal IDs, zero local paths, exact `FormalConjectures` linter/category/AMS compliance.
3. Commit cleanly on `feat/fermat-catalan-of-abc` (do NOT push!).
4. Write a crisp `<=25L` receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/FC_FERMAT_CATALAN_READY.md`
   including commit SHA, exact theorem name/signature, build verification RC, and a 2-line note on `ErdosProblems/208.lean`.
