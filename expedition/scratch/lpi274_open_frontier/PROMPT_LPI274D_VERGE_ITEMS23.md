You are implementing **Items 2 and 3** from your own prior M3/M9 compression audit on `Foundation-0/verge` inside the git worktree `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_wt` (branch `feat/hash-cons-dag-and-library-interning`, stacked cleanly on top of PR #32 `origin/fix/di1-gate-and-falsifiable-oracles` which already closed Items 1 & 4).

## Exact Requirements (Strict Verification + Zero Regressions)
Work strictly inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_wt` (do NOT inspect parent directories or use web search).

### Item 2: Hash-Cons `ProofDAG` & Honest Bit-Cost Model (`verge/ef_compression.py`)
1. **Hash-cons `ProofDAG._add_node`** on exact structural key `(op, args, value)` (or `(op, args)` + literal/payload where applicable) so NO duplicate `(op, args, ...)` nodes are ever emitted (fixing the duplicate `VAR` emission in the Frege DAG baseline!).
2. **Honest bit-cost model:** charge opcode, pointer, and literal bits honestly (not just coefficient bits), and fix `DEF_REF` so it does NOT re-charge the entire referenced polynomial! Keep exact integer/rational arithmetic (ZERO floats in any core invariant or test).
3. Verify that:
   - Interned and raw builds evaluate to the EXACT same target polynomials on the full `N` grid!
   - The `10x` kill gate still passes with honest interned counts (`N=10` drops from inflated `160.0x` to honest `~53.4x`, `N=12` to `~76.1x`, attributable genuinely to definitions rather than duplicate variables).
   - Update schema/version fields, `tests/test_verge_independent.py` (and add targeted hash-cons & bit-cost unit tests!), and update `README.md` and `docs/PREREGISTRATION.md` where exact headline numbers appear (keep prose crisp, zero em/en dashes, zero internal IDs!).

### Item 3: Library-Wide Interning, Nested MData Stripping, Shared-Closure Ratio & Closed-Subterm Factoring (`verge/lean_axiom_auditor.py`)
1. **Library-wide shared interner across all target-module theorems:**
   - Replace per-theorem isolated tables with a library-wide shared structural DAG interner keyed on `(constructor, child_ids, payload)` ignoring binder names, with **recursive nested `MData` stripping** (not just outer `stripMData`!) and preserving universe levels & loose bound variables accurately (NO beta-normalization!).
   - Verify mathematically & via fixtures: library-wide node count `<=` sum of per-theorem node counts, result is **invariant to theorem order**, and fixtures explicitly test nested metadata, binder renaming, distinct universe levels, and loose bound variables.
2. **Shared-closure reuse ratio + iterative topological DP:**
   - Fix the recursion-limit risk by using iterative topological order, fix the `cnt - 1` undercount per shared constant, and report the **shared-closure ratio** alongside the inlining reuse ratio!
3. **Closed-subterm greedy factoring engine:**
   - Implement exact closed-subterm gain scoring `(k - 1) * s - k - c_def` (strictly closed subterms with `0` loose bvars!), greedy selection with exact post-pick recomputation, and verify on real Lean fixtures that factored proof libraries preserve exact theorem statements, satisfy per-theorem DI-1 axiom subset checks, achieve a strict total DAG node decrease (`efTotal < baseTotal`), and compile + pass `leanchecker --fresh`!
4. Also fix the small audit items if quick & clean (iterate dead-binder liveness to a fixpoint; check `verify-physics-conservation-braid.yml` missing key if present).

## Verification & Clean Local Commit
1. Run ALL existing tests + new tests (`pytest`, 3-mode R4 parity checks `-I -B`, `-I -O -B`, `-I -B -W error`, live Lean auditor tests, `65/65` empty axiom lines — check `.github/workflows/ci.yml` to run the EXACT CI commands locally!).
2. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes README.md` (and any updated doc) and write `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_pr_body.md` passing `verify_apros_gate.py --dupes` with `0F/0W`! (Zero em/en dashes, zero internal IDs, zero AI attribution!)
3. Commit cleanly on `feat/hash-cons-dag-and-library-interning` using:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" git commit -m "..."`
   DO NOT run `git push` or `gh pr create` — leave the clean local commit and PR body ready for the coordinator.
4. Print a compact <=15 line summary with commit SHA, exact before/after `N=10,12` ratios, live library-wide interning & greedy factoring `Delta_K` measurements, CI/test pass counts, and `apros` `0F/0W` receipt.
