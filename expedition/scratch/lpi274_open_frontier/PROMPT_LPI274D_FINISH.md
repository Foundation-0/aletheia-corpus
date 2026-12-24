You are finishing `LPI-274D` (Items 2 and 3 on `Foundation-0/verge`) inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_wt` (branch `feat/hash-cons-dag-and-library-interning`).

## Work Already Completed in Worktree (DO NOT REDO!)
Your prior 51-turn run already implemented the core changes in:
- `verge/ef_compression.py`
- `verge/lean_axiom_auditor.py`
- `verge/subterm_factoring.py` (new)
- `verge/cli.py`

## Your Focused Finish Checklist (`480s` budget — KEEP IT CRISP & FINISH!)
1. Inspect your existing edits (`git status`, `git diff --stat`, `verge/subterm_factoring.py`) and complete any unfinished wiring or edge cases.
2. Add/update targeted unit and adversarial fixtures in `tests/`:
   - Item 2: no duplicate `(op, args, ...)` keys, interned vs raw target polynomial equality, exact interned counts on the `N` grid, honest bit-cost model (opcode + pointer + literal bits, `DEF_REF` fixed).
   - Item 3: library-wide interner fixtures for nested `MData`, binder renaming, distinct universe levels, loose bound variables; `library_nodes <= sum(per_theorem_nodes)`; invariance to theorem order; shared-closure ratio alongside inlining reuse ratio; closed-subterm greedy factoring verifying preserved theorem statements, per-theorem DI-1 axiom subset, strict `efTotal < baseTotal`, and `leanchecker --fresh` pass!
3. Update `README.md` and `docs/PREREGISTRATION.md` where exact headline ratios (`160.0x` -> honest interned counts) or schema descriptions appear.
4. Run ALL repo tests & exact `.github/workflows/ci.yml` commands locally (including 3-mode R4 parity `-I -B`, `-I -O -B`, `-I -B -W error`, `pytest`, and `65/65` empty axiom lines) and fix any failure until 100% green!
5. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes README.md` (and any other edited `.md` doc) until `0F/0W` (zero em/en dashes `U+2014`/`U+2013`, zero internal IDs, blank lines between list items so paragraphs stay <420 chars).
6. Write `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_pr_body.md` (concise technical PR body noting base branch is `fix/di1-gate-and-falsifiable-oracles`, before/after `N=10,12` ratios, library-wide interning & greedy factoring measurements, test/CI receipt, zero em/en dashes, zero internal IDs, zero AI attribution) and verify `verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_pr_body.md` returns `0F/0W`!
7. Commit cleanly on `feat/hash-cons-dag-and-library-interning` using:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" git commit -m "..."`
   DO NOT run `git push` or `gh pr create`. Print a <=15 line summary with commit SHA, exact measurements, test results, and `apros` receipt.
