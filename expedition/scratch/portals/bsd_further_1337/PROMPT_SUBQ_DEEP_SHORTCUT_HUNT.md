# LPI-191 Deep Non-Generic Weak BSD Proof-Shortening Hunt (`1337isnot1337/bsd-further`)

You are hunting for **genuinely unique, high-leverage, net-negative-line / net-negative-module shortcuts** inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo` (`main`, `7dea51c0`) that **actually shrink the Weak BSD dependency closure** measured by `scripts/check-imports.sh main`, using our unique mathematical insights — **NOT** starter issues!

**CRITICAL RULES:**
- **DO NOT run `lake build`, `lake clean`, `lake update`, or `lake exe cache get`!** (Preserve the 9,608 warmed `.olean`s in `.lake/`.)
- First run `git -C scratch/portals/bsd_further_1337/repo diff --name-only origin/main...origin/shared-costs > scratch/portals/bsd_further_1337/shared_costs_files.txt` and **STRICTLY EXCLUDE** every file/subtree touched by open Draft PR `#4` (`shared-costs`)!
- Also check `gh pr list --repo 1337isnot1337/bsd-further --state all --limit 30 --json number,title,state,headRefName` so we do NOT collide with any open or recently merged PR.

## Hunt Targets (Outside `shared-costs`!)
Use `lean --run checks/Closure.lean . --list` or directory line-count profiling (`wc -l`) on `OAI/` to find the **biggest heavy subtrees NOT touched by `shared-costs`**, then inspect the exact Lean proofs for structural collapses:
1. **Redundant intermediate abstractions / duplicated algebraic lemmas** (e.g., quadratic-form / Gram / determinant / Euler-factor / Frobenius trace / height / Witt-chain / polynomial-vanishing machinery where a single direct exact-algebraic identity deletes entire wrapper files or hundreds of lines!).
2. **Oversized or overly indirect analytic/combinatorial detours** inside `HeckeWeil`, `RADCOM` (outside `C02` if `shared-costs` touches `C02`), `TensorRate`, `Modularity`, or `Transcendence` where a sharper exact operator (e.g., direct Cauchy/Vandermonde/Hankel/Sylvester identity, shorter stopping-time/pigeonhole argument, or collapsing a multi-file indirection into a single lemma) cuts **>= 200–2,000+ lines** or deletes **>= 2–10 whole modules** from `checks/Closure.lean`!
3. Check specifically how `OAI/NumberTheory/HeckeWeil/Flats/Induction.lean` achieved its big reduction (mentioned in `CONTRIBUTING.md`: *"starting induction on a line let us remove a separate construction of a plane"*) and hunt for **analogous dimensional / inductive / symmetry collapses** elsewhere in the 14,071-module closure!

## Deliverables
1. Detailed target map: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/DEEP_SHORTCUT_TARGETS.md` listing the **Top 3 concrete, conflict-free net-negative-line/module shortcut targets** with:
   - Exact module path(s), current line/module count in `checks/Closure.lean`,
   - Confirmation of **ZERO overlap** with `shared-costs` and all open PRs,
   - Exact mathematical reason the detour is redundant and the exact replacement theorem/construction (with exact Lean types & caller signatures to preserve),
   - Estimated lines/modules deleted (`-N` lines, `-M` modules) and verification plan using the warmed `.olean` cache.
2. Crisp `<= 30`-line receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/RECEIPT_DEEP_SHORTCUTS.md`.
