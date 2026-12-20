# Task: Finalize `atlas-lean` Worktrees, Mathlib Cache & Shared `abc` Contract (Repo Already Cloned!)

`[REDACTED_SECRET:unix_home_path]/Projects/atlas-lean-work` is ALREADY cloned! Do NOT re-clone it. Start immediately from `[REDACTED_SECRET:unix_home_path]/Projects/atlas-lean-work`.

## Steps
1. **Remotes & Branches (Fast):**
   - Check `git remote -v` in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-lean-work`. Ensure `origin` points to `https://github.com/ahrazzle/atlas-lean.git` (or git SSH/gh auth) and `upstream` points to `https://github.com/facebookresearch/atlas-lean.git`.
   - Fetch `upstream main` and `origin feat/fermat-catalan-beal-from-abc feat/erdos-367-935-393-from-abc feat/erdos-936-977-364-from-abc` (use `--no-tags` to stay fast!).
   - Check `git log --oneline -n 5` on each of the 3 branches vs `upstream/main`.
2. **Inspect Repo Rules & Existing Symbols on `upstream/main`:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/atlas-lean-work/AGENTS.md`, `lakefile.toml`, `lean-toolchain`, `.github/workflows/*.yml`, and relevant sections of `CONTRIBUTING.md` (`Graph:`, `Place:`, `Source:`, copyright header, `WantedExt` vs `MathlibExt` rules, `formalization.yaml`, test files `*Test`).
   - Search `upstream/main` (`rg`) for:
     - ALL existing `abc` / `Abc` declarations across `WantedExt/`, `MathlibExt/`, `Domains/`, `Atlas/` (record exact file paths, module names, declaration names, and verbatim Lean types!).
     - ALL existing `powerfulPart`, `IsKFull`, `ascFactorial`, `squareful` declarations in `MathlibExt/` and `WantedExt/` (record exact module paths and verbatim signatures!).
     - Exact valid `Graph:` and `Place:` planned page strings in `atlas-lean` (check `formalization.yaml`, `mkdocs.yml`, `blueprint/`, `docs/`, `Atlas/`, and existing `MathlibExt/NumberTheory/*.lean` files!) relevant to:
       - `abc` conjecture
       - Fermat–Catalan / Beal (`#59233`)
       - Erdős `#367`, `#935`, `#393` consecutive blocks & factorial width (`#59231`)
       - Erdős `#936`, `#977`, `#364` powerful numbers (`#59229`)
     - Check if `library/` is a directory or if the files live at top-level `MathlibExt/...` vs `library/MathlibExt/...` on the 3 PR branches vs `upstream/main`! (Check `git diff --stat upstream/main...origin/feat/fermat-catalan-beal-from-abc` etc.!)
   - Check the exact `google-deepmind/formal-conjectures` commit SHA and file paths for the adapted statements (`gh api repos/google-deepmind/formal-conjectures/commits/main --jq .sha` and search paths for `364`, `367`, `393`, `935`, `936`, `977`, `FermatCatalan`, `Beal`, `Abc`).
3. **Design ONE Exact Shared `abc` Contract Across All 3 PRs:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/PR_59233_CONTEXT.md`, `PR_59231_CONTEXT.md`, `PR_59229_CONTEXT.md`, and `REPO_RULES.md`.
   - Design ONE exact shared `abc` bridge file/module (exact file path matching the repo's layout, exact Meta copyright header, exact `Graph:`/`Place:`/`Source:` metadata, exact proposition & bridge theorem names connecting positive-natural / finite-exception / signed-integer `WantedExt` formulations, keeping the wanted conjecture in `WantedExt` as a hypothesis, NEVER an imported proof!).
   - Make sure ALL 3 PRs can include this EXACT byte-identical shared `abc` bridge file (or import it cleanly) with ZERO conflicts between them!
4. **Mathlib Prebuilt Cache & 3 Clean Worktrees:**
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/atlas-lean-work/lake-manifest.json` vs `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/lake-manifest.json` (see if Mathlib rev matches!).
   - Run `lake exe cache get` (or `lake update`/cache download per CI workflow — do NOT compile Mathlib from source! If `lake exe cache get` works, run it ONCE in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-lean-work`).
   - Create the 3 clean git worktrees on our 3 PR branches (checkout local branches tracking `origin/...` so fixers can commit directly!):
     - `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59233` (`feat/fermat-catalan-beal-from-abc`)
     - `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231` (`feat/erdos-367-935-393-from-abc`)
     - `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59229` (`feat/erdos-936-977-364-from-abc`)
   - Note how each worktree can reuse the prebuilt `.lake/packages` (e.g., symlink read-only `.lake/packages` from `[REDACTED_SECRET:unix_home_path]/Projects/atlas-lean-work/.lake/packages` into each worktree's `.lake/packages` while keeping each worktree's own `.lake/build` separate — test on one small file with `lake build` to confirm fast seconds-long build!).
5. **Write Outputs:**
   - Full detailed contract & API reference: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_CONTRACT_FULL.md`
   - Compact `<= 38 lines` (<= 150 chars/line) executive summary: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atlas_lean_pr_reviews/SHARED_CONTRACT.md`

Do NOT push anything to GitHub yet.
