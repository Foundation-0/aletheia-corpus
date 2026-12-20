# LPI-194 Strike A: Upgrade `Foundation-0/verge` (`m3-motif-scanner`) for Mathlib/Lake & Run Read-Only Kernel Motif + Axiom Scans on Live `1337isnot1337/bsd-further` (`70a78b29`)

## Context
- `scratch/portals/bsd_further_1337/repo` is now fast-forwarded cleanly to live `origin/main` (`70a78b29`, PRs #5–#26 merged) with ~9,608 warmed `.olean`s in `.lake/` (**NEVER delete or corrupt `.lake/`!**).
- `scratch/portals/verge_foundation0/pr28` has `Foundation-0/verge` PR `#28` (`feat/m3-motif-scanner`: kernel-measured cross-library proof motif scanner with DI-1 gate), and `pr27` has PR `#27` (`feat/m9-v2-axiom-pruning`).
- Your earlier excavation found that `pr28` currently overwrites `LEAN_PATH` (breaking Mathlib projects like `bsd-further`!) and lacks an exclude-list filter to skip `shared-costs` (PR `#4`).

## Part 1: Upgrade `verge` `m3-motif-scanner` for Mathlib + Exclude Filter (Isolated Branch Copy)
1. Work in a clean isolated git worktree/branch of `verge` under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/pr28_mathlib` (branch `feat/m3-mathlib-lake-env-and-exclude`, branched from `feat/m3-motif-scanner` — do NOT mutate `pr28` or push yet).
2. Fix `lean_motif_scanner` so it:
   - preserves `lake env` (inherits full Lake/Mathlib `LEAN_PATH` when `--use-lake-env` is set or `lakefile.*` exists, instead of clobbering `LEAN_PATH`!),
   - supports `--exclude-paths <file>` (skipping any module whose path matches an exclude list, e.g. `shared_costs_files.txt`!),
   - remains 100% compatible with Lean `4.34.1`, `4.35.0`, and `4.36.0` (verify against `pr28`'s own test suite / `--self-test` AND `3x R4` `-I -B`, `-I -O -B`, `-I -B -W error`!).

## Part 2: Run Read-Only `verge` Motif + Axiom Scans on Live `1337isnot1337/bsd-further` (`70a78b29`)
**CRITICAL SAFETY RULES:**
- Do **NOT** rebuild `WeakBSD` or write inside `scratch/portals/bsd_further_1337/repo/.lake/`! Read ONLY already-built `.olean`s (check which `OAI/NumberTheory/.../*.olean` files exist and are fresh against `70a78b29`, skipping any file modified since `7dea51c0` whose `.olean` is stale, OR copy just a tiny target sub-cluster to `/tmp/` if needed!).
- First pull live open PR #4 `shared-costs` file list + live open issues on `1337isnot1337/bsd-further` (`gh issue list --repo 1337isnot1337/bsd-further --state open --limit 30`, `gh pr view 4 --repo 1337isnot1337/bsd-further --json files`) + list of files already modified in PRs #5–#26 (`git -C .../bsd_further_1337/repo diff --name-only 7dea51c0..70a78b29`) so we strictly exclude ALL `shared-costs` files AND avoid churning files `aggie7375` just refactored!
- Run our upgraded `verge.lean_motif_scanner` (bounded `--max-rounds 2 --max-measurements 120 --timeout ...`) AND `verge.lean_axiom_pruner` (bounded read-only) on **2–3 high-density untouched `bsd-further` clusters** that have fresh `.olean`s (e.g., `OAI/NumberTheory/HeckeWeil/`, `OAI/NumberTheory/Transcendence/`, `OAI/NumberTheory/BSD/RADCOM/C10..C15/`, non-PR4 `RankCircuits/`).
- Identify the **TOP 3 CONCRETE, HIGH-IMPACT, UNTOUCHED `bsd-further` COMPRESSION / DE-DUPLICATION / AXIOM-PRUNING TARGETS** where:
  1. `verge` gives kernel-measured proof-term savings (repeated motifs across modules, or dead/redundant bespoke helper modules/proofs that can be factored or eliminated with genuine net-negative lines/modules under `scripts/check-imports.sh main`!),
  2. ZERO overlap with PR `#4` (`shared-costs`), ZERO overlap with any open issue/PR, and fresh against `70a78b29`!
  3. Exact target file paths, line counts, motif/axiom counts from `verge`, estimated net line/module savings, and a 2-sentence `apros`-ready Claim Issue title+body for Target #1 (per LPI-196 Claim-Issue-First protocol — do NOT open the GitHub issue yourself; return it in the receipt so coordinator opens it!).

## Part 3: Deliverables
1. Commit the `verge` Mathlib-env + `--exclude-paths` patch cleanly on `feat/m3-mathlib-lake-env-and-exclude` (author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, zero `Co-Authored-By`, `3x R4` verified — do NOT push yet!).
2. Save raw `verge` JSON outputs under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/bsd_verge_scan/`.
3. Write a concise `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/RECEIPT_VERGE_BSD_STRIKE_A.md` with:
   - `verge` patch commit SHA, diff summary, & `3x R4` test result
   - Exact `verge` `m3-motif-scanner` & `m9-v2` `lean_axiom_pruner` scan results on live `bsd-further` (`70a78b29`)
   - Top 3 concrete untouched `bsd-further` targets (exact paths, kernel motif/axiom metrics, estimated net savings, zero overlap verified) + suggested Target #1 Claim Issue scope!
