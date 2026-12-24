# Wave 3 Leaf-Helper & Open-Issues Sniper Strike on `1337isnot1337/bsd-further`

In PR #24 (`refactor/principal-minor-binet`), we deleted an entire 303-line **LEAF** helper module (`Shared/Compound.lean`, `0` OAI imports, `fanout == 1`) by proving its sole consumer's needed theorem via Sylvester's identity $\det(I + XAB) = \det(I + XBA)$ (net `-1` module, `-285` lines!).

Wave 2b missed leaf modules because it sorted by `exclusive_lines` (which surfaced huge chapter-driver hubs). This strike specifically targets **pure-Mathlib / leaf helper modules (`oai_imports <= 1`, `fanout == 1`, `lines >= 180`)** AND checks open issues on `1337isnot1337/bsd-further`!

## Hard Constraints
1. **NEVER delete or wipe `.lake/`** (9,608 `.olean`s warmed!).
2. Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo`, starting cleanly from `main` (`7dea51c01b28a559f8e1422641a67d92a4abd5ec`) on a NEW branch `refactor/leaf-shortcut-wave3` (clean up empty `refactor/weak-bsd-sniper-wave2b` if unused).
3. **Strict Zero-Overlap Exclusion:** Do NOT touch ANY file in:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/shared_costs_files.txt`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/excluded_files.txt`
   - `OAI/NumberTheory/BSD/RADCOM/C15/SmallPolynomial.lean`
   - `OAI/NumberTheory/Transcendence/TensorRate/Triangle.lean`
   - `OAI/NumberTheory/Transcendence/Shared/Compound.lean`
   - `OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean`

## Step 1: Check Open Issues + Scan Leaf Helper Modules (15 seconds!)
1. Run `gh issue list --repo 1337isnot1337/bsd-further --state open --limit 30` and note any unaddressed high-signal refactoring issues (skip `#1`, `#2`, and anything already claimed by open PRs — check `gh pr list --repo 1337isnot1337/bsd-further --state open --limit 30`).
2. Run a short Python script in `/tmp/leaf_sniper.py` (NEVER inside `repo/`) over `OAI/`:
   - Find all non-excluded `.lean` files `M` with **`oai_imports(M) <= 1`** (imports ONLY Mathlib/Std/Init + at most 1 OAI module), **`fanout(M) == 1`** (imported by ONLY ONE file `C` in `OAI/`!), and **`lines(M) >= 180`**.
   - Also check `oai_imports(M) == 0` with `fanout(M) <= 2` and `lines(M) >= 200`!
   - Rank by `lines(M)` descending and print the Top 30 `(M, C, lines(M), oai_imports(M), public_decl_count(M))`.

## Step 2: Inspect Top Hits & Ship ONE Verified High-Value Compression (`>= 1` Deleted Module OR `>= 150` Net Lines Cut!)
Inspect the top hits (prefer `oai_imports == 0`, `fanout == 1` leaf modules in `Shared/`, `Transcendence/`, `HeckeWeil/`, `RankCircuits/`, `BSD/RADCOM/` — especially linear algebra, determinants/Schur/Sylvester/Gram/Vandermonde/Hankel, polynomials, elementary number theory, finite sums, convexity/analysis, combinatorics — OR an unclaimed open issue on `bsd-further` with clear net reduction!).
Pick the **#1 cleanest target** where a sharper exact-operator proof or existing Mathlib lemma eliminates the leaf module (or collapses `>= 150` net lines cleanly without weakening any public signature in `C`)!

## Step 3: Mandatory Verification Gates
1. Preserve upstream headers and add the exact `CONTRIBUTING.md` notice (`/- Modified by the bsd-further project from OpenAI Math, result 386. -/`) to every modified upstream file.
2. If deleting a leaf module, `git rm` it and confirm `git grep '<DeletedModule>'` returns `RC=1` repo-wide.
3. Run `PATH="$HOME/.elan/bin:$PATH" scripts/check-imports.sh main`: MUST return `RC=0`, `"All tracked project modules are reachable."`, AND strictly negative line/byte (and ideally module!) delta!
4. Run `PATH="$HOME/.elan/bin:$PATH" lake build` on every modified module AND every direct importer of the modified module (`git grep`), ZERO errors, ZERO warnings!
5. Run `#print axioms` (via `lake env lean` on a temp file in `/tmp/`) on all modified/preserved public theorems in `C`: ONLY `[propext, Classical.choice, Quot.sound]`.
6. Check `rg -n 'TODO|FIXME|sorry|admit|axiom |native_decide|set_option|/home/'` on added lines (`RG_EXIT=1`).
7. Commit with `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (ZERO `Co-Authored-By`), export patch to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/ready_prs/06_leaf_shortcut_wave3.patch`, leave working tree clean!

## Step 4: Receipt (`<=30L`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/RECEIPT_LEAF_SHORTCUT_WAVE3.md` with:
- Open issues summary (any unclaimed targets left) + Top 8 leaf-helper sniper hits
- Branch, commit SHA, patch path, exact mathematical mechanism
- Exact `scripts/check-imports.sh main` delta (modules, lines, bytes)
- Targeted + direct-caller `lake build` timings/warnings + `#print axioms`
- Exclusion overlap = `0`, leak scan `RG_EXIT=1`.
