# Wave 2b Sniper Strike on `bsd-further`: Single-Consumer (`fanout == 1`) High-Line / Low-Interface Module Elimination

Wave 1 (`refactor/principal-minor-binet`) succeeded (`-1` module, `-285` lines, now live upstream PR #24!) because `Shared/Compound.lean` (303 lines) had `fanout == 1` and its sole consumer (`Fermion.lean`) only needed ONE result from it!

Your task: run an exact **interface-sniper scan** over `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo`, pick the single cleanest eliminable `fanout == 1` module (or dead/oversized helper cluster), replace its sole consumer's dependency directly using Mathlib or a compact exact-operator proof (e.g., Schur complement, Sylvester/determinant, Gram/Cauchy–Binet, Vandermonde/polynomial root bound, Chebyshev/Finset sum, convexity/Jensen/Hölder, or Mathlib lemma), delete the redundant module(s), and **ship a verified net-negative commit (`>= 1` deleted module or `>= 150` net lines cut)** on branch `refactor/weak-bsd-sniper-wave2b`!

## Hard Constraints
1. **NEVER delete or wipe `.lake/`** (9,608 `.olean`s warmed!).
2. Start cleanly from `main` (`7dea51c01b28a559f8e1422641a67d92a4abd5ec`) on a NEW branch `refactor/weak-bsd-sniper-wave2b` (you may delete the empty `refactor/weak-bsd-closure-shortcut-2` branch if it has no commits).
3. **Strict Zero-Overlap Exclusion:** Do NOT touch ANY file in:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/shared_costs_files.txt`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/excluded_files.txt`
   - `OAI/NumberTheory/BSD/RADCOM/C15/SmallPolynomial.lean`
   - `OAI/NumberTheory/Transcendence/TensorRate/Triangle.lean`
   - `OAI/NumberTheory/Transcendence/Shared/Compound.lean`
   - `OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean`

## Step 1: Automated Interface-Sniper Script (Run in `/tmp/`, 5 seconds!)
Write a small Python script in `/tmp/sniper_scan.py` (NEVER inside `repo/`) that:
1. Parses `import OAI...` edges across all `.lean` files under `OAI/`.
2. Finds all non-excluded modules `M` with **`fanout(M) == 1`** (imported by ONLY ONE file `C` in the entire repo!) and `lines(M) >= 180`.
3. For each `(M, C)` pair, extracts all `theorem`/`lemma`/`def`/`abbrev`/`structure` names declared in `M` and counts how many of those names actually appear in `C` (`used_decls`).
4. Also computes **exclusive transitive closure** (`exclusive_mods`, `exclusive_lines`) — modules reachable ONLY via `M` (so deleting `M` could cascade-delete `2+` modules at once!).
5. Prints the TOP 30 ranked by `(exclusive_lines / max(1, used_decls))` with `used_decls <= 3` (especially `used_decls == 1` or `2`!).

## Step 2: Execute & Fully Verify ONE Clean Elimination!
Inspect the top ranked hits from Step 1 — look specifically for a hit where:
- `C` only calls 1–2 lemmas from `M`, AND
- those 1–2 lemmas have a clean, short (10–80 line) direct proof in `C` using Mathlib or a sharper algebraic/analytic identity (or where `M` contains mostly unused auxiliary lemmas / dead code alongside 1–2 short actually-used lemmas that can be inlined cleanly into `C` while deleting `M` — note: deleting unused proofs inside a single-consumer module + inlining the 1 short needed lemma is also a HUGE valid net-negative win if `scripts/check-imports.sh main` confirms all tracked modules reachable and all public downstream signatures in `C` unchanged!).
- Wait: **prefer genuine mathematical simplification or elimination of redundant re-proved scaffolding** over merely moving code! Never break `C`'s public theorem signatures.

## Step 3: Mandatory Verification Gates
1. Add exact `CONTRIBUTING.md` upstream notice (`/- Modified by the bsd-further project from OpenAI Math, result 386. -/`) to every modified upstream file without stripping existing headers.
2. Delete the bypassed module(s) with `git rm` (and verify `git grep '<DeletedModule>'` returns `RC=1` repo-wide!).
3. Run `PATH="$HOME/.elan/bin:$PATH" scripts/check-imports.sh main`: MUST return `RC=0`, `"All tracked project modules are reachable."`, AND strictly negative module/line/byte delta (`>= 1` deleted module or `>= 150` lines cut!).
4. Run `PATH="$HOME/.elan/bin:$PATH" lake build` on every modified module AND every direct importer of the modified module (`git grep`), ZERO errors, ZERO warnings!
5. Run `#print axioms` (via `lake env lean` on a temp file in `/tmp/`) on all modified/preserved public theorems in `C`: MUST be ONLY `[propext, Classical.choice, Quot.sound]`.
6. Check `rg -n 'TODO|FIXME|sorry|admit|axiom |native_decide|/home/'` on `git diff main..HEAD` (`RG_EXIT=1`).
7. Commit with `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (ZERO `Co-Authored-By`), export patch to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/ready_prs/05_deep_closure_shortcut_wave2b.patch`, leave working tree clean!

## Step 4: Receipt (`<=30L`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/RECEIPT_DEEP_SHORTCUTS_WAVE2B.md` with:
- Top 5 sniper-scan hits (so we have a queue for Wave 3 too!)
- Branch, commit SHA, patch path, exact mathematical mechanism
- Exact `scripts/check-imports.sh main` output & delta (modules, lines, bytes)
- All `lake build` targets + timings + `0` warnings + `#print axioms`
- Exclusion overlap = `0`, leak scan `RG_EXIT=1`.
