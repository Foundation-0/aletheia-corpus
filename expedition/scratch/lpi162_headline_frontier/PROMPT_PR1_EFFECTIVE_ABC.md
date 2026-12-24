# Package & Open PR on `Foundation-0/math0`: Effective Quantitative `abc` Consequences (Silverman, Hall, Pillai, Brocard)

## Mandatory First Step (SOP-24 `apros`)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and check `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` if present) BEFORE writing `README.md` or the PR body. All public prose must follow `apros`: Raz's concise, grounded research voice, British spelling where natural, zero hype or stock AI intros, honest scope accounting.

## Strict Scope & Zero-Duplication Rules
- **SHIP ONLY these three Lean 4.36.0 modules** (DO NOT include `FermatCatalanBeal.lean` — PR #190 already ships `abc`-conditional Fermat–Catalan/Beal finiteness, and `openai/math` already claims unconditional Beal):
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/wieferich/WieferichCount.lean`
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/hall_pillai/HallPillai.lean`
  3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/brocard_beal/BrocardBound.lean`
- **Also ship standalone exact Python verification scripts (zero bare `assert`s, 3× R4 PASS):**
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/wieferich/verify_wieferich_threshold.py`
  2. A clean `verify_brocard_bound.py` extracted cleanly from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/brocard_beal/verify_brocard_beal_bounds.py` (checking Brocard solutions through `n = 200`, `4!+1=5^2`, `5!+1=11^2`, `7!+1=71^2`, exact factorial lower bound checks, zero Fermat–Catalan/Beal claims, zero bare asserts) — run 3× R4 (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH scripts in the worktree!
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/wieferich/SUMMARY_WIEFERICH.md`, `.../hall_pillai/SUMMARY_HALL_PILLAI.md`, and `.../brocard_beal/SUMMARY_BROCARD_BEAL.md` for exact theorem signatures, constants, `#print axioms`, and verification receipts.

## Execution Steps
1. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0`, run `git fetch origin main` and create a clean temporary worktree:
   `git worktree add -B feat/effective-abc-silverman-hall-pillai-brocard /tmp/wt_math0_effective_abc origin/main`
2. Inside `/tmp/wt_math0_effective_abc/studies/effective-abc-bounds/`:
   - Place the three `.lean` files under `lean/`: `WieferichCount.lean`, `HallPillai.lean`, `BrocardBound.lean`. (Verify none of the `.lean` files contain `[REDACTED_SECRET:unix_home_path]` paths, internal tracking codes, or `sorry`/`admit`/`axiom`/`native_decide`.)
   - Place `verify_wieferich_threshold.py` and `verify_brocard_bound.py` under `scripts/`. Run `3× R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on both scripts and confirm exit `0`.
   - Write a crisp `README.md` following `apros`:
     - Explicitly attribute the upstream dependency: `Theorems.Abc` / `Theorems.abc_explicit` from `lsernau/abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (Lean `4.36.0`). State clearly that all three modules inherit the validity of that upstream `abc` theorem and do not provide an independent proof of `abc`.
     - State clearly what is genuinely upgraded relative to `lsernau/abc-lean` (which already contains qualitative `infinite_non_wieferich`, `hall`, `pillai`, `brocard_finite`):
       1. `WieferichCount.lean`: Silverman's quantitative counting lower bound `log X / (12 * log a) ≤ ((primes a X).card : ℝ)` for explicit `X ≥ X₀(a) = exp(12 * (2 * log a + 4 * D / 3))` (`D = 2^(2^101)`).
       2. `HallPillai.lean`: Explicit closed-form Hall (`exp(-D_n / r_n)`) and Pillai / weighted Pillai (`exp(36 D_5) |c|^42`) bounds with full gcd normalisation across 9 exported theorems.
       3. `BrocardBound.lean`: Explicit upper bound `n ≤ 2^(2^101)` for all solutions of `n! + 1 = m^2` and finiteness of solution pairs `(n, m)`.
     - State verification scope honestly: each module compiled with Lean `4.36.0` (`lean -o`, exit `0`), passed module-level `leanchecker -v` replay (exit `0`; full transitive `--fresh` replay of Mathlib + `abc-lean` closure not rerun here), `#print axioms` confined to `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/custom `axiom`/`native_decide`, plus exact Python `3× R4` verification.
3. **Mandatory Leak Scan (Zero Tolerance):**
   Run `rg -n -i '(/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-Q|KG-|AUDIT-|codex|astra|vibe|mistral|gemini|claude|openai/math|aletheia-research)' /tmp/wt_math0_effective_abc/studies/effective-abc-bounds/` (note: do NOT mention internal IDs or model names; if `openai/math` isn't needed in `README.md`, omit it too). Ensure `0` matches! Ensure NO `.olean`, `.lake/`, or `__pycache__` files are staged (`git status`).
4. Commit cleanly (do NOT use `&&` with `git push` or `gh` if unnecessary; keep commands clean), push `feat/effective-abc-silverman-hall-pillai-brocard` to `origin`, and open a PR on `Foundation-0/math0` (`gh pr create -R Foundation-0/math0 ...`) with an `apros`-compliant body (zero internal IDs, zero model names, honest dependency & replay scope).
5. Remove the worktree (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0 worktree remove --force /tmp/wt_math0_effective_abc`).
6. Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/PR_RECEIPT_EFFECTIVE_ABC.md` with PR URL, branch, commit SHA, staged files + SHA-256s, 3× R4 result, and leak-scan `0` hits.
