You are staging and independently build-verifying a clean, zero-breakage Pull Request to `lsernau/abc-lean` that sharpens the explicit rational ABC constant from `exp(2^(2^(12*n + 89)))` down to `exp(2^(2^(23*n/2 + 84)))` and (where clean and non-breaking) propagates the tightening to `Theorems.Abc`, `Theorems.Fermat` (`n > 2^(2^89) + 6` → `n > 2^(2^84) + 6`), and `Theorems.AbcNumberField`!

MANDATORY: Before writing `PR_BODY_LSERNAU_ABC_LEAN.md`, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` and write the PR body strictly in Raz's voice (`apros` — zero stock intros, zero internal IDs like `LPI-*`/`SOP-*`/`Wave*`/`Track*`/`Astra`, zero `[REDACTED_SECRET:unix_home_path]` host paths!).

Step-by-step execution (DO NOT touch `../repo/` — work ONLY inside the fresh btrfs reflink clone `abc_lean_pr_stage/`!):
1. Create instant CoW clone (preserves all 2,515 prebuilt `.olean` files!):
   ```bash
   rm -rf [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/abc_lean_pr_stage
   cp -a --reflink=auto [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/abc_lean_pr_stage
   cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/abc_lean_pr_stage
   git checkout -b feat/sharpen-explicit-abc-constant
   ```
2. Inspect the exact diffs between `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/Astra/*.lean` and the corresponding 9 upstream files:
   - `src/New/WittVanishing/Range.lean`
   - `src/New/WittVanishing/Gluing/{Defs,GluedSystem,Pullback}.lean`
   - `src/New/WittVanishing/Main.lean`
   - `src/New/Vojta/Abc/{WittVanishingOnLine,AuxiliaryPolynomial,SlopeOne,Rational}.lean`
   CRITICAL CHECK BEFORE EDITING: Use `rg` across `src/` to check what OTHER modules import `WittVanishing.Range`, `WittVanishing.Main`, `Vojta.Abc.SlopeOne`, `Vojta.Abc.Rational`, `Theorems.Abc`, `Theorems.Fermat`, `Theorems.AbcNumberField`.
   - If modifying `WittVanishing/Range.lean` or `WittVanishing/Main.lean` in-place would break unrelated modules like `Mordell` or `Serre`, keep backward-compatible definitions or cleanly update every caller!
   - Update `src/Theorems/Abc.lean` (`abc_explicit`, `abc`), `src/Theorems/Fermat.lean` (`2^(2^84) + 6`), `src/Theorems/Bridge/FermatEquation.lean` (IMPORTANT: do NOT evaluate `2^(2^84)` with `norm_num` — it causes `INTERNAL PANIC: Nat.pow exponent is too big`! Use `rw [show 23 * 0 / 2 + 84 = 84 by norm_num]` or `simp` cleanly!), and `src/Theorems/AbcNumberField.lean` (if it references `12*n+89` — check exact line first!).
   - Keep diff minimal, clean, idiomatic Lean 4 matching `lsernau/abc-lean`'s exact style. Zero `sorry`/`admit`/`axiom`/`native_decide`.
3. Build-verify EVERY affected theorem target cleanly with `lake build` (limit parallelism with `-j2` via `LEAN_NUM_THREADS` / `lake build`):
   ```bash
   lake build Theorems.Abc Theorems.Fermat Theorems.AbcNumberField Statements
   ```
   Also run `lake build` on ANY other module in `src/Theorems/` that imports any file you modified (e.g. `Theorems.Szpiro`, `Theorems.Mordell`, `Theorems.Serre`, `Theorems.Vojta`, `Theorems.Pillai`, `Theorems.FermatCatalan` — check via `rg` and build every single one so ZERO breakage exists in the repo!).
4. Run `#print axioms` on `Theorems.abc`, `Theorems.abc_explicit`, `Theorems.abc_finite`, `Theorems.fermat_last_theorem` (or exact theorem name in `Theorems/Fermat.lean`), and `Theorems.abc_numberField` (if edited) — must be subset of `[propext, Classical.choice, Quot.sound]`.
5. Run `leanchecker` (`$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker` with exact `LEAN_SYSROOT` and `LEAN_PATH` including `.lake/build/lib/lean`, packages, and `$LEAN_SYSROOT/lib/lean`) on `Theorems.Abc`, `Theorems.Fermat`, and `Theorems.AbcNumberField` (must exit `RC=0`!).
6. Stage & commit your clean changes locally on branch `feat/sharpen-explicit-abc-constant` inside `abc_lean_pr_stage/` (DO NOT push or run `gh pr create` — coordinator handles network push!).
7. Write TWO files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/`:
   - `PR_BODY_LSERNAU_ABC_LEAN.md` (`apros` voice, clean title on line 1 as `# Title`, concise technical summary of exact parameter improvements `2^12→3232`, `2^35→211815584`, `j=2900→2868`, `r=8192(l+3)`, `Q=z^(32n)`, exact constant tightening `exp(2^(2^(12n+89))) → exp(2^(2^(⌊23n/2⌋+84)))` and FLT threshold `2^(2^89)+6 → 2^(2^84)+6`, `lake build` + `#print axioms` + `leanchecker` receipts, AI assistance credit, zero internal IDs/host paths).
   - `LSERNAU_PR_STAGE_SUMMARY.md` (STRICTLY `<=28` lines: branch name, commit SHA, `git diff --stat`, exact targets built `RC=0`, `#print axioms`, `leanchecker` RC=0, ready-to-push verdict).
