# LPI-190 Independent Verification, Final Commit Staging & Atlas Update: `Sym2CubicHankel` Frontier Trial

You are independently verifying and finishing the clean PR staging of the completed Pure-`Init` Lean `4.36.0` package at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_sym2_cubic_hankel_key/`.

## 1. Independent Verification of the Staged Study (`studies/sym2-cubic-hankel-higher-sym-powers/`)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_sym2_cubic_hankel_key/repo` (branch `feat/sym2-cubic-hankel-key-and-higher-sym-powers`) and `pkg/` to confirm all 4 Lean files (`Sym2CubicHankel.lean`, `Sym2CubicHankel/{HankelMomentCone,CubicSkewSeparator,HigherSymPowers}.lean`), `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.gitignore`, and `scripts/verify_sym_cubic_hankel.py` are synced cleanly inside `repo/studies/sym2-cubic-hankel-higher-sym-powers/` (NO scratch probe files, NO `.lake/`, NO `.olean`, NO `__pycache__`).
2. Write a clean, accurate, strictly pure-math `README.md` inside `repo/studies/sym2-cubic-hankel-higher-sym-powers/` documenting the actual proved theorems (read exact theorem names & docstrings from the 4 `.lean` files — NO internal IDs, NO model/CLI/vendor names, NO host paths!).
3. Inside `repo/studies/sym2-cubic-hankel-higher-sym-powers/`:
   - Run `lake clean && lake build --wfail` (must exit `0`, 0 warnings),
   - Run `#print axioms` on ALL declared theorems (confirm `0` `sorry`, `0` custom axioms, `0` `native_decide`, standard Lean axioms only),
   - Run `$HOME/.local/bin/leanchecker -v Sym2CubicHankel` and `$HOME/.local/bin/leanchecker --fresh` on all 4 modules (confirm `RC=0`),
   - Remove `.lake/` immediately after verification!
   - Run `scripts/verify_sym_cubic_hankel.py` under all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, with `PYTHONDONTWRITEBYTECODE=1`), confirming `RC=0`, 0 stderr, byte-identical stdout SHA-256.
4. Run strict leak scan (`rg`) over `repo/studies/sym2-cubic-hankel-higher-sym-powers/` confirming `RG_EXIT=1` (ZERO `/home/`, `/Users/`, `LPI-`, `SOP-`, `EXP-`, `AUDIT-`, `PREREG-`, model/CLI/vendor names, `Co-Authored-By`, `sorry`).
5. Commit cleanly on branch `feat/sym2-cubic-hankel-key-and-higher-sym-powers` with author & committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (DO NOT push or open PR!).

## 2. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/MODEL_CAPABILITY_ATLAS.md`
Append a concise `<= 25`-line subsection recording:
- `LPI-190` DeepSeek v4.1 Flash 3-CLI wall-time shootout (`hermes` `198.1s` vs `opencode-go` `351s` vs `commandcode` `361s`, all `138/138` `5/5 PASS`),
- Live Frontier Trial verdict for `hermes/deepseek/deepseek-v4.1-flash-1214`: **PASS — PROMOTED TO FRONTIER TIER** (solo-proved 4 Pure-`Init` Lean `4.36.0` modules + `leanchecker --fresh` RC=0 + `2,270` exact `3× R4` checks on $\mathrm{Sym}^2/\mathrm{Sym}^3/\mathrm{Sym}^4 E$ Hankel/Stieltjes moment cones; note per-run Hermes turn budget ~11 min requires chunking multi-module + staging tasks into 2 steps).

## 3. Write `<= 30`-line Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi190_deepseek_frontier_trial/RECEIPT_FRONTIER_TRIAL.md` with:
- Commit SHA, branch, staged path, file/module/theorem counts,
- `lake clean && lake build --wfail` + `leanchecker -v/--fresh` + `#print axioms` results,
- `3× R4` check count & stdout SHA-256, `RG_EXIT=1`,
- Crisp summary of the proved theorems across `HankelMomentCone`, `CubicSkewSeparator`, and `HigherSymPowers`,
- Confirmation of `MODEL_CAPABILITY_ATLAS.md` update.
