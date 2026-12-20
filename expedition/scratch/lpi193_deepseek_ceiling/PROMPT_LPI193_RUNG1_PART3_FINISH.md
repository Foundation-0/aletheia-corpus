# Task: DeepSeek Rung 1 Part 3 (Final Finish) — Verify, Exact-ℚ Script, and Stage `VPVNP` + `BSS` Lean 4.36.0 Package

All 5 Pure-`Init` Lean 4.36.0 modules in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/pkg/` are already written:
- `VPVNP/Bounded3CNF.lean`
- `VPVNP/HamiltonianProjection.lean`
- `VPVNP/Char2Preservation.lean`
- `VPVNP/BSSTransferWall.lean`
- `VPVNP/BSSExponentWall.lean`
- `VPVNP.lean`

## Steps to Finish Cleanly (`<= 480s`!)
1. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/pkg/`:
   - Confirm `lake build --wfail` exits 0 with 0 warnings, 0 `sorry`, 0 `axiom`, 0 `native_decide`, 0 `set_option` relaxations. Fix any compile issue cleanly if one remains.
   - Run `lake env $HOME/.local/bin/leanchecker --fresh` on all 6 modules (`VPVNP`, `VPVNP.Bounded3CNF`, `VPVNP.HamiltonianProjection`, `VPVNP.Char2Preservation`, `VPVNP.BSSTransferWall`, `VPVNP.BSSExponentWall`) — must exit 0!
   - Run `#print axioms` on EVERY main theorem across all 5 submodules (confirm ONLY subsets of `{propext, Classical.choice, Quot.sound}` — ideally `[]` or `[propext, Quot.sound]`!).
2. Write an independent zero-shared-code exact-`int`/`Fraction` verifier `scripts/verify_vpvnp_bss.py` (0 `float(` anywhere, 0 bare `assert`s) testing small concrete 3-CNF → HC projection instances (including non-complete edge-restricted graphs), characteristic-2 permanent/Hamiltonian-cycle preservation, and exact BSS `4/3` exponent wall inequalities. Run `3× R4` (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`) confirming all 3 exit 0 with identical stdout SHA-256!
3. Stage cleanly into a fresh `Foundation-0/math0` clone at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo` (based on latest `origin/main` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0`), branch `feat/vpvnp-3cnf-hc-p-projection-and-bss-wall`, directory `results/vpvnp-3cnf-hc-projection-bss-wall/` (including clean `README.md` with Law-4 scope table, `.gitignore` excluding `.lake/`, all Lean files, `lakefile.toml`, `lean-toolchain`, `scripts/verify_vpvnp_bss.py`).
   - Run `lake build --wfail` + `leanchecker --fresh` + `3× R4` inside the staged `repo/results/vpvnp-3cnf-hc-projection-bss-wall/` directory too!
   - Run hygiene grep (`rg -n "SOP-|LPI-|EXP-Q|KG-|CS-|AUDIT-|/home/" results/vpvnp-3cnf-hc-projection-bss-wall` → must exit 1!).
   - Commit cleanly with author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (ZERO `Co-Authored-By`, `.lake/` NOT committed!). **Do NOT push or open a PR yet** — coordinator will run blinded cross-family verification first!
4. Write a concise `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_VPVNP.md` with branch, commit SHA, module/theorem counts, exact `#print axioms`, `leanchecker --fresh` RC, `3× R4` SHA-256, and `RG_EXIT=1`.
