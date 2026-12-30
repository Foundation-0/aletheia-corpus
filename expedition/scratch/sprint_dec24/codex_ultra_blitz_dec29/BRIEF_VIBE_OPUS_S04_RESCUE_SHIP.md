# Rescue Audit, Complete Z8xZ2 Core, Pure-Init Lean & PR Ship: Opus Strike 4 (BH(15,12) & BH(17,12))

## Working Directory & Source Artifacts
- Workdir: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike04_butson_bh15_17`
- Existing artifacts on disk inside `explore/`:
  - `core_search.cpp` (5.4 KB) & compiled `core_search` binary
  - `core_runs/`: `Z12_ctrl.log` (`n=13 solutions=0`), `Z14.log` (`n=15 solutions=0`), `Z16.log` (`n=17 solutions=0`), `Z2^4.log` (`n=17 solutions=0`), `Z4xZ2xZ2.log`, `Z4xZ4.log`, plus control logs
  - `cms_lp.py`, `colgen.py`, `colgen_17_12.log` (`FEASIBLE over all z` across `459,927` classes), `bhcheck.py`

## Mission (Complete Abelian Group Cores + Independent Exact Verifier + Pure-Init Lean + PR Ship)
1. **Audit & Complete Exhaustive Group-Core Runs:**
   - Inspect `explore/core_search.cpp`, `explore/core_runs/*.log`, `explore/bhcheck.py`, and `explore/cms_lp.py`.
   - Check ALL five abelian groups of order 16 (`Z16`, `Z8xZ2`, `Z4xZ4`, `Z4xZ2xZ2`, `Z2^4`) for bordered abelian-core `BH(17, 12)` AND `Z14` for `BH(15, 12)`. Run `Z8xZ2` (and any incomplete log, e.g., `Z4xZ2xZ2` / `Z4xZ4` / `Z6` positive control) using `core_search` cleanly with zero orphan background jobs.
   - Verify the positive control: reconstruct the explicit bordered `Z6`-core `BH(7, 12)` witness and check exact cyclotomic orthogonality in `Z[zeta_12]` (`zeta_12^4 - zeta_12^2 + 1 = 0`, 4-tuple integer basis, zero floats!) to prove the search invariants and `core_search` pruning do NOT false-exclude genuine solutions.
   - Check `explore/colgen_17_12.log` and `cms_lp.py` honestly: document the 2-row CMS LP feasibility obstruction (`459,927` classes) as an explicit negative/obstruction finding (do NOT claim general unconditional nonexistence of `BH(15,12)` or `BH(17,12)` — scope strictly to bordered abelian-group-developed cores + 2-row CMS LP barrier!).
2. **Independent Zero-Float Exact Python Verifier (3x R4) & Pure-Init Lean 4.37.1 Module (`--pool lean`):**
   - Write a clean standalone zero-float Python verifier `verify_bh12_abelian_cores.py` checking: (a) exact `Z[zeta_12]` arithmetic & bordered `Z6`-core `BH(7,12)` witness, (b) exact sum-pair / character-value obstruction certificates (especially `BH(15,12)` `Z14` `sumpairs=0`!), and (c) exact CMS feasibility witness check. Pass 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).
   - Write a pure-`Init` Lean 4.37.1 module `ButsonBH12AbelianCores.lean` (0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, imports ONLY `Init`) certifying `Z[zeta_12]` ring arithmetic, Hermitian orthogonality of the explicit bordered `Z6`-core `BH(7,12)` witness, and the character/norm reduction theorems underlying the `BH(15,12)` and `BH(17,12)` abelian-core search. Verify `leanchecker --fresh ButsonBH12AbelianCores` returns `RC=0` under `flock` on `$HOME/.cache/aletheia-pools/lean.lock`.
3. **Stage, `apros`-Gate & Open PR on `Foundation-0/math0`:**
   - Clone `Foundation-0/math0` into `$HOME/.cache/pr_stage/math0_opus_s04` (NEVER `/tmp`), create branch `feat/butson-bh12-abelian-cores`, place clean files in a tidy directory (e.g., `butson_bh12_abelian_cores/`), verify `README.md` and PR body with `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` (`0/0`), zero em dashes, zero `@`-mentions, zero internal IDs/host paths/model names, end PR body with automated-workflow note.
   - Re-verify 3x R4 + `leanchecker --fresh` in a fresh verify clone, open PR via `gh pr create`, delete `$HOME/.cache/pr_stage/math0_opus_s04` post-push, and write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike04_butson_bh15_17/MATH0_OPUS_S04_PR_RECEIPT.md`.
