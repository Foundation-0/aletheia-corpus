# Brief: fix-p393-p395-r1 (Close ALL 3/3 P1 + 6/6 P2 in `studies/p393_p395_cgls_grind/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.

## Scope & Target
Read `$HOME/Projects/expedition/verification/reports/AUDIT_P393_P395_CGLS_GRIND_R1.md` (`<=120L` slices via `rg -n`) and close **EVERY SINGLE FINDING** (**ALL `3/3` P1 and ALL `6/6` P2**) in `$HOME/Projects/expedition/studies/p393_p395_cgls_grind/` WITHOUT modifying `PREREGISTRATION.md`!

Specifically ensure:
- **P1-1:** Add explicit `KG-4` and `KG-5` entries into `results.json` (and re-verify in `verify_p393_p395.py`!), update `REPORT.md` commands to explicitly include `--plan-commit`/`--data-commit` on `audit-check --prereg-check` and `--max-mutants 0` on `aletheia mutate`.
- **P1-2:** Directly run & record in `verify_p393_p395.py` and `results.json` the live Lean 4.36.0 `True` / `1+1=2` / `CommRing.Stepwise.imp_1eq` / `pp.explicit` (`or_not_not_of_not_and` + `Classical.propDecidable`) witness evidence so every claim in `REPORT.md:20,24-25` is 100% machine-captured!
- **P1-3:** Add `--fresh` to `leanchecker --fresh Spec` in `verify_p393_p395.py` matching `PREREGISTRATION.md:82`!
- **ALL `6/6` P2s:** Close every single P2 listed in `AUDIT_P393_P395_CGLS_GRIND_R1.md` (`check_self_check_ratio(1)` guard, stale `5`/`18`/`Riccati`/`nice` labels, non-empty `leanchecker` check, stmt-parity/strict-argv mock, write/version/timeout edges, CLI/FIFO/`abab_lin_bias` tests).

## Re-Verification Gates (All Mandatory!)
1. Live Lean 4.36.0: `lake build` (`-DwarningAsError`) + `leanchecker --fresh Spec` & `leanchecker --fresh VerifyAxioms` `RC=0` (`84/84`, `0` `Classical.choice`/`Quot.sound`/`sorryAx`/`ofReduceBool`).
2. `3x -I -B` bit-identical check on `verify_p393_p395.py` (`--live-lean` + default) & `test_p393_p395.py` (`r4=1/1`, single-thread BLAS, RSS/wall to `stderr`, `0` bare `assert`s, strict JSON `type(x) is int`).
3. `aletheia mutate --max-mutants 0` **`100.0%` kill rate** on `verify_p393_p395.py`.
4. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p393_p395_cgls_grind" --safety-scan --include-host-hygiene --prereg-check --plan-commit a6210e238cca --data-commit <HEAD> --lean-audit --allow-project-import Spec --strict-ancestors` **`PASS (0 findings)`**, `ELF=0`, `PYCACHE=0`.
5. Write closure receipt `$HOME/Projects/expedition/scratch/FIX_P393_P395_R1_RECEIPT.md` + SHA-256.

## Done Contract
Zero local GPU, bounded RAM (`nice -n 10`). Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, `3/3 P1 + 6/6 P2` closure map, Lean + `mutate --max-mutants 0` + `3x -I` + `audit-check` receipts, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
