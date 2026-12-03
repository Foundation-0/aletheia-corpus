# Brief: fix-p396-r1 (Close ALL 2/2 P1 + 8/8 P2 in `studies/p396_cispo_muon_exact/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.

## Scope & Target
Read `$HOME/Projects/expedition/verification/reports/AUDIT_P396_CISPO_MUON_R1.md` (`<=120L` slices via `rg -n`) and close **EVERY SINGLE FINDING** (**ALL `2/2` P1 and ALL `8/8` P2**) in `$HOME/Projects/expedition/studies/p396_cispo_muon_exact/` WITHOUT rewriting original `PREREGISTRATION.md` lines!

Specifically ensure:
- **P1-1 (Fail-closed `torch` check & `FP64`/`FP32 < 0.02` gate):**
  - Never fail-open (`True`) when `torch` is absent in `verify_p396.py:496,646,789`! Explicitly fail closed (`False` / explicit error) when `torch` is unavailable unless an explicit `--no-torch-scope` mode is requested (which NEVER emits `overall_pass = True` or `KG-3/KG-4/Part D = PASS` — strictly records `verification_scope = "no_torch_partial"`!), AND run full verification under `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES=""`) so real `torch` is exercised cleanly AND `bare python3 --check-results` passes cleanly without needing torch if checking saved JSON or explicitly reports scope!
  - Explicitly gate `FP64`/`FP32` spectral error `< 0.02` (`PREREGISTRATION.md:61`) in `verify_p396.py` + add R5 negative control!
- **P1-2 (`9 <= c%16` exact Walsh coherence domain):**
  - Keep original `PREREGISTRATION.md` verbatim (`0` rewrites of original lines!) and document the exact structural tightening in `REPORT.md`, `verify_p396.py`, and `results.json` (plus a dated Law-4 scope note / addendum if appropriate without breaking `--prereg-check` SHA-256 — actually do NOT modify `PREREGISTRATION.md` at all so its plan-commit SHA stays 100% immutable! Document the exact `9 <= c%16` vs `c%16 < 9` (`16`/`64` at `c=0`) scope tightening explicitly in `REPORT.md`, `results.json`, and `verify_p396.py`, and record `H-C2.4` honestly as `STRUCTURAL_TIGHTENING_9_LE_C_MOD_16`!).
- **ALL `8/8` P2s:** Close every single P2 listed in `AUDIT_P396_CISPO_MUON_R1.md` (`REPORT:36` `0.00096` barrier, `Null-2` arithmetic, `1e-999`/`-0.0` JSON parser hardening, `cmax_turn_budget_contraction` & `Delta/(1-C_max)` Lean/Python alignment, `R5_14/15` on `m64`, `overall_pass`/`R_lex` gaps, `cispo_objective.py` unit tests raising `aletheia mutate` kill rate to `100%`, exact `--prereg-check` commit pins in `REPORT.md`).

## Re-Verification Gates (All Mandatory!)
1. Live Lean 4.36.0: `lake build` (`0` warnings) + `leanchecker --fresh Spec` & `leanchecker --fresh VerifyAxioms` `RC=0` (`83+` theorems, `0` `Classical.choice`/`sorryAx`/`ofReduceBool`).
2. `3x -I -B` bit-identical under `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES=""`) AND clean fail-closed check under bare `/usr/bin/python3 -I -B` (`r4=1/1`, single-thread BLAS, RSS/wall to `stderr`, `0` bare `assert`s, strict JSON `type(x) is int`).
3. `aletheia mutate --max-mutants 0` **`100.0%` kill rate** on `verify_p396.py` AND `cispo_objective.py`!
4. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p396_cispo_muon_exact" --safety-scan --include-host-hygiene --prereg-check --plan-commit 98203aeb217d --data-commit <HEAD> --lean-audit --allow-project-import Spec --strict-ancestors` **`PASS (0 findings)`**, `ELF=0`, `PYCACHE=0`.
5. Write closure receipt `$HOME/Projects/expedition/scratch/FIX_P396_R1_RECEIPT.md` + SHA-256.

## Done Contract
Zero local GPU, bounded RAM (`nice -n 10`). Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, `2/2 P1 + 8/8 P2` closure map, Lean + `mutate --max-mutants 0` + `3x -I` + `audit-check` receipts, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
