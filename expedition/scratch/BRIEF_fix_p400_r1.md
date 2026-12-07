# Brief: fix-p400-r1 (Close ALL 3/3 P1 + 12/12 P2 in `studies/p400_beckmann_bbp_exact/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.

## Scope & Target
Read `$HOME/Projects/expedition/verification/reports/AUDIT_P400_BECKMANN_BBP_R1.md` (`<=120L` slices via `rg -n`) and close **EVERY SINGLE FINDING** (**ALL `3/3` P1 and ALL `12/12` P2**) in `$HOME/Projects/expedition/studies/p400_beckmann_bbp_exact/` WITHOUT modifying `PREREGISTRATION.md`!

Specifically ensure:
- **P1-1:** Wire `<grad phi*, c> == 0` AND discrete Dirichlet-Pythagoras directly into `KG_A_EXACT_Q` in `verify_p400.py` matching `PREREGISTRATION.md:54` + add R5 negative controls that break them!
- **P1-2:** Strengthen `Spec.lean` `beckmann_cycle_subtraction_strict_improvement` to **genuinely derive** `|f - c| <= |f|` and strict `<` from bounded sign-aligned cycle conditions (`c_e` aligned with `f_e` and `|c_e| <= 2|f_e|` / `0 <= c_e <= f_e` etc.) — zero assumed conclusion! Keep `lake build` + `leanchecker --fresh` `RC=0` and `0` `Classical.choice`/`sorryAx`/`ofReduceBool`.
- **P1-3:** Wire `exact_q_trajectory` identity/overlap flags into `require_ok`, `KG_B_BENCHMARK`, and `overall_pass` in `verify_p400.py` matching `PREREGISTRATION.md:58` + add R5 negative controls!
- **ALL `12/12` P2s:** Close every single P2 listed in `AUDIT_P400_BECKMANN_BBP_R1.md` (including `30/22` vs `31/21` counts, `_parse_float_finite` `1e999`, `'` axiom regex/1:1 theorem mapping, Jacobi symmetry/convergence check, `optimal`/`reabsorption` scope wording, `REPORT.md` exact parity with `results.json`, Part A length/`nu>0` guards, `OverflowError` handling, `_expect_refusal`, `bbp_early_stop.py` unit test + `aletheia mutate` kill-rate improvement, and `--live-lean` `overall_pass` parity).

## Re-Verification Gates (All Mandatory!)
1. Live Lean 4.36.0: `lake build` (`0` warnings) + `leanchecker Spec` & `leanchecker --fresh VerifyAxioms` `RC=0`, `#print axioms` `0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`trustCompiler`.
2. Re-run `verify_p400.py` (`--live-lean` + default) & `test_p400.py`: **`3x -I -B` bit-identical** (`r4=1/1`), single-thread BLAS, RSS/wall to `stderr`, `0` bare `assert`s, strict JSON `type(x) is int`.
3. `aletheia mutate` **`100%` kill rate** on `verify_p400.py` AND high/clean kill rate on `bbp_early_stop.py` via `test_p400.py`!
4. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p400_beckmann_bbp_exact" --safety-scan --include-host-hygiene --prereg-check --lean-audit --allow-project-import Spec --strict-ancestors` **`PASS (0 findings)`**, `ELF=0`, `PYCACHE=0`.
5. Write concise closure receipt `$HOME/Projects/expedition/scratch/FIX_P400_R1_RECEIPT.md` + SHA-256.

## Done Contract
Zero local GPU, bounded RAM (`nice -n 10`). Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, `3/3 P1 + 12/12 P2` closure map, Lean thm count + `leanchecker`, `mutate` + `3x -I` + `audit-check` receipts, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
