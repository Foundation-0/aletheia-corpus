# Brief: `fixer-s226-r1` — CPU-Only R1 Fix for `Track S226` (`S226-M1` + `L1..L9`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly CPU-only (zero GPU, zero external CLIs, zero `unix_home_path` leaks).

## Inputs
- Audit report: `$HOME/Projects/expedition/verification/reports/AUDIT-S226-DDLOG-MEAN-R1.md` (`0H / 1M / 9L`)
- Track dir: `$HOME/Projects/expedition/track-s226-ddlog-zset-mean-lean/`

## Mandatory Fixes
Read `AUDIT-S226-DDLOG-MEAN-R1.md` cleanly and resolve **`S226-M1`** (`verify_s226_exact.py:1601-1630` dead `claim_s`/`c_src` & ensure genuinely diverse unique CoC ASTs beyond `upstream_examples`, including genuine new `proved` ASTs!) AND clean **`L1..L9`** (unused consts, `CoCHasSort`, `w=0` distinct, T23 `allShortValues`, `f64` partial doc/exactness, PR725 diamond, T11/T15, `.compile`, `_c15/_c20/_c21`).
- Keep ALL `24/24` (or more) pure-`Init` Lean `4.36.0` theorems at **0 imports, `packages=[]`, 0 axioms** (`lake build=0`, `leanchecker --fresh=0`, `VerifyAxioms=0`!).
- Re-run & verify:
  1. `lake build`, `leanchecker --fresh`, live `VerifyAxioms.lean` (`0` axioms), then clean `.lake` if track keeps clean disk tree (check `PREREG`/verifier convention!).
  2. `python3 -I -B verify_s226_exact.py --test` (`>= 24` R5 must-fail killed) + R4 parity (`-I -O -B`, `-I -B -W error`).
  3. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate ...` -> `100.0%` kill rate (`0` survived, `0` skipped)!
  4. `3x -I --check` bit-identical PASS!
  5. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s226-ddlog-zset-mean-lean --lean-audit --safety-scan` PASS (`0` leaks, `0` `__pycache__`).
- Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with fixed IDs, theorem/axiom/R5/mutate counts, `3x -I` SHA, `audit-check PASS`) + `swarm_wait` in the SAME final turn.
