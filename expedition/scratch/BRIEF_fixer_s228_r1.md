# Brief: `fixer-s228-r1` — CPU-Only R1 Hardening Fix for `Track S228` (`S228-M1`, `S228-M2`, `S228-L1..L6`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly CPU-only (zero GPU, zero external CLIs, zero `unix_home_path` leaks).

## Inputs
- Audit report: `$HOME/Projects/expedition/verification/reports/AUDIT-S228-HEXAGON-ECHELON-R1.md` (`0H / 2M / 6L`)
- Track dir: `$HOME/Projects/expedition/track-s228-hexagon-echelon-lean/`

## Mandatory Fixes
Read `AUDIT-S228-HEXAGON-ECHELON-R1.md` cleanly and resolve BOTH `MED` findings AND ALL `6 LOW` findings:
- **`S228-M1`:** Compute `rank_witness` dynamically from the actual pivot/minor witness in `verify_s228_exact.py` (never hardcoded `2`!) AND prove the explicit `2x2` nonzero minor witness (`minor != 0`) inside Lean `T21` (`HexagonEchelonPureInit.lean`) plus add an R5 rank-1 matrix test proving `rank_witness` catches rank-1 (`!= 2`)!
- **`S228-M2`:** Replace the vacuous `Int` premise `u^2 = 2 * d^2` in Lean `T23` with an explicit non-vacuous `ZSqrt2` ring (`a + b*sqrt(2)` over `Int`, e.g., `⟨0, 1⟩^2 = ⟨2, 0⟩`!) AND explicit nonzero witness proof so `T23` is genuinely non-vacuous over `Z[sqrt(2)]`!
- **`S228-L1..L6`:** Resolve all `6` LOW polish findings (`T06` shell counts, `T10` `weights > 0`/LP sum, `kron192` stride-17 & `H16`, Lean `protected`/`meta`/`@[attr]`/`ident!"..."`, AST `Match`/`TryStar`/rel `ImportFrom`, full `PREREG` wiring).
- Keep ALL `24/24` pure-`Init` Lean `4.36.0` theorems at **0 imports, `packages=[]`, 0 axioms** (`lake build=0`, `leanchecker --fresh=0`, `VerifyAxioms=0`, clean `.lake` afterwards!).
- Verify:
  1. `lake build`, `leanchecker --fresh`, live `VerifyAxioms` (`0` axioms), clean `.lake`.
  2. `--test` (`>= 25` R5 killed including new rank-1 test) + R4 parity (`-I -O -B`, `-I -B -W error`).
  3. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate ...` -> `100.0%` kill rate (`0` survived, `0` skipped)!
  4. `3x -I --check` bit-identical PASS!
  5. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s228-hexagon-echelon-lean --lean-audit --safety-scan --include-host-hygiene --strict-ancestors` PASS (`0` leaks/CRLF/`.lake`/`__pycache__`).
- Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with closure of M1/M2/L1..6, theorem/axiom/R5/mutate counts, SHA-256s) + `swarm_wait` in the SAME final turn.
