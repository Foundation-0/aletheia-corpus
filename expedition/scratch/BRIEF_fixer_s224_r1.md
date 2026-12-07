# Brief: `fixer-s224-r1` — CPU-Only R1 Hardening Fix for `Track S224` (`S224-H1`, `S224-M1..M5`, `S224-L1..L8`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly CPU-only (zero GPU, zero external CLIs, zero `unix_home_path` leaks).

## Inputs
- Audit report: `$HOME/Projects/expedition/verification/reports/AUDIT-S224-600CELL-ANNA-R1.md` (`1H / 5M / 8L`)
- Track dir: `$HOME/Projects/expedition/track-s224-silistack-600cell-lean/`

## Mandatory Fixes (Close ALL 1H + 5M + 8L Cleanly!)
Read `AUDIT-S224-600CELL-ANNA-R1.md` completely in bounded slices and resolve EVERY defect:
- **`S224-H1` (CRITICAL):** Explicitly construct `V600` (all 600 dual 120-cell / tetrahedral cell circumcenter unit vectors in exact $\mathbb{Z}[\phi]$ scaled coordinates!) and `V720 = V120 ∪ V600` in BOTH Lean `4.36.0` (`S224.lean`) AND the zero-shared-code exact Python oracle! Prove constructively (zero hardcoded bracket!) that the explicit Voronoi corner witness `q*` has maximum squared cosine against ALL `720` vertices of `V720` strictly bounded by `(9423/10000)^2 < cos^2(theta_cov(q*)) < (9424/10000)^2` (`13.8923°`)!
- **`S224-M1`:** Upgrade `V120` Thm 5 from lower bound to exact equality across all `120` vertices / `600` cells in Lean (not Python-only!).
- **`S224-M2`:** Replace Thm 19 `X-X=0` tautology with a non-trivial quantization-residual independence theorem (`quant_err(RoPE(x+b) - RoPE(b)) = quant_err(RoPE(x))` with explicit non-zero `b` witness!) and define `offset_share` explicitly.
- **`S224-M3`:** Enforce strict PREREG exact-field & SHA verification (no substring shortcuts).
- **`S224-M4`:** Harden full `ast.walk` against all audit-noted AST bypasses (per SOP-11 checklist).
- **`S224-M5`:** Harden Lean lexer (`'\"'` char literal, `interp_stack`, banned tokens/dup defs, `moreLeanArgs`).
- **`S224-L1..L8`:** Resolve every LOW polish finding cleanly (`--scripts`, `r5_09` mask, `(rad<<10)|idx` & `hrad2`, `1/625` in Python, Thm 13/15 scale, `isdigit`/flags, Thm 3/4/22/24 scope honesty).

## Mandatory Verification Gates
1. `lake build` == 0, `leanchecker --fresh` == 0, live `VerifyAxioms.lean` == 0 axioms (`packages=[]`, 0 Mathlib/Std, exact live axiom match!), then clean `.lake` matching track clean-disk hygiene!
2. `python3 -I -B test_s224.py` (`>= 24` R5 must-fail killed, ZERO self-throws/early range masks!) + R4 parity (`-I -O -B`, `-I -B -W error`).
3. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate ...` -> `100.0%` kill rate (`0` survived, `0` skipped)!
4. `3x -I --check` bit-identical PASS!
5. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s224-silistack-600cell-lean --lean-audit --allow-project-import S224 --safety-scan` PASS (`0` leaks/CRLF/`__pycache__`/`.lake`).
6. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with closure of H1/M1..5/L1..8, theorem/axiom/R5/mutate counts, SHA-256s) + `swarm_wait` in the SAME final turn.
