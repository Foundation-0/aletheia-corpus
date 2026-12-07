# Track S203 R1 Adversarial Audit Closure (`s203-r1-fixer-cpu`) — CPU-Only

## Mission
Close ALL `4 HIGH` + `9 MEDIUM` findings from `$HOME/Projects/expedition/verification/reports/AUDIT-S203-PETERSEN-LEAN-R1.md` (`1c6ff54a...`) inside `$HOME/Projects/expedition/track-s203-petersen-lean/`, keeping pure-`Init` Lean `4.36.0` (`0` axioms: zero `Classical.choice`/`propext`/`Quot.sound`/`sorryAx`), zero GPU/PyTorch/Claude, zero touches to `AUDIT_LOG.md` or external repos.

## Required Closures (Read `AUDIT-S203-PETERSEN-LEAN-R1.md` in Bounded `<=120L` Slices)
1. **Close ALL `4H` & `9M` faithfully:**
   - `H1`: Link `p10_chrom_poly_algebraic_match` (and chromatic coloring counts / `120 | P(P10, t)`) directly to the actual `p10Adj`/`p10Edge` graph definition (e.g., kernel-verified coloring counts on `p10Adj`/`p10Edge` for `t=0,1,2,3` or exact deletion-contraction / Whitney rank link over `p10Edge` — no disconnected polynomial!).
   - `H2`: Replace pure-arithmetic `w9_sign_mirror_p97_counts` with a real Lean computation over `Fin 97` / `(Z/97Z)^2` orbits verifying the actual `2,352` sign-mirror orbits (`2304x4 + 48x2`) from the actual action!
   - `H3`: Harden `validate_lean_axiom_lines` in `verify_s203_exact.py` so it strictly checks the exact expected set of `VerifyAxioms.lean` theorem names (zero duplicate/dummy name bypass!) AND rejects missing/extra/sorry/axiom theorems with explicit R5 must-fail test (`29x dummy` -> MUST FAIL!).
   - `H4`: Fix the `N1` 1-cochain vs blossom odd-cycle theorem/framing honestly (either genuinely formalize the odd-cycle 1-cochain coboundary obstruction over `p10Edge` / Blanuša edges without relying on a fixed-cycle comment, or state exact theorem scope rigorously per Law 4!).
   - Close ALL `M1..M9` findings documented in `AUDIT-S203-PETERSEN-LEAN-R1.md` and add explicit R5 must-fail regression tests for each.
2. **Re-verify Live Lean & Parity:**
   - Re-run `lake build` + `leanchecker --fresh RC=0` + live `#print axioms` (`VerifyAxioms.lean`, ALL theorems `'does not depend on any axioms'`) and delete `.lake/` build artifacts cleanly if needed or keep strictly clean (`0` `__pycache__`/`.pyc`/symlinks).
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` bit-identical (`--check --live-lean RC=0`) + `--test` PASS.
   - Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s203-petersen-lean" --lean-audit --scripts --safety-scan --include-host-hygiene` PASS (`0` leaks/CRLF/asserts/findings).
   - Sync `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` to exact new numbers/hashes.

## Handoff
Keep context `< 300K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`4/4 H + 9/9 M` closed, live Lean theorem count + zero-axiom `leanchecker` RC=0, `3x -I` SHA-256, `audit-check` PASS, updated SHA-256s) AND call `swarm_wait` in the same final turn!
