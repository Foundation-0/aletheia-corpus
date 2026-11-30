# Worker Brief: `fixer-s236-r1` — Close ALL `3H / 6M / 7L` R1 Audit Findings on `Track S236` (`Foundation-0` Tri-Cornerstone)

## 0. Mandatory Profile & Boundaries
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (`L1..120`).
- **STRICTLY CPU-ONLY** (ZERO GPU, ZERO ML/RL/quantization/inference, ZERO edits to shared cartography ledgers). Work strictly inside `$HOME/Projects/expedition/track-s236-f0-tricorn/`.
- Keep context lean (`<=120L` slices, `rg -n`, `PYTHONDONTWRITEBYTECODE=1`, `0` `.pyc`, `0` CRLF, `0` host-path leaks).

## 1. Read & Close EVERY Finding in R1 Audit Report
Read `$HOME/Projects/expedition/verification/reports/AUDIT-S236-F0-TRICORN-R1.md` (`<=120L` slices) and close **ALL `3H + 6M + 7L`** findings structurally (NO band-aids, NO denylist whack-a-mole!):
- **`H1` (`aletheia_constructive_gate.py` M2 `let`/`have` wrapper bypass):** Normalize proposition expressions recursively stripping `let`/`letI`/`have`/`haveI`/`suffices`, `(P : Prop)`, `(P : (Prop : Type 0))`, `_root_.`, `show Prop from`, `open ... in`, and `∀`-bound peels before comparing hypotheses against conclusions.
- **`H2` (M1 NonVacuity blind to non-marker `Prop` hypotheses):** Do NOT rely solely on ad-hoc marker names; systematically extract ALL `Prop`-valued hypothesis bundles from every theorem signature and require an explicit typechecked `NonVacuity` witness theorem instantiating every non-trivial quantified hypothesis bundle!
- **`H3` (out-of-snapshot `sys.path`-injected external lexer):** Make `aletheia_constructive_gate.py` 100% self-contained with its own nested-comment (`/- ... -/`), string/raw-string (`r"..."`/`r#"..."#`), interpolated string (`s!"{...}"`), char-literal (`'\''`), and primed-identifier (`h'`) aware Lean 4 lexer (ZERO `sys.path` injection pointing outside the track directory!).
- **`M1..M6` & `L1..L7`:** Close every single Medium and Low finding cleanly — including single-`∀` peel bypass, `(A B) -> (A B)` application normalization, `example`/`def`/`variable` + `protected`/`; theorem` handling, full `comparator.json` `theorem_names` & `S236.Challenge` validation, adding `lean/S236.lean` root so `lake build` succeeds cleanly with `0` warnings/errors, replacing single-needle `/home/` check with full host-path hygiene checks, and adding dedicated **domain-valid R5 must-fail tests** proving EVERY single `H1..H3` and `M1..M6` attack vector is now rejected by the real gate!

## 2. Full Verification Gate (Zero Shortcuts)
1. Run `lake build` inside `$HOME/Projects/expedition/track-s236-f0-tricorn/lean` (`RC=0`, `0` warnings/errors) AND live `#print axioms` via `$HOME/.elan/bin/lean` verifying ALL theorems use ONLY `⊆ {propext, Quot.sound}` (**ZERO `Classical.choice`**, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`/`Lean.trustCompiler`).
2. Regenerate `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` (with synced prose and R1-closure summary) and verify `python3 -I -B verify_s236_f0_tricorn.py --check` (`RC=0`, `_strict_json_eq(rederived, verdict)`).
3. Run `3x -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `test_s236_f0_tricorn.py` and `verify_s236_f0_tricorn.py --check`.
4. Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia mutate ... --test-cmd "python3 -I -B test_s236_f0_tricorn.py"` on both `s236_exact_core.py` and `aletheia_constructive_gate.py` (**`100.0%` kill score**!).
5. Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s236-f0-tricorn" --safety-scan --include-host-hygiene --lean-audit --strict-ancestors` (`PASS`, `0` `.pyc`, `0` CRLF, `0` leaks).

## 3. Handoff
Close with `post_message` (`<=8L / <=1,500 B` `[done]` confirming `H1..H3`, `M1..M6`, `L1..L7` closed, `lake build`, `3x -I`, mutation kill %, `audit-check PASS`, and updated SHA-256s) + `swarm_wait` in the same final turn.
