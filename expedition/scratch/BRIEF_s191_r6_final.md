# Worker Brief: `s191-r6-final` — Permanently Close `R5-M1` + `R5-M2` (Unified Recursive Prop Normalizer + Fail-Closed Signature Wrapper Guard)

## Mission & Strict Resource Constraints
- **CPU-ONLY SURGICAL FINAL FIX (~3 min).** NEVER touch GPU, PyTorch, HF models, `epistemic_rag.sqlite`, `track-s190`, `track-s192`, `track-s193`, or `track-s194`.
- **NO CLAUDE.** Zero `unix_home_path` leaks (`$HOME`/relative paths only). Keep context `< 180K`.

## Mandatory Source
- Read `$HOME/Projects/expedition/verification/reports/AUDIT-S191-LUMINABENCH-R5.md` (`001f085e...`) lines covering `R5-M1` and `R5-M2` (`rg -n "R5-M1|R5-M2"` + `<= 80L` slices).

## Architectural Fix (End the Expression-Wrapper Whack-a-Mole Permanently!)
In `$HOME/Projects/expedition/track-s191-luminabench-exact/spec_proof_referee.py`:
1. **Close `R5-M1` (Type Ascriptions `(... : Prop)` & `show ... from ...`):**
   - Implement a single recursive normalizer `_normalize_prop_expr(expr)` called uniformly on BOTH the outer theorem body AND EVERY extracted premise (including pre-colon binders, `∀`/`forall` binders, named-Pi LHS, and arrow LHS!):
     - Iteratively peels outer balanced `(...)`, type ascriptions `(E : Prop)` / `(E : Sort 0)` (NEVER collapsing `((False : Prop))` to `"Prop"` — fix `_unwrap_named_pi_or_ascription()` so `False` is recognized as an expression, not a variable name, whenever RHS is `Prop` / `Sort 0` / `Type*`!), `(show T from E)`, AND leading `let`/`have`/`suffices` bindings!
     - **AND** fail-closed reject `show ... from` / `let` / `have` / `suffices` / `by` appearing inside theorem *type signatures* (outside the proof body after `:=`) with a clear diagnostic code (e.g. `SIGNATURE_LOCAL_WRAPPER_FORBIDDEN` or `VACUOUS_HYPOTHESIS`) while STILL checking vacuity after peeling! Verify zero false positives on legitimate mathematical theorems (including all non-vacuous controls and `LuminaBench` `Spec.lean` theorems!).
2. **Close `R5-M2` (Local Bindings Inside Binders & Before `True` Check):**
   - Call `_normalize_prop_expr()` BEFORE BOTH the `norm == "True"` trivial-conclusion check (`:1950`) AND every `_check_single_premise_vacuous()` call (`:1603`, including `∀ (_ : (let _ := 1; False))`, `∀ _ : let _ := 1; False`, `have _ : True := trivial; ...`, `suffices _ : True from ...`, legacy `(h : (let _ := 1; False))`, composed `∀ _ : (let _ := 1; (False : Prop))`, and `let _ := 1; True`)!
3. **Honest Static vs Kernel Scope Note:**
   - Add one crisp sentence in `spec_proof_referee.py` docstring & `S191_REPORT.md` honestly documenting that static vacuity detection is a syntactic guard (covering `False`, contradictory equalities, `let`/`have`/`suffices`/`show` wrappers, and type ascriptions) whereas semantic undecidability of arbitrary dependent types requires human/domain `Spec.lean` review.
4. **Regression Tests + Full Verification:**
   - Add ALL `R5-M1` and `R5-M2` PoCs (both static AND live `Lean 4.36.0`) plus non-vacuous controls to `test_s191_exact.py` and `s191_verify_all.py`.
   - Re-run `test_s191_exact.py` and `s191_verify_all.py --json` + `--json --live-lean` across **all 3 `-I` modes** (`-I -B`, `-I -O -B`, `-I -B -W error`) — verify bit-identical hashes!
   - Compile `LuminaBenchPureInitCompanion.lean` live under `Lean 4.36.0` (`12/12`, `0` warn).
   - Regenerate `STAGE1_VERDICT.json` & `S191_REPORT.md` directly from fresh verified outputs (`audit_gate: "PENDING_R6_CLOSURE"`, include R5->R6 table).
   - Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s191-luminabench-exact" --scripts --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors` -> **`PASS (0 leaks, 0 bare asserts, 0 AST_DUP_DEF)`**.
   - Append concise receipt to `verification/AUDIT_LOG.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (confirming `R5-M1` + `R5-M2` closed, total adversarial attacks killed, `3x -I` + `Lean 4.36.0` + `audit-check` PASS, new `STAGE1_VERDICT.json` SHA-256) AND call `swarm_wait` in the **same final turn**!
