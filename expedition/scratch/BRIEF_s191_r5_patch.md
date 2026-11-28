# Worker Brief: `s191-r5-patch` — Final 2-Item Surgical Patch (`R4-M1` + `R4-M2`) for `spec_proof_referee.py` (`Track S191`)

## Mission & Strict Resource Constraints
- **CPU-ONLY SURGICAL 2-ITEM PATCH (~2 min).** NEVER touch GPU, PyTorch, HF models, `epistemic_rag.sqlite`, `track-s190`, `track-s192`, or `track-s193`.
- **NO CLAUDE.** Zero `unix_home_path` leaks. Keep context `< 180K`.

## Mandatory Source
- Read `$HOME/Projects/expedition/verification/reports/AUDIT-S191-LUMINABENCH-R4.md` (`ce95ad56...`) lines for `R4-M1` and `R4-M2` (`rg -n "R4-M1|R4-M2"` + `<= 80L` slices).

## Exact 2-Item Surgical Patch (`$HOME/Projects/expedition/track-s191-luminabench-exact/`)
1. **`R4-M1` (MED — Unbracketed `∀`/`forall` & Named-Pi `(h : False) → ...` Vacuity):**
   - Extend `_extract_forall_and_arrow_premises` in `spec_proof_referee.py` so it parses:
     a. **Unbracketed `∀` / `forall` binders** before `,` (e.g., `∀ _ : False, 1 = 2`, `forall _ : False, 1 = 2`, `∀ h : False, h = h → 1 = 2`, `∀ a b : False, 1 = 2`, `∀ h : 0 = 1, 1 = 2`).
     b. **Named-Pi arrows** where the LHS of `→`/`->` is a binder group `(h : P)`, `(a b : P)`, `{h : P}`, `⦃h : P⦄`, `{{h : P}}`, `[h : P]` (e.g., `(h : False) → 1 = 2`, `(a b : False) → 1 = 2`, `⦃_ : False⦄ → 1 = 2`, `(h : 0 = 1) → 1 = 2`)!
   - Add static AND live `Lean 4.36.0` must-fail regression tests for ALL of those forms (plus non-vacuous controls like `∀ n : Nat, n = n` and `(n : Nat) → n = n` that MUST PASS!).
2. **`R4-M2` (MED — `let` / `have` / `suffices`-Prefixed Props):**
   - Peel/strip leading `let ... := ...;`, `let ... := ...\n`, `have ... := ...;`, `have ... := ...\n`, and `suffices ... from ...` local bindings (recursively!) inside `_extract_forall_and_arrow_premises` (AND flag/inspect any `let`/`have` type annotation that introduces a vacuous hypothesis!) so ALL of:
     - `let _ := 1; ∀ ⦃_ : False⦄, 1 = 2`
     - `let _ := 1; ∀ (_ : False), 1 = 2`
     - `let _ := 1; False → 1 = 2`
     - `have _ : True := trivial; ∀ ⦃_ : False⦄, 1 = 2`
     - `have _ : False := ...; 1 = 2`
     are rejected with `VACUOUS_HYPOTHESIS` both statically AND under `--live-lean`!

## Full Re-Verification & Hygiene
- Re-run `test_s191_exact.py` and `s191_verify_all.py --json` + `--json --live-lean` across all **3 `-I` modes** (`-I -B`, `-I -O -B`, `-I -B -W error`) — verify bit-identical hashes!
- Compile `LuminaBenchPureInitCompanion.lean` live under `Lean 4.36.0` (`12/12`, `0` warn).
- Regenerate `STAGE1_VERDICT.json` & `S191_REPORT.md` directly from fresh verified outputs (`audit_gate: "PENDING_R5_CLOSURE"`, include 2-row R4->R5 closure table).
- Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s191-luminabench-exact" --scripts --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors` -> **`PASS (0 leaks, 0 bare asserts, 0 AST_DUP_DEF)`**.
- Append concise receipt to `verification/AUDIT_LOG.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (confirming `R4-M1` + `R4-M2` closed, total adversarial attacks killed, `3x -I` + `Lean 4.36.0` + `audit-check` PASS, new `STAGE1_VERDICT.json` SHA-256) AND call `swarm_wait` in the **same final turn**!
