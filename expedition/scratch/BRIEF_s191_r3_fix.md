# Worker Brief: `s191-r3-fix` — Final R3 Closure Fix (`3H / 5M / 5L`) for Track S191 (`spec_proof_referee.py` + `s191_verify_all.py`)

## Mission & Strict Resource Constraints
- **CPU-ONLY FINAL CLOSURE FIX.** NEVER touch GPU, PyTorch, HF models, `epistemic_rag.sqlite`, `track-s190`, `track-s192`, or `track-s193`.
- **NO CLAUDE.** Zero `unix_home_path` leaks (`$HOME`/relative paths only). Keep context `< 300K`.

## Mandatory Source to Read First
- Read `$HOME/Projects/expedition/verification/reports/AUDIT-S191-LUMINABENCH-R2.md` (`sha256: 5d9cc431faf702464f94de5705ffeee8ad29257dc24230c9e780170d9fe6c261`) in bounded slices (`<= 120L`) and close **ALL `13/13` findings (`3H/5M/5L`)** with live must-fail regression tests!
- Note: Pure-$\mathbb{Q}$ oracles & `LuminaBenchPureInitCompanion.lean` (`12/12`) are already clean (only minor internal guards `R2-L3`). Focus sharply on `spec_proof_referee.py`, `s191_verify_all.py`, `test_s191_exact.py`, and report/verdict parity!

## Exact 13-Item Closure Checklist (`$HOME/Projects/expedition/track-s191-luminabench-exact/`)
1. **3 HIGH Blockers (+ live Lean 4.36.0 must-fail regression tests for ALL 3):**
   - **`R2-H1` (Preserve String/Char/Raw Literals in Parity & Kernel Harness):** Do NOT erase string literal contents before comparing `Spec.lean` vs `Proof.lean`! Keep canonical literal tokens (distinguishing `"hard_target"` vs `"easy"`) while still scanning inside `s!/f!/m!` `{...}` interpolations! Verify `decode "hard_target"` vs `decode "easy"` FAILS both statically AND in the live Lean kernel harness.
   - **`R2-H2` (Reject `open ... in` / `private` / Modifier Bypasses on Theorem Declarations):** Parse and reject `open ... in`, `scoped`, `local`, `private`, `protected`, `noncomputable` smuggling or visibility downgrade on target theorem declarations (`open ... in private theorem result` MUST FAIL both static and `--live-lean`!).
   - **`R2-H3` (Audit `Spec.lean` Side Equally for Forbidden Metaprogramming/Shadowing):** Apply the EXACT SAME anti-shadowing / metaprogramming rules to `Spec.lean` (`notation`, `infix`, `infixl`, `infixr`, `prefix`, `postfix`, `syntax`, `macro`, `elab`, `local instance`, `set_option`, unscoped `open`) so `notation "hard_claim" => True` on the `Spec` side is killed cleanly both statically AND under `--live-lean`!
2. **5 MED Findings (`R2-M1..M5`):**
   - **`R2-M1`:** Properly push/pop dotted `namespace A.B` segments (`["A", "B"]`, popping `B` then `A` or matching `end A.B`) and track `mutual ... end` blocks so `end` inside `mutual` never corrupts the namespace stack!
   - **`R2-M2`:** Reject `import Lean` (and `Lean.*` compiler/elaborator imports) plus metaprogramming escape hatches (`throwErrorAt`, `logInfoAt`, `Elab`, `MetaM`, `CommandElabM`) in proof/spec files.
   - **`R2-M3`:** Ensure legacy-mode `@[simp] theorem result (h : False) : True` (attributed theorems) STILL runs the vacuity/binder check (never skip attributed theorems!).
   - **`R2-M4`:** Properly handle Markdown table separator rows (`|---|---|`) and reject multi-verdict / mismatched-model lines (`PASS · wrong-model · REJECT`) in upstream table parser!
   - **`R2-M5`:** In `verify_with_lean4_kernel`, strictly enforce `meta.json["axioms"]` allowlist (e.g., if `meta.json["axioms"] == []`, reject any theorem depending on `Classical.choice` / `Classical.em` / `propext` / `Quot.sound`!).
3. **5 LOW Findings (`R2-L1..L5`):**
   - **`R2-L1`:** Check relative CWD symlink ancestry cleanly via `os.path.realpath` / dirfd-walk from root `/` without TOCTOU.
   - **`R2-L2`:** Remove dead duplicate `lean` call at `s191_verify_all.py:445`.
   - **`R2-L3`:** Add internal input guards in `ryser_permanent_mod` / `pisano` helpers.
   - **`R2-L4`:** Clean up hash field naming and remove Lean-gated skip ambiguity in tests.
   - **`R2-L5`:** Add Greek uppercase confusables (`Α/Β/Ε/Ζ/Η/Ι/Κ/Μ/Ν/Ο/Ρ/Τ/Υ/Χ`) to confusable scanner AND rename per-file `_main` functions to unique module names (zero cross-file `AST_DUP_DEF`!).
4. **Full Re-Verification & Hygiene:**
   - Re-run `test_s191_exact.py` and `s191_verify_all.py --json` + `--json --live-lean` across all **3 `-I` modes** (`-I -B`, `-I -O -B`, `-I -B -W error`) — verify bit-identical hashes!
   - Compile `LuminaBenchPureInitCompanion.lean` live under `Lean 4.36.0` (`12/12`, `0` warn).
   - Regenerate `STAGE1_VERDICT.json` & `S191_REPORT.md` directly from fresh outputs (`audit_gate: "PENDING_R3_CLOSURE"`, include 13-row R2->R3 closure table).
   - Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s191-luminabench-exact" --scripts --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors` -> **`PASS (0 leaks, 0 bare asserts, 0 AST_DUP_DEF)`**.
   - Append R3 remediation receipt to `verification/AUDIT_LOG.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (confirming `13/13` R2 findings closed, total adversarial attacks killed, `3x -I` + `Lean 4.36.0` + `audit-check` PASS, new `STAGE1_VERDICT.json` SHA-256) AND call `swarm_wait` in the **same final turn**!
