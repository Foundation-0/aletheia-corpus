# Worker Brief: `s191-r4-patch` — Surgical 1-MED + 3-LOW Final Closure Patch for Track S191 (`R3-M1` + `R3-L1..L3`)

## Mission & Strict Resource Constraints
- **CPU-ONLY SURGICAL FINAL PATCH (~3 min).** NEVER touch GPU, PyTorch, HF models, `epistemic_rag.sqlite`, `track-s190`, `track-s192`, or `track-s193`.
- **NO CLAUDE.** Zero `unix_home_path` leaks. Keep context `< 200K`.

## Mandatory Source
- Read `$HOME/Projects/expedition/verification/reports/AUDIT-S191-LUMINABENCH-R3.md` (`de57c58e...`) lines covering `R3-M1` and `R3-L1..L3` (`rg -n "R3-M1|R3-L1|R3-L2|R3-L3"` + `<= 80L` slices).

## Exact 4-Item Surgical Patch (`$HOME/Projects/expedition/track-s191-luminabench-exact/`)
1. **`R3-M1` (MED — Strict-Implicit Binders `⦃...⦄` and `{{...}}`):**
   - Update `spec_proof_referee.py` to recognize and reject/inspect Lean 4 strict-implicit binder brackets `⦃ ... ⦄` (`\u2983...\u2984`) AND `{{ ... }}` identically to `(...)` / `{...}` / `[...]` in BOTH legacy theorem headers (`theorem result ⦃_ : False⦄ : 1 = 2` and `theorem result {{_ : False}} : 1 = 2`) AND strict `∀`/`forall` quantifiers (`∀ ⦃_ : False⦄, 1 = 2` and `∀ {{_ : False}}, 1 = 2`)!
   - Add live must-fail regression tests (both static AND live `Lean 4.36.0`) verifying all 4 strict-implicit binder vacuity forms FAIL!
2. **`R3-L1` (LOW):** Cleanly handle absent/stale `$PWD` fallback in symlink-ancestry check (`os.getcwd()` fallback when `$PWD` is missing/mismatched).
3. **`R3-L2` (LOW):** Prevent mid-file `import` hoisting in `_split_top_level_imports_for_kernel` (reject any `import` appearing after non-import declarations/tokens!). Add a negative test verifying mid-file `import` is rejected!
4. **`R3-L3` (LOW):** Fix the unrecorded `S191_REPORT.md:72` counterfactual statement and the stale R2 label at `s191_pure_q_oracles.py:1450`.

## Full Re-Verification & Hygiene
- Re-run `test_s191_exact.py` and `s191_verify_all.py --json` + `--json --live-lean` across all **3 `-I` modes** (`-I -B`, `-I -O -B`, `-I -B -W error`) — verify bit-identical hashes!
- Compile `LuminaBenchPureInitCompanion.lean` live under `Lean 4.36.0` (`12/12`, `0` warn).
- Regenerate `STAGE1_VERDICT.json` & `S191_REPORT.md` directly from fresh outputs (`audit_gate: "PENDING_R4_CLOSURE"`, include 4-row R3->R4 closure table).
- Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s191-luminabench-exact" --scripts --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors` -> **`PASS (0 leaks, 0 bare asserts, 0 AST_DUP_DEF)`**.
- Append concise receipt to `verification/AUDIT_LOG.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (confirming `R3-M1` + `R3-L1..L3` closed, total adversarial attacks killed, `3x -I` + `Lean 4.36.0` + `audit-check` PASS, new `STAGE1_VERDICT.json` SHA-256) AND call `swarm_wait` in the **same final turn**!
