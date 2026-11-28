# Worker Brief: `s192-r3-fix` — Final R3 Closure Fix (`3H / 6M / 5L`) for Track S192 (`lean_public_coverage_auditor.py` + `s192_verify_all.py`)

## Mission & Strict Resource Constraints
- **CPU-ONLY FINAL CLOSURE FIX.** NEVER touch GPU, PyTorch, HF models, `epistemic_rag.sqlite`, `track-s190`, `track-s191`, or `track-s193`.
- **NO CLAUDE.** Zero `unix_home_path` leaks (`$HOME`/relative paths only). Keep context `< 300K`.

## Mandatory Source
- Read `$HOME/Projects/expedition/verification/reports/AUDIT-S192-P231-MATH-R2.md` (`sha256: 018b35ce...`) in bounded slices (`<= 120L`) and close **ALL `14/14` findings (`3H/6M/5L`)** with live must-fail regression tests!
- Note: Exact oracles, `CS-09` core, `safe_io`, and `S192ExactCompanion.lean` (`12/12`, `0 Classical.choice`) ALREADY PASSED; focus surgically on `lean_public_coverage_auditor.py` + the exact MED/LOW items below!

## Exact 14-Item Closure Checklist (`$HOME/Projects/expedition/track-s192-p231-exact-math/`)
1. **3 HIGH Blockers (+ live Lean 4.36.0 must-fail tests for ALL 3):**
   - **`R2-H1` (Whitespace Interpolation Lexer `s! "..."` & `println! "..."`):** Allow optional whitespace between any `ident!` macro token (`s!`, `m!`, `f!`, `println!`, `panic!`, etc.) and the opening `"` so `s! "{(sorry : Nat)}"` and `println! "{(sorry : Nat)}"` are lexed/scanned inside `{ ... }` blocks and rejected cleanly (`RC=0 [sorryAx]` live Lean test MUST FAIL in auditor)!
   - **`R2-H2` (Anti-Shadowing & Authentic Audit Binding):** Reject `variable`/`include` hidden premises, `def` swaps, global `instance`, and forged/unverified static `audit.txt` (require live `Lean` verification or cryptographic source-hash binding, and flag static-only comparator mode honestly as non-kernel!).
   - **`R2-H3` (Metaprogramming & Attribute Escape Hatches):** Reject `import Lean` / `Lean.*`, `run_cmd`, `#eval`, `Lean.addDecl`, and `attribute [instance | extern | implemented_by | unsafe]` cleanly (add live Lean 4.36.0 negative tests for both `run_cmd Lean.addDecl` and `attribute [extern]`)!
2. **6 MED Findings (`R2-M1..M6`):**
   - **`R2-M1`:** Reject `@[...]` / `open ... in`-prefixed `partial` / `macro` / `set_option` / `notation` / `syntax` / `elab` declarations.
   - **`R2-M2`:** Scan `VerifyAxioms.lean` (never exempt auxiliary `.lean` files in the audited directory!).
   - **`R2-M3`:** Detect and reject duplicate theorem names (never silently overwrite dictionary keys!).
   - **`R2-M4`:** Properly tokenize universe-polymorphic `poly.{u}` (don't truncate to `poly.{`) AND guillemet identifiers with spaces `«has space»`!
   - **`R2-M5`:** Clarify/anchor `S161 AG(4,2)` spread oracle provenance cleanly.
   - **`R2-M6`:** State exact mathematical scope honestly for flat `W(S)` / imported `8/3` / `K_4` / `rect-core` (zero over-claiming!).
3. **5 LOW Findings (`R2-L1..L5`):**
   - **`R2-L1`:** Reject FIFO/special files (`S_ISREG` + `O_NONBLOCK | O_NOFOLLOW`) and handle missing/stale `$PWD` cleanly.
   - **`R2-L2`:** Add explicit `isinstance(..., bool)` / int-only guards to oracle helpers (e.g., `ceil_root_4(True)` MUST raise `TypeError`!).
   - **`R2-L3`:** Do not silently skip static checks in static mode.
   - **`R2-L4`:** Fix `5/5` vs `4` live count, `"Dijkstra"` -> `"SPFA"` naming accuracy, and verdict consistency test.
   - **`R2-L5`:** Remove stale JSON key.
4. **Full Re-Verification & Hygiene:**
   - Re-run `test_s192_exact.py` and `s192_verify_all.py --json` + `--live-lean --json` across all **3 `-I` modes** (`-I -B`, `-I -O -B`, `-I -B -W error`) — verify bit-identical hashes!
   - Compile `S192ExactCompanion.lean` live under `Lean 4.36.0` (`12/12`, `0` warn, `0 Classical.choice`).
   - Regenerate `STAGE1_VERDICT.json` & `S192_REPORT.md` directly from fresh verified outputs (include 14-row R2->R3 closure table).
   - Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s192-p231-exact-math" --scripts --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors` -> **`PASS (0 leaks, 0 bare asserts, 0 AST_DUP_DEF)`**.
   - Append R3 remediation receipt to `verification/AUDIT_LOG.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (confirming `14/14` R2 findings closed, total mutants & live rejects killed, `3x -I` + `Lean 4.36.0` + `audit-check` PASS, new `STAGE1_VERDICT.json` SHA-256) AND call `swarm_wait` in the **same final turn**!
