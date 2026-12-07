# Worker Brief: `s192-r4-patch` — Surgical Final R4 Closure Patch (`1H / 4M / 3L`) for Track S192 (`lean_public_coverage_auditor.py`)

## Mission & Strict Resource Constraints
- **CPU-ONLY SURGICAL FINAL PATCH (~4 min).** NEVER touch GPU, PyTorch, HF models, `epistemic_rag.sqlite`, `track-s190`, `track-s191`, `track-s193`, or `track-s194`.
- **NO CLAUDE.** Zero `unix_home_path` leaks (`$HOME`/relative paths only). Keep context `< 220K`.

## Mandatory Source
- Read `$HOME/Projects/expedition/verification/reports/AUDIT-S192-P231-MATH-R3.md` (`sha256: 9fd02ebd...`) lines covering `R3-H1`, `R3-M1..M4`, and `R3-L1..L3` (`rg -n "R3-H1|R3-M1|R3-M2|R3-M3|R3-M4|R3-L1|R3-L2|R3-L3"` + `<= 80L` slices).

## Exact 8-Item Closure Checklist (`$HOME/Projects/expedition/track-s192-p231-exact-math/`)
1. **`R3-H1` (HIGH — Zero-Hash Raw String `r"\"` Lexer Bug):**
   - Fix `lean_public_coverage_auditor.py:391,497`: in Lean 4 zero-hash raw string `r"..."`, `\` is NOT an escape character! So `r"\"` closes immediately at the second `"` (do NOT check `j > i + 1` or treat `\"` as escaped inside raw strings!). Add live `Lean 4.36.0` must-fail regression test proving `def x := r"\" ; theorem evil : False := sorry` FAILS both `scan_lean4_text` and static/live audit!
2. **`R3-M1` (MED — Same-Line `instance`/`variable`/`include`/`export` Declarations):**
   - Fix command scanning at `:660,809,816` so declarations appearing after a prior declaration on the SAME line (not only start-of-line) are caught and rejected (`RC=0` live Lean negative test MUST FAIL!).
3. **`R3-M2` (MED — Term `open ... in` & Signature `match ... |` Truncation in Static Comparator):**
   - Fix `:990,1030` so term-level `open ... in` inside theorem bodies/signatures and `match ... |` branches never prematurely truncate theorem signature extraction!
4. **`R3-M3` (MED — `verify_live_lean=True` with `comparator_json_path=None`):**
   - Fix `:1500,1514` so when `verify_live_lean=True` and `comparator_json_path is None`, it does NOT return `LIVE_LEAN_VERIFIED` while skipping Lean/binding — fail closed or honestly return `STATIC_ONLY_NO_COMPARATOR` / actually run live Lean check!
5. **`R3-M4` (MED — `import Init.*` & Pre-Import `/- ... -/` in `_run_live_lean_comparator_kernel_check`):**
   - Fix `:1267,1298` so valid `import Init.*` and pre-import block comments `/- ... -/` (not `/-!`) are parsed cleanly by the live Lean comparator kernel harness!
6. **`R3-L1..L3` (LOW):**
   - `R3-L1`: Reject negative supplies and ragged matrices cleanly (`ValueError`) in `spfa_min_cost_flow_exact` & `exact_boosting_game_value`.
   - `R3-L2`: Derive comparator booleans dynamically in `audit_portal_checkouts` (zero hardcoded booleans).
   - `R3-L3`: Clean redundant check at `:809`, clarify report notes, and optimize `test_s192_exact.py` so it clears cleanly under default timeout without contention bloat.
7. **Full Re-Verification & Hygiene:**
   - Re-run `test_s192_exact.py` and `s192_verify_all.py --json` + `--live-lean --json` across all **3 `-I` modes** (`-I -B`, `-I -O -B`, `-I -B -W error`) — verify bit-identical hashes!
   - Compile `S192ExactCompanion.lean` live under `Lean 4.36.0` (`12/12`, `0` warn, `0 Classical.choice`).
   - Regenerate `STAGE1_VERDICT.json` & `S192_REPORT.md` directly from fresh verified outputs (include 8-row R3->R4 closure table).
   - Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s192-p231-exact-math" --scripts --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors --timeout 300` -> **`PASS (0 leaks, 0 bare asserts, 0 AST_DUP_DEF)`**.
   - Append concise receipt to `verification/AUDIT_LOG.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (confirming `8/8` R3 findings closed, total mutants & live rejects killed, `3x -I` + `Lean 4.36.0` + `audit-check` PASS, new `STAGE1_VERDICT.json` SHA-256) AND call `swarm_wait` in the **same final turn**!
