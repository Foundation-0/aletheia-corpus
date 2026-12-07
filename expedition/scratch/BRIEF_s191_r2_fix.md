# Worker Brief: `s191-r2-fix` — Close ALL R1 Audit Findings (`3H / 8M / 5L`) in Track S191 (`EXP-Q85e` + `EXP-Q85c`)

## Mission & Strict Resource Constraints
- **CPU-ONLY PURE EXACT MATH & LEAN 4 REFEREE HARDENING.**
- **NEVER touch GPU, CUDA, PyTorch, HF models, `epistemic_rag.sqlite`, `track-s190-cellular-es-actquant/`, or `track-s192-p231-exact-math/`.** Keep RAM `< 512 MiB`.
- **ZERO CLAUDE RULE:** Do NOT invoke `claude` anywhere.
- **Zero `unix_home_path` leaks:** Use `$HOME` or relative paths everywhere.

## Mandatory Source to Read First
- Read `$HOME/Projects/expedition/verification/reports/AUDIT-S191-LUMINABENCH-R1.md` (`sha256: 1f515d0fb26fbd50a956faff239fc82b86fc814d89e0d08fb806fa7994b0b694`) in full (via bounded slices) and build an explicit 16-item checklist covering **ALL `3` HIGH (`R1-H1..H3`), ALL `8` MED (`R1-M1..M8`), and ALL `5` LOW (`R1-L1..L5`)**!

## Required Fixes in `$HOME/Projects/expedition/track-s191-luminabench-exact/`
1. **Close ALL 3 HIGH blockers in `spec_proof_referee.py` (+ live must-fail regression tests for EVERY ONE):**
   - **`R1-H1`:** Detect & reject vacuous hypothesis / absurd binder smuggling (e.g., `(h : 0 = 1)`, `(h : False)`, `(h : p ∧ ¬p)`, contradictory numeric equality/inequality binders, unused/extra premises added to `Proof.lean` vs `Spec.lean`).
   - **`R1-H2`:** Eliminate `_strip_leading_headers` blind spot and fail-closed on header/scope shadowing (`namespace`, `open`, `private def`, `local instance`, `local notation`, `set_option`, `scoped`, `macro`, `elab`, `syntax`, `attribute`, redefining `Spec` symbols before theorem statement). Enforce strict canonical AST/token equivalence of `Spec` vs `Proof` environment + theorem signature!
   - **`R1-H3`:** Fix Lean 4 string-interpolation lexer hole (`s!"..."`, `m!"..."`, `f!"..."` nested `{ ... }` expressions — e.g., `s!"{(sorry : Nat)}"` MUST be lexed/scanned inside `{ ... }` interpolation blocks, NEVER skipped as plain string literal!). Verify with a live `Lean 4.36.0` negative test confirming `s!"{(sorry : Nat)}"` is caught by `spec_proof_referee.py`!
2. **Close ALL 8 MED findings (`R1-M1..M8`):**
   - **`R1-M1`:** Ancestor-symlink / TOCTOU defense (`os.open(..., O_RDONLY | O_NOFOLLOW)` walking path components or `O_DIRECTORY | O_NOFOLLOW` + `fstat` regular-file check, zero `open(path)` after `stat`).
   - **`R1-M2`:** Replace brittle `"PASS" in v_upper` (which matches `"BYPASS"`!) with exact enum/token comparison and enforce non-null / non-empty schema models.
   - **`R1-M3`:** Close `range(1,55)` / `97..101` search gap in `s191_pure_q_oracles.py` with an unrestricted exact proof/search over all $N \le 102$ confirming `0` blowups $\le 96$, minimal $97$-v `(27,19,15,36)` & $98$-v `(33,16,16,33)`, and `(34,17,17,34)` unique integer-$\ge 17$ partition.
   - **`R1-M4`:** Align `LuminaBenchPureInitCompanion.lean` theorem inventory (`9/9` vs `11`), remove any tautologies, ensure every theorem is genuinely non-trivial and compiles cleanly with `Lean 4.36.0` (`0` warnings) + explicit `#print axioms` verification.
   - **`R1-M5`:** Replace `KG-3` string tautology with real machine-checkable structural assertions and keep `PR-READY` status honest (set `audit_gate: "PENDING_R2_CLOSURE"` until R2 external audit passes!).
   - **`R1-M6..M8`:** Fix trailing `Spec`/legacy/leaf `#print axioms`/Unicode homoglyph normalization/rejection, rename `kernel_decide_count` accurately, fix `noncomputable` count (`7/10` vs `2/10`), and state exact finite-sample scope honestly.
3. **Close ALL 5 LOW findings (`R1-L1..L5`):**
   - **`R1-L1`:** Fix `58` vs `60` even-cycle count discrepancy.
   - **`R1-L2..L5`:** Eliminate hard-coded summary counts & stale docstrings (derive all report/verdict counts directly from live oracle/referee outputs!), harden exact-LA API edge guards (empty/non-square/zero-pivot), polish test fixtures, fix `$HOME`/manifest/`_ATTR_ESCAPE_RE` hygiene.
4. **Full Re-Verification & Artifact Resync:**
   - Re-run `s191_verify_all.py --json --live-lean` (and `test_s191_exact.py`) across **all 3 `-I` modes** (`-I -B`, `-I -O -B`, `-I -B -W error`) — verify bit-identical deterministic payload!
   - Compile `LuminaBenchPureInitCompanion.lean` live with `Lean 4.36.0` (`0` warnings, verified `#print axioms`).
   - Regenerate `STAGE1_VERDICT.json` and `S191_REPORT.md` directly from fresh verified outputs (include explicit R1->R2 closure table mapping all 16 findings `R1-H1..H3`, `R1-M1..M8`, `R1-L1..L5`).
   - Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s191-luminabench-exact" --scripts --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors` -> **`PASS (0 leaks, 0 bare asserts, 0 AST_DUP_DEF)`**.
   - Update `verification/AUDIT_LOG.md` with R2 remediation receipt.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 350K` tokens.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (confirming `16/16` R1 findings closed, `3x -I` + `Lean 4.36.0` + `audit-check` PASS, new `STAGE1_VERDICT.json` SHA-256) AND call `swarm_wait` in the **same final turn**!
