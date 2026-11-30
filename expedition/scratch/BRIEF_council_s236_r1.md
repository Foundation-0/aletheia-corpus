# Council Router Brief: `council-s236-r1` — Blinded Independent 2-CLI Adversarial Audit of `Track S236` (`Foundation-0` Tri-Cornerstone)

## 0. Strict Rules & Context Hygiene
- Run strictly CPU-only (ZERO GPU, ZERO PyTorch). Keep your own reads minimal (`rg -n`, `<=120L` slices, total context `<200K`); let the external CLIs inspect the full snapshot tree!
- **ZERO model/vendor/tier/CLI names inside any audit prompt sent to external CLIs.** Never mention `Claude`, `Gemini`, `Vibe`, `Qwen`, `Muse`, or any model name inside the prompt text (only record CLI/model provenance in `verification/reports/AUDIT-S236-F0-TRICORN-R1.md`).
- **NO CLAUDE CLIs** for this audit either (use strictly non-Gemini, non-Claude external CLIs: **`$HOME/.local/bin/vibe`** with `mistral-large-4-0` AND **`qwen`** with `qwen4-max`; if either hits 429, fallback to **`muse`** `muse-wonder-full-1.0` or **`opencode`** `opencode-go/deepseek-v4-pro` / `grok` `grok-4.7`).

## 1. Snapshot Preparation (Single Clean Snapshot)
1. Create ONE clean snapshot at `$HOME/.cache/aletheia-snaps/s236_audit/` copying `$HOME/Projects/expedition/track-s236-f0-tricorn/` (exclude any `__pycache__`/`.pyc`/.olean if huge, keep all `.py`, `.lean`, `lakefile.toml`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `Makefile` if any). Ensure `PYTHONDONTWRITEBYTECODE=1`.
2. Verify independently BEFORE launching external CLIs (compact commands):
   - `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s236-f0-tricorn" --safety-scan --include-host-hygiene --lean-audit --strict-ancestors`
   - Run `python3 -I -B verify_s236_f0_tricorn.py --check` inside `$HOME/Projects/expedition/track-s236-f0-tricorn` and verify exit code 0 + `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`).

## 2. Parallel Blinded 2-CLI Adversarial Audit
Write a single neutral adversarial prompt file `$HOME/.cache/aletheia-snaps/s236_audit/AUDIT_PROMPT.txt` instructing each external auditor (read-only tools ONLY: `read_file` for `vibe`, `read_file`/`grep_search`/`glob` for `qwen`, using parallel `<=500L` slices and terse `1L/finding` rows) to hunt mercilessly for **CRITICAL / HIGH / MEDIUM / LOW** defects across:
1. **Lean `4.36.0` Purity & Constructivity (`lean/*.lean`, `lakefile.toml`):** Check for any hidden `sorry`, `axiom`, `Classical.choice`, `native_decide`, `unsafe`, `set_option`, `open ... in` / `@[...]` hacks, tautological hypotheses (`T4c1` self-assumption, vacuous `False -> P`, un-witnessed hypotheses), or mismatch between prose claims in `STAGE1_REPORT.md` and actual Lean theorem statements.
2. **Aletheia Constructive Gate (`aletheia_constructive_gate.py`):** Attack all three gates (M1 constructive axiom profile & NonVacuity witness checker, M2 `T4c1` self-assumption detector, M3 `comparator.json` strict JSON / `enable_nanoda` / `unpermitted_axiom_hard_error` checker) for parser bypasses (nested Lean comments `/- ... -/`, string/char literals, unicode/aliased axioms, boolean-as-int `1`/`0`, duplicate JSON keys, NaN/Inf, unbracketed quantifiers, `let`/`have` wrappers, `protected`/`; theorem`).
3. **Exact-$\mathbb{Q}$ Core & Independent Oracle (`s236_exact_core.py`, `oracle_s236_independent.py`, `verify_s236_f0_tricorn.py`, `test_s236_f0_tricorn.py`):** Hunt for ANY float leakage, `ast.Div`/`/=`, AST self-audit bypasses (nested blocks, `AnnAssign`, `NamedExpr`, `Lambda` defaults, aliased imports, dunder escapes, `Path.read_text` escapes), shared code between primary & independent oracle, synthetic/tautological R5 controls (`require_ok(False)` or range-mask early exits), weak `--check` re-derivation (hardcoded `True`, skipped keys, non-strict JSON equality `True == 1`), or mathematical errors in `GaugeShadow`, `SchurOmitted`, `TuranTrace`, `CircCSS` (`BB144`), or `HalfTie` (`q=3329, x=832`).
4. **Prose / Receipt / Hygiene Parity:** Verify `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, zero host paths, zero `.pyc`, exact SHA-256 bindings.

Launch BOTH external CLIs in parallel:
- **Auditor A (`vibe` `mistral-large-4-0`):** `$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (forbid bash; instruct parallel `read_file` calls).
- **Auditor B (`qwen` `qwen4-max`):** `qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 42 --max-wall-time 600` (instruct `<=500L` parallel `read_file` slices).

## 3. Synthesis, Cleanup & Handoff
1. Synthesize BOTH independent findings into `$HOME/Projects/expedition/verification/reports/AUDIT-S236-F0-TRICORN-R1.md` with exact `H / M / L` severity counts, file+line citations, independent verification of every finding (reject false positives with proof; confirm true positives cleanly), and clear `PASS (0H/0M)` or `FAIL_FIX_REQUIRED` verdict.
2. Verify `aletheia audit-check "$HOME/Projects/expedition/verification/reports/AUDIT-S236-F0-TRICORN-R1.md" --safety-scan --include-host-hygiene` `PASS` (`0` host-path leaks).
3. Clean up `$HOME/.cache/aletheia-snaps/s236_audit/` (`chmod -R u+w`, remove files and `rmdir`!).
4. Close with `post_message` (`<=8L / <=1,500 B` `[done]` with `H/M/L` counts, verdict, top findings if any, report path + SHA-256) + `swarm_wait` in the same final turn.
