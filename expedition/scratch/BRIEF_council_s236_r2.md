# Council Router Brief: `council-s236-r2` — Blinded Independent 2-CLI R2 Verification Audit of `Track S236` (`Foundation-0` Tri-Cornerstone)

## 0. Strict Rules & Context Hygiene
- Strictly **CPU-only** (ZERO GPU, ZERO PyTorch, ZERO Claude). Use non-Gemini, non-Claude external CLIs: **`$HOME/.local/bin/vibe`** (`mistral-large-4-0`) AND **`qwen`** (`qwen4-max`); fallback to **`muse`** (`muse-wonder-full-1.0`) or **`opencode`** (`opencode-go/deepseek-v4-pro`) / **`grok`** (`grok-4.7`) if either hits 429.
- **ZERO model/vendor/tier/CLI names inside any audit prompt sent to external CLIs.**
- Keep router reads minimal (`rg -n`, `<=120L` slices, `<200K` context).

## 1. Snapshot & Independent Pre-Checks
1. Copy `$HOME/Projects/expedition/track-s236-f0-tricorn/` (excluding any `.lake/build` / `__pycache__` / `.pyc`) into ONE clean snapshot `$HOME/.cache/aletheia-snaps/s236_r2_audit/`. Copy `verification/reports/AUDIT-S236-F0-TRICORN-R1.md` into the snapshot as `R1_FINDINGS_CHECKLIST.md` (scrub any CLI/model names if present, or summarize the `3H/6M/7L` checklist cleanly in `AUDIT_PROMPT.txt` without CLI/model names!).
2. Independently run on CPU in `$HOME/Projects/expedition/track-s236-f0-tricorn/`:
   - `cd lean && lake build` (`RC=0`, `0` warnings — check if `.lake` shouldn't remain or is clean; verify `aletheia audit-check` afterward!)
   - `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s236-f0-tricorn" --safety-scan --include-host-hygiene --lean-audit --strict-ancestors` (`PASS`)
   - `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_s236_f0_tricorn.py --check` AND `test_s236_f0_tricorn.py`.

## 2. Parallel Blinded 2-CLI Adversarial R2 Audit
Write a neutral prompt file `$HOME/.cache/aletheia-snaps/s236_r2_audit/AUDIT_PROMPT.txt` instructing each external auditor (read-only tools ONLY: `read_file` for `vibe`, `read_file`/`grep_search`/`glob` for `qwen`, parallel `<=500L` slices, terse `1L/finding` rows) to:
1. Verify closure of EVERY R1 finding (`H1..H3`, `M1..M6`, `L1..L7`) with exact file:line evidence.
2. Hunt adversarially for ANY regression or newly introduced bypass across the self-contained Lean 4 lexer (`aletheia_constructive_gate.py`), iterative M2 proposition peel (`let`/`have`/`suffices`/`show`/`open`/`∀`/`→`/conjuncts), M1 systematic Prop-binder NonVacuity, M3 `comparator.json` + `S236.Challenge` cross-validation, pure-`Init` Lean `4.36.0` proofs (`[Quot.sound, propext]`, 0 `Classical.choice`), exact-$\mathbb{Q}$ core + independent oracle + AST allowlists, `test_s236_f0_tricorn.py` R5 controls, `STAGE1_VERDICT.json`, and `STAGE1_REPORT.md`.

Run in parallel:
- **Auditor A (`vibe` `mistral-large-4-0`):** `$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`
- **Auditor B (`qwen` `qwen4-max`):** `qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 42 --max-wall-time 600`

## 3. Synthesis, Cleanup & Handoff
1. Write `$HOME/Projects/expedition/verification/reports/AUDIT-S236-F0-TRICORN-R2.md` with verified `C/H/M/L` counts, R1 closure matrix (`16/16`), false-positive rejections with proof, and clear `PASS (0H/0M)` or `FAIL_FIX_REQUIRED` verdict.
2. Verify `aletheia audit-check "$HOME/Projects/expedition/verification/reports/AUDIT-S236-F0-TRICORN-R2.md" --safety-scan --include-host-hygiene` `PASS` (`0` leaks).
3. Clean up `$HOME/.cache/aletheia-snaps/s236_r2_audit/` (`chmod -R u+w`, delete, `rmdir`).
4. Close with `post_message` (`<=8L / <=1,500 B` `[done]` with `C/H/M/L` counts, R1 closure count, verdict, report path + SHA-256) + `swarm_wait` in the same final turn.
