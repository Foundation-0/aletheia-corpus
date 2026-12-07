# Brief: `council-s209-r2` — Blinded 2-CLI Non-Claude R2 Audit of Track S209

## Objective
Run an independent 2-CLI non-Claude external adversarial R2 audit of `Track S209` (`$HOME/Projects/expedition/track-s209-formal-conjectures-ismi/`) after R1 closure (`S209-H1`, `S209-M1..M6`, `L1..L5` closed; `21/21` pure-`Init` zero-axiom Lean `4.36.0` theorems; `291/291` mutate; `STAGE1_VERDICT.json` `a8e016a2...`).

## Strict Anti-Monoculture & Hygiene Rules (SOP-11 / SOP-20)
- **STRICTLY CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`) — ZERO GPU / PyTorch.**
- **ZERO Claude** (both hosted and `claude -p`) and **ZERO Muse** (weekly quota `429` until `2026-11-30T00:00:00Z`).
- Use **2 independent non-Gemini external CLIs**:
  1. **Mistral Vibe (`$HOME/.local/bin/vibe`)**: `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash to avoid `VIBE_RC=3` timeouts).
  2. **Qwen Code (`qwen`)**: `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 900` (instruct `<=500L` parallel `read_file` slices + terse 1-line/thm rows to avoid truncation/`RC=53/55`; fallback `opencode run -m opencode-go/deepseek-v4-pro` ONLY if `qwen` hits `429`).
- **CLEAN PROMPT DISCIPLINE:** Put **0 model, vendor, tier, or CLI names** inside the prompts sent to the external CLIs! Record CLI provenance strictly in the final audit report and `verification/AUDIT_LOG.md`.
- **SNAPSHOT HYGIENE:** Copy the entire clean Track S209 tree (plus `verification/reports/AUDIT-S209-CONJECTURES-HERITAGE-R1.md` so reviewers verify all R1 closures) into ONE snapshot dir `$HOME/.cache/aletheia-snaps/s209_r2_audit/`. After collecting both verdicts, `chmod -R u+w` + delete + `rmdir` the snapshot dir cleanly!

## Verification Checklist
1. Before invoking external CLIs, independently re-verify on the live tree:
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s209-formal-conjectures-ismi" --safety-scan --include-host-hygiene` (NEVER `-I` on `audit-check`!)
   - `CUDA_VISIBLE_DEVICES="" python3 -I -B verify_s209_exact.py --check --live-lean` (verify `0 .lake` left behind & bit-identical SHA `a8e016a2...`).
2. Run both external CLIs in parallel on the snapshot. Ask each auditor to adversarially check:
   - Did R1 fixes genuinely close `H1` + `M1..M6` without introducing any regression, axiom/sorry/metaprogramming bypass, or vacuous theorem?
   - Are all `21/21` Lean theorems mathematically faithful to their stated claims (Sidon/Singer, Erdos N=11, C1a/AV2/OQP#23 4x4 Gramian, LuminaBench +4, ISMI/OpenITI Al-Karaji/Al-Samawal/Ibn al-Haytham `denom=30`)?
   - Does `verify_s209_exact.py` enforce strict JSON typing, stateful Lean lexing, `tomllib` manifest checks, R5 must-fail controls (`20/20`), and fail-closed `--check` parity?
   - Classify findings strictly as `HIGH` / `MED` / `LOW` + overall `PASS` / `FAIL`.
3. Write full synthesized audit report to `$HOME/Projects/expedition/verification/reports/AUDIT-S209-CONJECTURES-HERITAGE-R2.md` (with `0` `unix_home_path` leaks) and append a concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
4. Run `audit-check` on the new report (`--safety-scan --include-host-hygiene`) and clean up `$HOME/.cache/aletheia-snaps/s209_r2_audit/`.

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board with:
- Overall verdict (`PASS` / `FAIL`), `H/M/L` counts from each external CLI, report path + SHA-256, and whether `Track S209` is cleared to ship to `Foundation-0/math0` as PR #11 (or exact blockers if any `HIGH` remains).
- Immediately call `swarm_wait` in the same final turn.
