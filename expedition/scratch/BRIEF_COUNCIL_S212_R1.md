# Brief: `council-s212-r1` — Blinded 2-CLI Non-Claude R1 Audit of Track S212 (`EXP-Q108c` + `EXP-Q108b` Strongly-Poly LP & ParityGames Pure-`Init` Lean)

## Objective (Strictly CPU-Only, Zero GPU/PyTorch, Zero Claude, Zero Muse)
Run an independent blinded 2-CLI non-Claude external adversarial R1 audit of `Track S212` (`$HOME/Projects/expedition/track-s212-strongly-poly-lp-parity/` — `20/20` pure-`Init` zero-axiom Lean `4.36.0` theorems, `231/231` mutate `100.0%`, `STAGE1_VERDICT.json` `54b5693c...`).

## Strict Anti-Monoculture & Hygiene Rules (`SOP-11` / `SOP-20`)
- **ZERO Claude** (hosted or `claude -p`) and **ZERO Muse** (`429` until `2026-11-30T00:00:00Z`).
- Use **2 independent non-Gemini external CLIs**:
  1. **Mistral Vibe (`$HOME/.local/bin/vibe`)**: `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash to avoid `VIBE_RC=3`).
  2. **Qwen Code (`qwen`)**: `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 900` (instruct `<=500L` parallel `read_file` slices + terse `1L/thm` rows; fallback `opencode run -m opencode-go/deepseek-v4-pro` ONLY on `429`).
- **CLEAN PROMPT DISCIPLINE:** Put **0 model, vendor, tier, or CLI names** in external audit prompts! Record provenance ONLY in the final report and `verification/AUDIT_LOG.md`.
- **SNAPSHOT HYGIENE:** Copy the clean Track S212 tree into ONE snapshot dir `$HOME/.cache/aletheia-snaps/s212_r1_audit/`, run both CLIs in parallel, and `chmod -R u+w` + delete + `rmdir` the snapshot cleanly post-verdict!

## Verification Checklist
1. Re-verify live gates first (`CUDA_VISIBLE_DEVICES=""`):
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s212-strongly-poly-lp-parity" --safety-scan --include-host-hygiene` (NEVER `-I`!)
   - `python3 -I -B verify_s212_exact.py --check --live-lean` (verify `0 .lake` left behind & bit-identical SHA).
2. Have both external CLIs adversarially audit:
   - Are all `20/20` Lean `4.36.0` theorems genuinely non-vacuous, zero-axiom (`0 Classical.choice`, `0 propext`, `0 Quot.sound`, `0 sorryAx`), and mathematically faithful to `D_+D_-=I` reciprocal scaling, Caratheodory sparse Farkas (`|supp|<=rank+1`), `ParityGames` rational discounting `t=1/(8N)` / `bigR=4(8N)^d` (`59b` vs `73b`), and the 1-cochain round-trip bridge?
   - Does `verify_s212_exact.py` enforce stateful Lean lexing, `tomllib` manifest checks, strict JSON typing (`type(a) is type(b)`), non-vacuous R5 must-fail controls (`20/20`), and fail-closed `--check` / mode-conditional `STAGE1_REPORT.md` parity?
   - Classify findings strictly as `HIGH` / `MED` / `LOW` + overall `PASS` / `FAIL`.
3. Write full synthesized audit report to `$HOME/Projects/expedition/verification/reports/AUDIT-S212-LP-PARITY-R1.md` (`0` `unix_home_path` leaks), append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, run `audit-check --safety-scan --include-host-hygiene` on the report, and delete the snapshot dir!

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board with:
- Overall verdict (`PASS` / `FAIL`), `H/M/L` counts per CLI + adjudicated `H/M/L` list, report path + SHA-256, and whether Track S212 is cleared to ship to `Foundation-0/math0` / `quotient-lp-bounds` or needs an R1 fixer pass
- Immediately call `swarm_wait` in the same final turn.
