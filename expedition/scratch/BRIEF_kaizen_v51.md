# Brief: `kaizen-v51` — Autonomous Kaizen Cycle `#51` (`SOP-21` / `CS-30`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/kaizen-optimizer.md` (or `scout.md` if absent).
Work strictly CPU-only (zero PyTorch/GPU loads, zero `BypassSandbox` needed, zero `unix_home_path` leaks, keep `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md < 24,000 B`).

## Input
- Pre-captured rolling-window dry-run scan JSON: `$HOME/Projects/expedition/scratch/kaizen_c51_input.json` (`514` new items, `14` new audit files, `triggered_ids: ["K-02","K-03","K-04","K-06"]`).
- Note: Do NOT try to read `$HOME/.gemini/antigravity-cli/brain/...` (isolated to coordinator sandbox) and do NOT modify `kaizen_watermark.json` (coordinator will advance it right after you report `[done]`!).

## Mandatory Tasks
1. Parse `$HOME/Projects/expedition/scratch/kaizen_c51_input.json` cleanly via a scratch script or bounded `jq`.
2. Classify each triggered finding (`K-02`, `K-03`, `K-04`, `K-06`) honestly into **real root-cause recurring defect** vs **scanner false positive**.
3. Before editing ANY target file (profiles, `kaizen_session_scanner.py`, `AGENTS.md`, or `scripts/`), take a fail-closed backup via `kaizen_session_scanner.py --backup-files ... --fix-id kaizen-c51`.
4. Apply ONLY minimal, verified, high-leverage root-cause fixes (e.g., hardening `probe.md` against recurring R1 `bool==int`/audit patterns caught in `K-03`, tuning genuine FPs in `kaizen_session_scanner.py`, keeping `AGENTS.md < 24,000 B`; NEVER bypass `SOP-11`, never weaken gates, never rewrite git history).
5. Verify EVERY edited file:
   - `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_session_scanner.py --self-test` (`3x -I` bit-identical if scanner edited)
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan` on each modified file
   - `agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research` (if `agy` available; auto-`--rollback` on any failure!)
   - Confirm `AGENTS.md` byte size `< 24,000 B` and `0` `unix_home_path` leaks.
6. Append a concise 4-part Kaizen Cycle `#51` card to `$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` and delete `$HOME/Projects/expedition/scratch/kaizen_c51_input.json` once done.
7. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with findings, fixes, verification results, `AGENTS.md` bytes, and `KAIZEN_CHANGELOG.md` SHA-256) + `swarm_wait` in the SAME final turn.
