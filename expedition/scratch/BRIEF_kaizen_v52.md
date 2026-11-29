# Brief: `kaizen-v52` — Autonomous Kaizen Cycle `#52` (`SOP-21` / `CS-30`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/kaizen-optimizer.md` first.
Work strictly CPU-only (zero PyTorch/GPU loads, zero `BypassSandbox` needed, zero `unix_home_path` leaks, keep `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md < 23,500 B`).

## Input
- Pre-captured rolling-window dry-run scan JSON: `$HOME/Projects/expedition/scratch/kaizen_c52_input.json` (`285` new items, `11` new Wave-27 audit files `S224..S230`, `triggered_ids: ["K-02","K-03","K-04"]`).
- Do NOT read `$HOME/.gemini/antigravity-cli/brain/...` and do NOT modify `kaizen_watermark.json` (coordinator advances it after `[done]`).

## Mandatory Tasks
1. Parse `$HOME/Projects/expedition/scratch/kaizen_c52_input.json` cleanly via a scratch script or bounded `jq`.
2. Classify each triggered finding honestly into **real recurring root-cause defect** vs **scanner false positive** across `S224..S230` audits (notice recurring Wave-27 R1 items: unpreregistered KG conjuncts vs `PREREG.json`, `1e999->inf` JSON bypass, `ast.TryStar`/`importlib`/reflection/`Fraction**Fraction`, NVML token-sum/temp/power/VRAM `>0.5 GiB` floors, explicit Lean `ZSqrt2`/finite-set witness vs hardcoded brackets).
3. Take fail-closed backup via `kaizen_session_scanner.py --backup-files ... --fix-id kaizen-c52` before editing ANY file.
4. Apply minimal, verified, high-leverage root-cause fixes to `probe.md`/`verifier.md`/`kaizen_session_scanner.py` (keeping `AGENTS.md < 23,500 B`, NEVER weakening `SOP-11` gates or git history).
5. Verify:
   - `3x -I` `kaizen_session_scanner.py --self-test` bit-identical
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan --strict-ancestors` PASS on every modified plugin file
   - `agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research` PASS (auto-`--rollback` on any failure!)
   - Confirm `AGENTS.md < 23,500 B` and `0` `unix_home_path` leaks.
6. Append concise 4-part Kaizen Cycle `#52` card to `$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` and delete `$HOME/Projects/expedition/scratch/kaizen_c52_input.json`.
7. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with summary, `AGENTS.md` bytes, verification gates, and SHA-256s) + `swarm_wait` in the SAME final turn.
