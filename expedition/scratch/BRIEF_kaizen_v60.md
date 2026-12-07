# Brief: `kaizen-v60` (SOP-21 Rolling-Window Kaizen Scan #60 — Board #5745..#5805)

## Mission
Run `SOP-21` / `CS-30` rolling-window Kaizen scan #60 over board messages `[watermark + 1 .. head]` (`#5745..#5805`), diagnose any `K-01..K-06` friction or `CS-05/CS-10/CS-12` relapse alerts seen in `aletheia diagnose`, apply ONLY safe verified fixes with `--backup-files` (auto-rollback on fail; zero edits to active/sealed tracks or `SOP-11`/git rules; keep `AGENTS.md < 24,000 B`!), advance `kaizen_watermark.json`, and log the 4-part Kaizen card to `cartography/KAIZEN_CHANGELOG.md`.

## Strict Rules (`SOP-21` / `SOP-20`)
1. CPU-only, low RAM, `PYTHONDONTWRITEBYTECODE=1`. Do NOT touch `$HOME/.cache/aletheia-snaps/s261_arm3e_audit/` (currently used by `@council-q129-3e-r1`!) or any active worker files.
2. Run `$HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_session_scanner.py --watermark-file "$HOME/Projects/expedition/cartography/kaizen_watermark.json" --board-log ...` (check exact CLI flags via `--help` first) and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia diagnose` (inspect boundedly!).
3. If `K-01..K-06` shows dead temp/snap files (excluding `s261_arm3e_audit`!) or a concrete safe fix: apply with `--backup-files`, verify `3x -I` + `audit-check <SINGLE_PATH> --safety-scan` + `agy plugin validate --strict` (auto-rollback on any failure!). If no code/rule edit is warranted, record a crisp diagnostic-only / hygiene-cleanup card (never invent churn!).
4. Verify `AGENTS.md < 24,000 B` untouched or strictly smaller.
5. Advance `$HOME/Projects/expedition/cartography/kaizen_watermark.json` cleanly and append 4-part card #60 to `$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md`.
6. Write detailed scan report to `$HOME/Projects/expedition/scratch/KAIZEN_SCAN_60_REPORT.md` (zero hardcoded home path leaks; run `audit-check` on it).

## Handoff (`SOP-17`)
In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + `scan_count=60` + `diagnose` health + findings/fixes + SHA-256s) and `swarm_wait` in the same turn.
