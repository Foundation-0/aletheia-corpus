# Brief: `corpus-sync-118` — Merge Wave-4 Cards (`87->89`), Check `CS-10`, Run `SOP-8` `aletheia-corpus` Sync

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO heavy PyTorch/GPU loads).

## Objectives
1. **Merge Wave-4 Portal Cards (`87 -> 89`, `P472..P473`):**
   - Read `$HOME/Projects/expedition/scratch/CARDS_PORTAL_DEC05_W4.json` (`cbcee8bf`, `2` cards: `2612.05253v1` TRIP & `2409.10967v3` TopoRobRel) and `$HOME/Projects/expedition/scratch/PORTAL_DEC05_W4_REPORT.md` (`653d704b`).
   - Merge cleanly into `$HOME/Projects/expedition/cartography/operator_cards.json` (`87 -> 89` cards, assigning canonical IDs `P472` and `P473`, zero duplicate IDs/titles, preserving schema parity).
   - Run the whole-89 native C11 `braid_hypergraph` engine (check `tools/braid_hypergraph*` / `tools/forward_unlock_explorer.py` for the exact command used on the 87-card run) and verify `100%` parity vs Python reference.
   - Update `$HOME/Projects/expedition/cartography/UNLOCK_FRONTIER.md` (append concise §32 for `P472..P473` + top new 89-card pairs/triples/walls) and `$HOME/Projects/expedition/cartography/frontier_portals.md` (add `P472..P473` + confirm `aletheia-frontier-specs` live public & `79jke/radius-three-parity#1` live open).
2. **Diagnose `CS-10` Alert (`check_031_audit040_aletheia_v12.py`):**
   - `reanchor_receipt.py` reported: `diagnose: RELAPSE_DETECTED health=95.0 alerts=1 warn=0 flagged=CS-10 (check_031_audit040_aletheia_v12.py: scatter_reduce_('mean', include_self=False) -> local c_j denom)`.
   - Inspect why `aletheia diagnose` flagged `CS-10` on `frontier_portals.md` + `AUDIT_LOG.md` (using `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia diagnose ...`).
   - Do NOT suppress or weaken `aletheia diagnose`! Determine whether an actual line in `AUDIT_LOG.md` or `frontier_portals.md` triggered it or if a recent ledger line lacks the exact denominator qualification, and report/fix cleanly only if it is an honest documentation clarification (otherwise report exact root cause cleanly).
3. **`SOP-8` Sync to `Foundation-0/aletheia-corpus` (`corpus-pass-118`):**
   - Inspect `$HOME/Projects/expedition/publish/aletheia-corpus` (confirm git status, branch, remote, and **verify `PR #2` is NEVER touched/closed/modified**).
   - Run the repo's secret-scrubbed corpus compiler cleanly to capture today's verified public/research milestones (`Foundation-0/aletheia-frontier-specs` live public, `79jke/radius-three-parity#1` live open, `ahrazzle/SiliGoedel-V3` `[BLINDED PASS]`, `kindelia/Kindelia` `#332-#334`, `apros` skill / `SOP-24`, `model_pareto_db`, `P451..P473`, Track 2B R6 `CLEAR_FOR_LIVE_SPEND`, Meta Wave-2 R3 `CLEAR_FOR_LIVE_SPEND`).
   - **MANDATORY GATES BEFORE PUSH:**
     - `3x -I --verify-only` deterministic parity (`0` diff).
     - `sha256sum -c SHA256SUMS` `100%` PASS.
     - `SECRET_SCRUB_RECEIPT.json` `0` secrets, `0` host paths (`[REDACTED_SECRET:unix_home_path]`), `0` unlicensed third-party code, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`.
     - Verify `Foundation-0/aletheia-corpus` `isPrivate` status via `gh` (and never touch `PR #2`).
     - Push cleanly to `main` (standalone `git -C ... push` command) and record exact commit SHA + receipt in `$HOME/Projects/expedition/scratch/CORPUS_PASS_118_RECEIPT.md`.
4. **Final Turn (`SOP-17`):**
   - Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` with receipt path, SHA-256, 89-card braid counts, `CS-10` finding, and `aletheia-corpus` commit SHA, followed by `swarm_wait` in the same final turn.
