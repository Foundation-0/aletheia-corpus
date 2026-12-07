# Pass 91 Hyperspheric Fold (`cartographer-p91`) — CPU-Only

## Mission
Execute Hyperspheric Fold Pass 91 across `$HOME/Projects/expedition/cartography/` after Wave-23 Portal Weave (`WAVE23_UNIFIED_CONVERGENCE_MAP.md`) and the 5 newly landed PRs (`jasontitus/loopedqwen#1`, `Foundation-0/cave-expedition#32`, `Foundation-0/continuum#20`, `Foundation-0/bayt-al-hikma#21`, `Foundation-0/point-charges#30`), keeping context `< 300K` (zero GPU/PyTorch/Claude; zero edits to `track-s*` or `AUDIT_LOG.md`).

## Inputs (Bounded `<= 120L` Slices)
- `$HOME/Projects/expedition/scratch/WAVE23_UNIFIED_CONVERGENCE_MAP.md` (`9f6389dc...`)
- `$HOME/Projects/expedition/scratch/COMPACTION_PORTAL_WEAVE_CHECKPOINT_20261128_1654.md` (`2656dfaa...`)
- `$HOME/Projects/expedition/cartography/frontier_portals.md` (tail `<= 80L` only — `Portals 242..258`)
- `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (tail `<= 80L` only)
- `$HOME/Projects/expedition/cartography/VALUE_CAPTURE_LEDGER.json` (inspect schema & update cleanly via script, never unbounded full print)

## Tasks
1. Update `$HOME/Projects/expedition/cartography/VALUE_CAPTURE_LEDGER.json`: register Pass 91 (`jasontitus/loopedqwen#1`, `cave-expedition#32`, `continuum#20` + tracker `#21`, `bayt-al-hikma#21`, `point-charges#30` + tracker `#31`, `Portals 242..258` + `SOP-10` Backfill `0thernes`/`KenWuqianghao`/`LuminaBench`, `WAVE23_UNIFIED_CONVERGENCE_MAP.md`, and live GPU dispatch `Track S200` / `EXP-Q100a`). Preserve all prior entries verbatim.
2. Append Pass 91 section to `$HOME/Projects/expedition/cartography/UNIFIED_OPERATOR_ATLAS.md` documenting the 6 Wave-23 exact-operator triangles (`Exact16 U8U8 + SECDED(72,64) + Freivalds`, `Tess-4.5 145-tensor delta + uzu H_N(D H_32) + kenwu-lab Had.16.3 -3/7`, `DCLM L_ans + FO-NPG`, `nvidia-idle-clock + FBR hi-lo-hi + llm.asm eBPF`, `demolab research_dag + pequalnp guards`, `Petersen 4/3 + Aquarius/Winding + 0thernes`).
3. Run `$HOME/Projects/expedition/tools/forward_unlock_explorer.py` (or repo-standard updater) to refresh `$HOME/Projects/expedition/cartography/UNLOCK_FRONTIER.md` (`SOP-22`) and rebuild/update `$HOME/Projects/expedition/cartography/epistemic_rag.sqlite` (`PRAGMA integrity_check` == `ok`, `>=` prior node/edge counts!).
4. Verify `aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` PASS on updated artifacts (`0` new `unix_home_path` leaks, `0` CRLF, valid JSON).

## Handoff
Post a `<= 12`-line `@coordinator [done]` summary with updated SHA-256s, SQLite node/edge counts + `integrity_check`, and `UNLOCK_FRONTIER` stats, AND call `swarm_wait` in the same final turn!
