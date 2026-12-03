# Brief: `scout-p396-398` — Excavate Portals 396–398 (`MiniMax-AI/MiniMax-M4`, `conjectures.io`, `Radical AI CoreWeave`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<300K`. Strict `H4`: ZERO Claude models/tools. CPU-only (`0` weight pulls, strictly READ-ONLY upstream, `0` edits to `expedition/` ledgers, `0` CAPTCHA bypass).

## Portals
- **P396 (PRIORITY FRONTIER MODEL ARCHITECTURE!):** `https://github.com/MiniMax-AI/MiniMax-M4` (check ALL branches/PRs `SOP-9`, `MiniMax-AI` GH org + HF org `MiniMaxAI` `SOP-18`, tech report/arXiv/config.json/modeling code — dissect exact attention/lightning-attn/MoE/router/quant/FP4/FP8/KV-cache/MTP/training-RL architecture & compare directly against `HALO`/`wc-opti`, `SiliStack`, `wc-spec`, and `transverse-interp`!)
- **P397:** `https://conjectures.io/results/b03bcd66-f923-4d67-a866-76f87400bb8c/solution` (extract exact conjecture statement, proof/Lean/formal artifacts, author, license, and verify mathematically if feasible!)
- **P398:** `https://www.radical-ai.com/news/radical-simulates-millions-of-atoms-with-coreweave` (extract MLIP architecture, scaling kernel/communication/FP8-FP4/sharding details, benchmark numbers, linked repos/papers — map onto `S102`, `OptiFab`, `wc-opti`, `SiliKernels`!)

## Protocol (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`, `SOP-23`)
1. **Nested-Link DAG (`SOP-18`) & Symmetric GH+HF Scan:** Extract depth 1 -> 2 outbound links; save acyclic DAG to `$HOME/Projects/expedition/scratch/PORTAL_396_398_DAG.json`. Clean up any temp clones in `$HOME/.cache/aletheia-snaps/p396_398/` before exit!
2. **Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16`):** Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` across all 7 pillars + map exact-operator unlocks onto `wc-opti`, `wc-spec`, `transverse-interp`, `S102`, `OptiFab`. Enforce Law-5 (`NO_FORCED_BRIDGE` where no exact operator maps!).
3. **Honest `N0`/`SOP-23` Audit:** Check licenses (`license:null` quarantine!), modeling bugs/edge cases, or clean upstream catches.
4. **Report & Audit:** Write `$HOME/Projects/expedition/scratch/PORTAL_396_398_REPORT.md` (with ready-to-append ledger blocks & falsifiable `EXP-P396..P398` specs). Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/PORTAL_396_398_REPORT.md --safety-scan --include-host-hygiene` (`0` findings).
5. **Handoff:** Close via `post_message` (`<=8L`, `<=1500 B`, `[done]`, key findings + licenses + unlocks + report/DAG SHA-256s) AND `swarm_wait(since=5954)` in the same turn.
