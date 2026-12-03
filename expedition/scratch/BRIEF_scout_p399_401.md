# Brief: `scout-p399-401` — Excavate Portals 399–401 (`arXiv:2611.28286v1`, `arXiv:2608.01692v4`, `FlorentinCDX/Beckmann-Transport-Models`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<300K`. Strict `H4`: ZERO Claude models/tools. CPU-only (`0` weight pulls, strictly READ-ONLY upstream, `0` edits to `expedition/` ledgers, `0` CAPTCHA bypass).

## Portals
- **P399:** `https://arxiv.org/html/2611.28286v1` (full equations/theorems/code links/benchmarks)
- **P400:** `https://arxiv.org/html/2608.01692v4` (full equations/theorems/code links/v4 revision diffs/benchmarks)
- **P401:** `https://github.com/FlorentinCDX/Beckmann-Transport-Models` (check ALL branches/open PRs `SOP-9`, author portfolio `FlorentinCDX` `SOP-10`, license, PDE/LP/optimal-transport discretizations — map onto `math0`/`quotient-lp`, `OptiFab`, `incentre-lattices`, `wc-opti`, `transverse-interp`!)

## Protocol (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`, `SOP-23`)
1. **Nested-Link DAG (`SOP-18`) & Symmetric GH+HF Scan:** Extract depth 1 -> 2 outbound links; save acyclic DAG to `$HOME/Projects/expedition/scratch/PORTAL_399_401_DAG.json`. Clean up any temp clones in `$HOME/.cache/aletheia-snaps/p399_401/` before exit!
2. **Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16`):** Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` across all 7 pillars + map exact-operator unlocks onto `wc-opti`, `wc-spec`, `transverse-interp`, `math0`/`quotient-lp`, `OptiFab`. Enforce Law-5 (`NO_FORCED_BRIDGE` where no exact operator maps!).
3. **Honest `N0`/`SOP-23` Audit:** Check licenses (`license:null` quarantine!), numerical/symbolic sanity checks, or clean upstream catches.
4. **Report & Audit:** Write `$HOME/Projects/expedition/scratch/PORTAL_399_401_REPORT.md` (with ready-to-append ledger blocks & falsifiable `EXP-P399..P401` specs). Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/PORTAL_399_401_REPORT.md --safety-scan --include-host-hygiene` (`0` findings).
5. **Handoff:** Close via `post_message` (`<=8L`, `<=1500 B`, `[done]`, key findings + licenses + unlocks + report/DAG SHA-256s) AND `swarm_wait(since=5954)` in the same turn.
