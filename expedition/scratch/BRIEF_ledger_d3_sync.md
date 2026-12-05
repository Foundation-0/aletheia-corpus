# Brief: Wave A `[BLINDED PASS]` Signposts + Promote `D³` (`13/13 []`) & `T1–T3` to Private `wc-opti`/`wc-spec` + Sync Ledgers (`SOP-7`/`SOP-11b`/`SOP-15`)

## Mission
1. Post **`[BLINDED PASS]`** receipt comments for Wave A R3 (`wc-opti@0adba21d`, `wc-spec@9d3823ed`, `verification/reports/AUDIT_WAVE_A_R3_DEC04.md`, `P0=0 | P1=0`) on `wc-opti` (`#2/#3`), `wc-spec` (`#2/#3`), and `Foundation-0/wc-showcase#3` (`wc-showcase#1` strictly untouched!).
2. Promote our two brand-new post-compaction breakthroughs into **`Foundation-0/wc-opti` & `wc-spec`** (`isPrivate==true` verified live pre-push, `[PRE-AUDIT / TEAM-OPEN]` `SOP-11b`, zero host paths/secrets, `3x -I` bit-exact, `leanchecker --fresh RC=0`, `audit-check PASS`, updated `SHA256SUMS`):
   - In **`wc-opti`**: `experiments/dec04_d3_and_super_convergence/` containing scrubbed `probe_d3_principle.py`, `d3_principle_results.json`, `D3_PRINCIPLE_EXPEDITION.md`, `probe_super_convergences.py`, `super_convergences_results.json`, `SUPER_CONVERGENCE_MAP_DEC04_V2.md`, `SHA256SUMS`, and updated `INDEX.md`.
   - In **`wc-spec`**: `experiments/dec04_d3_principle_lean/` containing `ThirdOrderPrinciple.lean` (`13/13` literal `[]` axioms, `leanchecker --fresh RC=0`, `0` Choice, `0` `.lake` committed), `README.md`, `SHA256SUMS`, and updated `INDEX.md`.
3. Atomically update expedition ledgers (`SOP-7`, append cleanly, `0` secrets/host paths):
   - `$HOME/Projects/expedition/cartography/frontier_portals.md`: append **`P431`** (Apollo RL Dynamics `2612.04323v1` + `ApolloResearch/rl-dynamics`), **`P432`** (`luka0x12/Lyra-326M`), **`P433`** (`lluiseriksson` 27h delta `314->370`, `18` verified MIT Lean repos incl. `W(F₄)=1152` vs vacuous YM).
   - `$HOME/Projects/expedition/cartography/UNLOCK_FRONTIER.md`: append **`#29`** (`D³` Principle `CS-35` + `OptiFab G³` + `T1` Hodge-Curl+`D³`+`DetReduce-TSD` + `T2` Gauge-Respecting `PostTrain-KN` + `T3` `D₄→E₈→BW16` 4-lane `sm_120` tower).
   - `$HOME/Projects/expedition/verification/AUDIT_LOG.md`: append rows for `P431`–`P433`, Wave B Core `4/4 BLINDED PASS` (`AUDIT_WAVE_B_CORE_DEC04.md` & `R2`), Wave A R3 `BLINDED PASS` (`AUDIT_WAVE_A_R3_DEC04.md`), PI-approved PRs (`silikernels#23`, `siliquant#139`, `math0#78`, `silitrain#2`, `transverse-interp#10`), merges (`holoemit#3`, `bayt-al-hikma#26`), `incentre-lattices#113` (honest `REVIEW_REQUIRED`), & `wc-showcase#3`.

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.
- **LIVE `isPrivate` CHECK BEFORE EVERY PUSH:** Push ONLY to `Foundation-0/wc-opti` & `wc-spec` (`isPrivate==true`); ZERO pushes to any public repo; NEVER touch `wc-showcase#1`!
- **Standalone `git -C <dir> push ...` and `gh` commands** (zero `&&`/`;`/`$(...)` per `SOP-20`).
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO bare `assert`s, ZERO host paths, ZERO `license:null` code, `PYCACHE=0`, `.lake=0`.**
- Run `3x -I` on promoted Python scripts, `leanchecker --fresh RC=0` on `ThirdOrderPrinciple.lean` (in temp dir so `.lake=0`), `sha256sum -c SHA256SUMS`, and `audit-check --safety-scan --include-host-hygiene` (`PASS`) on new files!
- Write receipt to `$HOME/Projects/expedition/scratch/LEDGER_D3_SYNC_RECEIPT.md` with all pushed SHAs, comment URLs, and ledger SHA-256s.
- In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, pushed SHAs, and ledger hashes, then call `swarm_wait`.
