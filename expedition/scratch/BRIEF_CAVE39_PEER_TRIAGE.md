# Worker Brief: `cave39-peer-triage` — Deep Triage of `cave-expedition` Issue #39 & PR #40 (Content Harvest + System Gap Diagnosis)

## 0. PI Signal (High Priority)
The PI flagged:
> "high value peer contribution just posted in cave-expedition issue #39 and PR #40 - highlights much valuable content plus gaps in our system itself"

## 1. Strict Guardrails (`K-06` Host Safety + Laws 1–5)
- **HOST RESOURCE GUARD (`K-06` — CRITICAL!):** Right now host `load=14.56`, `MemAvailable=3.1 GiB` (other workers are running CPU/Lean). Keep this worker **ULTRA-LIGHTWEIGHT (`<150 MiB` RAM, single-threaded `OMP_NUM_THREADS=1`)**:
  - **DO NOT run `lake build`, `leanchecker`, PyTorch, or multi-threaded NumPy!**
  - Use strictly `gh api` / `gh issue view` / `gh pr view` / `gh pr diff`, lightweight Python stdlib (`int`/`Fraction`/JSON), and bounded `<=120L` slices.
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` and **`apros`** (`$HOME/.agents/skills/apros/SKILL.md` for drafting any peer-facing response).
- **STRICT `H4` (0-Claude on ML/RL/inference/arch/WSP):** Use non-Claude external CLI peers only if needed.
- **DO NOT merge PR `#40` or post public GitHub comments directly** during this triage pass — stage the complete `apros`-polished review comment / merge recommendation cleanly on disk so `@coordinator` / PI can review & act with full visibility!
- **NEVER leak secrets, `chabi/*`, host paths, or `HOLD_PRIVATE_TOS` Meta raw API data.**

## 2. Exact Execution Plan
1. **Locate & Snapshot `cave-expedition` Issue `#39` & PR `#40` (`SOP-9`, `SOP-18`):**
   - Resolve the exact `owner/repo` slug for `cave-expedition` (check `gh repo list Foundation-0`, `ahrazzle`, `Proven-Commons`, `siliconcordat`, `Moissanite-Labs`, `aska-physical`, or `gh search repos cave-expedition`).
   - Fetch full metadata, body, ALL comments, review comments, commit list, changed files, and full patch/diff of **Issue `#39`** and **PR `#40`** via `gh api` / `gh issue view` / `gh pr view` / `gh pr diff`.
   - Save raw snapshots cleanly into `$HOME/Projects/expedition/scratch/cave39_pr40/` (NEVER inline >4 KiB into chat/board!).
   - Follow any outbound links/commits/files referenced inside `#39` and `#40` (`SOP-18`, public-only, cycle-safe) and check any related open PRs/branches on `cave-expedition` (`SOP-9`).
2. **Part A — Harvest Valuable Scientific / Technical / Architectural Content (`Laws 1–5`, `SOP-19`, `SOP-16`, `SOP-22`):**
   - Strip labels (`Stage A -> Stage B`, `Law 5`) and catalog every distinct scientific, mathematical, architectural, or engineering contribution in Issue `#39` and PR `#40`.
   - Steelman (`Law 2` / `Law 2b`) each major point and verify factual/mathematical/code claims against our actual local repo/files (`Law 3` & `Law 4` — honest `CONFIRMED` / `PARTIAL` / `FALSIFIED` + `N0`/`N1`/`N2`!).
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` (`SOP-19`) across our 7 pillars + overnight breakthroughs (`Caelis`, `PC-WSC`, `SiliGoedel-Qwen4`, `NeDO`, `Eriksson`, physical mechanisms) and map concrete `U-1..U-5` unlocks & cross-org transfers (`SOP-22`)!
3. **Part B — Brutally Honest Diagnosis of Gaps in OUR System (`SOP-21` Kaizen / Aletheia Architecture):**
   - Enumerate EVERY gap, blind spot, failure mode, or architectural/process deficiency in **our own system** (Aletheia plugin, swarm coordination, verification/oracle coverage, corpus sync, repo/PR workflows, tool hygiene, epistemic blind spots) highlighted directly or indirectly by `#39` and `#40`.
   - For each gap, classify:
     - **Severity (`P0` / `P1` / `P2`)** & exact root cause (citing exact local file/line in our plugin/repo!),
     - **Concrete Fix Blueprint** (exact files/scripts/SOPs to change — respecting `AGENTS.md < 24,000 B` and `SOP-11b` anti-meta-theater ethos: fix REAL capability/epistemic/quality gaps, NOT bloat!),
     - **Immediate Action Owner** (e.g., `kaizen-weaver-v7` vs dedicated engineering worker vs immediate PR `#40` integration!).
4. **Part C — Peer Review Draft (`apros`) & Disk-Backed Ledger Updates (`SOP-7`, `SOP-12`):**
   - Draft a genuinely thoughtful, humble, razor-sharp **`apros`-voiced** peer-review response for Issue `#39` & PR `#40` at `$HOME/Projects/expedition/scratch/cave39_pr40/DRAFT_APROS_REVIEW.md` (acknowledging exact contributions, verified findings, honest catches if any, and concrete integration/fix roadmap).
   - Write full structured report to `$HOME/Projects/expedition/verification/reports/CAVE39_PR40_PEER_TRIAGE_DEC06.md` and concise executive receipt to `$HOME/Projects/expedition/scratch/CAVE39_PR40_RECEIPT.md`.
   - Update `$HOME/Projects/expedition/cartography/frontier_portals.md`, `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`, `$HOME/Projects/expedition/cartography/UNLOCK_FRONTIER.md`, and `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (verified via `$HOME/.local/bin/aletheia audit-check`).

## 3. Completion Protocol (`SOP-17`)
- Post a **`<= 8` line / `<= 1,500 B`** `[done]` summary on the swarm board with exact repo slug, report path + SHA-256, top 3 valuable content harvests, top 3 concrete gaps in our system, and PR `#40` verdict (`APPROVE` / `COMMENT` / `REQUEST_CHANGES` + draft path), then immediately call `swarm_wait` (0 `tool_calls=[]`).
