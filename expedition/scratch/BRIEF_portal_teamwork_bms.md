# Assignment: Portal Excavation, Interposition & Convergence — Teamwork + BMS (Dec 05)

## Portals to Excavate (5 Public URLs)
1. `https://arxiv.org/html/2610.17184v1`
2. `https://research.google/blog/advancing-science-engineering-with-antigravitys-teamwork-feature/`
3. `https://antigravity.google/blog/autonomous-codebase-optimization-with-teamwork/`
4. `https://arxiv.org/html/2403.04571v2`
5. `https://mathoverflow.net/questions/518288/is-the-order-type-of-the-bashicu-matrix-system-the-proof-theoretic-ordinal-of-z/518402#518402`

## Required Execution Steps (Aletheia Method Laws 1-5 + SOP-7/12/16/18/19/22b)
1. **Live Fetch & Nested-Link DAG (`SOP-18`):**
   - Fetch and read full text of all 5 public portals (use `curl`/Python HTTP or `search_web`; NEVER bypass CAPTCHAs or paywalls — report cleanly if any URL is gated/404).
   - Triage high-signal outbound links (depth 1 -> depth 2, cycle-safe, public-only) — e.g. linked GitHub repos, Lean/Coq repos, companion papers, benchmarks, or proofs — and save the DAG to `$HOME/Projects/expedition/scratch/PORTAL_DEC05_TEAMWORK_BMS_DAG.md`.
   - For any linked public GitHub repo, check license (`isPrivate==false`, SPDX), non-`main` branches, and open PRs (`SOP-9`).
2. **Turn-0 Domain-Stripped Interposition (`SOP-19`):**
   - Strip domain labels to raw mathematical/systems primitives (Stage A -> Stage B) and run:
     `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "<title>" --text "<primitives>" --json`
     for each major cluster (Teamwork / Autonomous Optimization, Paper `2610.17184v1`, Paper `2403.04571v2`, BMS Proof-Theoretic Ordinal `518288/518402`) across all 7 expedition pillars (including `Bayt al-Ḥikma` `SOP-16`, honest `NO_FORCED_BRIDGE` if no exact operator bridge exists).
3. **Deep Steelman & Exact-Operator Transfer (Laws 2, 4, 5):**
   - **Teamwork & Autonomous Optimization cluster:** Extract concrete architectural/algorithmic operators (role topology, evaluator/verifier loops, evolutionary/mutation/search scheduling, stagnation recovery, context isolation, speedup telemetry) and diff them honestly against our current Aletheia `/swarm` + `SOP-20/21/22b` + `tools/braid_matcher.py`. Identify exact upgradeable mechanisms (NO buzzwords — typed objects/maps/obstructions only).
   - **BMS / Ordinal & ArXiv Papers cluster:** Extract exact mathematical theorems, proof-theoretic ordinals, termination/well-foundedness obstructions, or formal-verification/algorithmic primitives. Check exact bridges to Lean `4.36.0` termination/proof-search (`SiliGoedel-V3` / `aletheia-frontier-specs` / `math0`) and `braid_matcher.py`.
   - Tag every finding strictly with Law-4 novelty (`N0`/`N1`/`N2`), scope, and honest negative/obstruction notes.
4. **Live Convergence Integration (`braid_matcher.py` + Ledgers):**
   - Add typed `OPERATOR_CARD_V1` cards for the genuinely new verified operators extracted from these 5 portals into `$HOME/Projects/expedition/cartography/operator_cards.json` (backing up first or verifying JSON schema + `3x -I` determinism of `python3 -I -B $HOME/Projects/expedition/tools/braid_matcher.py`!) and record top newly unlocked `LOCK x KEY` pairs/triples and Dead-End Resurrections.
   - Update `$HOME/Projects/expedition/cartography/frontier_portals.md` (append concise dated entries) and `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (append falsifiable preregistered Stage-1 experiments + kill gates per `SOP-12`).
5. **Write Full Report & Clean Handoff:**
   - Save full structured report to `$HOME/Projects/expedition/scratch/PORTAL_DEC05_TEAMWORK_BMS_REPORT.md` (with `sha256sum` receipt).
   - Stay `<350K` context (`<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, 0 secrets/host-path leaks).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, report path + SHA-256 + top concrete findings & newly unlocked braids) AND call `swarm_wait` in the same turn.
