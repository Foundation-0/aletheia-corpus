# Portal Excavation Brief — Dec 05 Post-Compaction Wave (5 URLs, 2 Clusters)

You are an Aletheia portal scout (`$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` / `SKILL.md`).
Follow Laws 1–5 and SOP-9, SOP-10, SOP-12, SOP-16, SOP-18, SOP-19, SOP-20, SOP-22. Keep context `<300K`; write outputs to disk; never inline large blobs.

## Target Portals (5 URLs)
**Cluster A (Trait Hitchhiking):**
1. `https://astroautomata.github.io/trait-hitchhiking-web/index.html`
2. `https://arxiv.org/html/2611.14683v2`

**Cluster B (`2612.06321` + `2310.02207`):**
3. `https://arxiv.org/html/2612.06321v1`
4. `https://paperbreakdown.com/abs/2612.06321`
5. `https://arxiv.org/html/2310.02207v3`

## Mandatory Tasks
1. **Fetch & Excavate (SOP-18, cycle-safe, public-only, 0 CAPTCHA bypass):**
   - Fetch all 5 URLs (clean HTML/text extraction; if any URL is gated by CAPTCHA/403, record `BLOCKED_CAPTCHA`/`HTTP_ERR` honestly and do NOT bypass).
   - Trace depth 1 -> 2 outbound links (linked GitHub repos, HF models/datasets, companion blog posts, codebases, cited foundational repos) and save the link DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LINK_DAG_DEC05_HITCHHIKE.json`.
   - For every linked public GitHub repo (`isPrivate == false`): check license FIRST (quarantine unlicensed repos strictly read-only, 0 bytes copied into `expedition/`), enumerate non-`main` branches & open PRs (SOP-9), and scan the author's public GitHub/HF graph (SOP-10). Note any genuine `SOP-23` upstream contribution opportunities (bugs, vacuous proofs, exact extensions) on permissively licensed repos.
2. **Stage A -> Stage B Exact-Operator Distillation (Law 5, Own-Terms-First):**
   - Strip all domain labels/buzzwords (*Stage A*) down to coordinate-/unit-free mathematical/algorithmic primitives (coupling matrices, selection/gradient hitchhiking, subspaces, minimax/transport, invariants, failure modes, exact conditions).
   - Tag every finding honestly (`N0`/`N1`/`N2`, `exact`/`sampled`/`anchor`, scope limits, honest kills, `NO_FORCED_BRIDGE` walls). Never smuggle cross-domain unity from vocabulary!
3. **Turn-0 Domain-Stripped Interposition (SOP-19 & SOP-16):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<clean title>" --text "<stage-A stripped summary>" --json` for each distinct paper/portal across all 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma` SOP-16) and save raw JSON results under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/interpose_dec05_hitchhike_*.json`.
   - Specifically evaluate **concrete, non-forced** intersections with:
     - **HALO Competition (`Gemma-4-31B-it` / `Muse-Glimmer-30B` / `OrthTriad` / `J_q-CISPO` / safety & subliminal/hitchhiking traits!)** — HUGE potential relevance if "trait hitchhiking" / subliminal learning applies to RL/SFT safety & red-teaming!
     - **`SiliQuant` / `.slqw v5` / LoRA-K1 recovery (`SiliQwen-4`, `SiliGoedel-V3`, Track 2B)** — e.g. quantization-induced or LoRA-induced trait hitchhiking / subspace drift!
     - **`SiliStandby` dogfooding (`P443` DuoDiscover yardsticks) & `aletheia` audit engine**
     - **`math0`, `OptiFab`, `S102`, `Bayt al-Ḥikma`** (record explicit `NO_FORCED_BRIDGE` where no exact operator morphism exists!).
4. **Isolated Operator Cards + Native `braid_hypergraph` RO Preview (SOP-22/22b):**
   - Inspect the schema of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/operator_cards.json` (small slice only!) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_PRX_PARITY.json`.
   - Write new `OPERATOR_CARD_V1` cards (`P455+`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_HITCHHIKE.json` (do NOT edit `cartography/operator_cards.json` directly so we avoid multi-writer races!).
   - Run a **read-only** braid preview combining `operator_cards.json` (66) + `CARDS_PORTAL_PRX_PARITY.json` (4) + `CARDS_PORTAL_DEC05_HITCHHIKE.json` using our native C11 `braid_hypergraph` kernel (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sili_standby_accel/`) or `forward_unlock_explorer.py`, flagging both top constructive pairs/triples AND destructive-interference / firewall walls.
5. **SOP-12 Preregistered Stage-1 Hypotheses (Steelman + Kill Gates):**
   - For every `N1/N2` surviving operator transfer, formulate a concrete falsifiable Stage-1 experiment with matched null controls, exact metrics, and kill gates (ready to append to `cartography/EXPERIMENTATION_QUEUE.md` & `verification/AUDIT_LOG.md`).
6. **Outputs:**
   - Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PORTAL_DEC05_HITCHHIKE_REPORT.md`
   - Isolated cards: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_HITCHHIKE.json`
   - Link DAG: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LINK_DAG_DEC05_HITCHHIKE.json`
   - Compute SHA-256 of report + cards, post a concise `<=8L / <=1,500 B` `[done]` message via `post_message` with exact paths, SHA-256 prefixes, top findings/walls, and immediately call `swarm_wait`. Zero `tool_calls=[]` exit!
