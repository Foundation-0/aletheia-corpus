# Portal Excavation Brief — Dec 05 Wave 4 (`2612.05253v1` & `2409.10967`)

You are an Aletheia portal scout (`$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` / `SKILL.md`).
Follow Laws 1–5 and SOP-9, SOP-10, SOP-12, SOP-16, SOP-18, SOP-19, SOP-20, SOP-22. Keep context `<250K`; write outputs to disk; never inline large blobs.

## Target Portals (2 Papers)
1. `https://arxiv.org/html/2612.05253v1`
2. `https://www.alphaxiv.org/pdf/2409.10967` (and canonical `https://arxiv.org/abs/2409.10967` / `https://arxiv.org/html/2409.10967` or PDF if alphaxiv redirects/gates — never bypass any CAPTCHA!)

## Mandatory Tasks
1. **Fetch & Excavate (SOP-18, cycle-safe, public-only, 0 CAPTCHA bypass):**
   - Fetch both papers cleanly (extract exact theorems, definitions, algorithms, benchmarks, failure modes, and linked code/data repos).
   - Trace depth 1 -> 2 outbound links (GitHub repos, HF models/datasets, companion blog posts, author public graphs SOP-10, non-`main` branches & open PRs SOP-9) and save DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LINK_DAG_DEC05_W4.json`.
   - **License-First Quarantine:** Check licenses on ALL linked repos FIRST; quarantine unlicensed repos strictly read-only (`0` bytes copied into `expedition/`). Note any clean `SOP-23` upstream PR opportunities on permissively licensed repos.
2. **Stage A -> Stage B Exact-Operator Distillation (Law 5, Own-Terms-First, 0 Smuggling):**
   - Strip buzzwords (*Stage A*) to coordinate-/unit-free mathematical/algorithmic primitives (*Stage B*).
   - Tag novelty/scope/oracle honestly (`N0`/`N1`/`N2`, `exact`/`sampled`/`anchor`, explicit `NO_FORCED_BRIDGE` walls where no exact morphism exists).
   - Test concrete non-forced intersections with our active tracks (`HALO`, `SiliQuant`/`.slqw v5`, `SiliStandby`/`P443`, `EKA-1`, `P455–P471`, `math0`, `OptiFab`, `S102`, `Aletheia`, `Bayt al-Ḥikma` SOP-16).
3. **Turn-0 Domain-Stripped Interposition (SOP-19 & SOP-16):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<clean title>" --text "<stage-A stripped summary>" --json` for each paper across all 7 pillars. Save raw JSONs under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/interpose_dec05_w4_*.json`.
4. **Isolated Operator Cards + RO Native `braid_hypergraph` Preview (SOP-22/22b):**
   - Write new `OPERATOR_CARD_V1` cards (provisional IDs `TMP_W4_1`, `TMP_W4_2`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_W4.json` (do NOT edit `cartography/operator_cards.json` directly!).
   - Run a **read-only** native `braid_hypergraph` preview against current `cartography/operator_cards.json`, reporting top constructive pairs/triples + firewall/DI walls.
5. **SOP-12 Preregistered Stage-1 Hypotheses + Zero-Shared-Code Verifier:**
   - Write falsifiable Stage-1 experiments + matched nulls + kill gates for any `N1/N2` survivors, plus a deterministic `3x -I -B` verifier script if exact numerical/algebraic checks apply!
6. **Outputs:**
   - Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PORTAL_DEC05_W4_REPORT.md`
   - Isolated cards: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_W4.json`
   - Link DAG: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LINK_DAG_DEC05_W4.json`
   - Compute SHA-256 of report + cards, post a concise `<=8L / <=1,500 B` `[done]` message via `post_message`, and immediately call `swarm_wait`. Zero `tool_calls=[]`!
