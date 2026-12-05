# Portal Excavation Brief — Dec 05 Wave 3A (JEPA, Sampler, Sphere-Encoder, Fragile-Edits, CleanJepa)

You are an Aletheia portal scout (`$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` / `SKILL.md`).
Follow Laws 1–5 and SOP-9, SOP-10, SOP-12, SOP-16, SOP-18, SOP-19, SOP-20, SOP-22. Keep context `<300K`; write outputs to disk; never inline large blobs.

## Target Portals (5 Clusters, 7 URLs)
1. **Cluster G (JEPA Scaling):**
   - `https://arxiv.org/html/2612.06223v1`
   - `https://jepa-scaling.github.io/`
2. **Cluster H (Tufa Labs — Optimizing the Sampler):**
   - `https://tufalabs.ai/research/optimizing-the-sampler/`
3. **Cluster I (Sphere-Encoder T2I):**
   - `https://sphere-encoder.github.io/t2i/`
4. **Cluster J (Fragile Edits):**
   - `https://arxiv.org/html/2606.23276v3`
   - `https://github.com/FloofCat/fragile-edits`
5. **Cluster K (CleanJepa):**
   - `https://github.com/HappyFox001/CleanJepa`

## Mandatory Tasks
1. **Fetch & Excavate (SOP-18, cycle-safe, public-only, 0 CAPTCHA bypass):**
   - Fetch all 7 URLs cleanly (honestly log `BLOCKED_CAPTCHA`/`HTTP_ERR` if gated — never bypass).
   - Trace depth 1 -> 2 outbound links (linked GitHub repos, HF models/datasets, papers, author public graphs SOP-10, branches & open PRs SOP-9) and save DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LINK_DAG_DEC05_JEPA_SPHERE.json`.
   - **License-First Quarantine:** Check licenses on `FloofCat/fragile-edits`, `HappyFox001/CleanJepa`, and any linked `sphere-encoder`/`jepa-scaling` repos FIRST! Quarantine unlicensed repos strictly read-only (`0` bytes copied into `expedition/`). Flag any clean `SOP-23` upstream PR opportunities on permissive repos.
2. **Stage A -> Stage B Exact-Operator Distillation (Law 5, Own-Terms-First, 0 Smuggling):**
   - Strip buzzwords to coordinate-/unit-free mathematical/systems primitives.
   - Specifically test **non-forced** exact-operator intersections (and log explicit `NO_FORCED_BRIDGE` walls where vocabulary similarity is superficial!):
     - **`sphere-encoder.github.io/t2i/`** vs our **`HoloSphere` / `SphereMap` / `SiliQuant` spherical quantization & `D4/E8` hypersphere geometry** (be extra strict against vocabulary smuggling: "sphere" alone is NOT an isomorphism — check the actual map/manifold/loss!).
     - **`tufalabs.ai/research/optimizing-the-sampler/`** vs **HALO `J_q-CISPO` / `OrthTriad` rollout sampling, `P443` DuoDiscover search, and local `SiliStandby` (`SiliQwen-4`/`SiliGoedel-V3`) decoding/sampling**!
     - **`FloofCat/fragile-edits` (`2606.23276v3`)** vs **`P455` Trait Hitchhiking, `P456` LRH, `LoRA-K1` recovery, and HALO safety stability**!
     - **`jepa-scaling` (`2612.06223v1`) + `CleanJepa`** vs **representation collapse, `OrthTriad`, `S102`, `SiliQuant` activation-space whitening/projection**!
3. **Turn-0 Domain-Stripped Interposition (SOP-19 & SOP-16):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<clean title>" --text "<stage-A stripped summary>" --json` for each cluster across all 7 pillars (including `Bayt al-Ḥikma` SOP-16). Save raw JSON outputs under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/interpose_dec05_js_*.json`.
4. **Isolated Operator Cards + RO Native `braid_hypergraph` Preview (SOP-22/22b):**
   - Write new `OPERATOR_CARD_V1` cards (use clean provisional IDs `TMP_JS_G`..`TMP_JS_K` so our central merger assigns clean sequential `P*` IDs!) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_JEPA_SPHERE.json` (do NOT edit `cartography/operator_cards.json` directly!).
   - Run a **read-only** braid preview against `cartography/operator_cards.json` via native `braid_hypergraph`, reporting top constructive pairs/triples + destructive-interference/firewall walls.
5. **SOP-12 Preregistered Stage-1 Hypotheses (Steelman + Kill Gates):**
   - Specify concrete falsifiable Stage-1 experiments + matched nulls + kill gates for every `N1/N2` survivor.
6. **Outputs:**
   - Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PORTAL_DEC05_JEPA_SPHERE_REPORT.md`
   - Isolated cards: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_JEPA_SPHERE.json`
   - Link DAG: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LINK_DAG_DEC05_JEPA_SPHERE.json`
   - Compute SHA-256 of report + cards, post a concise `<=8L / <=1,500 B` `[done]` message via `post_message`, and immediately call `swarm_wait`. Zero `tool_calls=[]`!
