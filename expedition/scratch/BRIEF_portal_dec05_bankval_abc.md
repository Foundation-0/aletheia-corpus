# Portal Excavation Brief — Dec 05 Wave 2 (6 URLs, 4 Clusters)

You are an Aletheia portal scout (`$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` / `SKILL.md`).
Follow Laws 1–5 and SOP-9, SOP-10, SOP-12, SOP-16, SOP-18, SOP-19, SOP-20, SOP-22. Keep context `<300K`; write outputs to disk; never inline large blobs.

## Target Portals (6 URLs, 4 Clusters)
**Cluster C (ABC-RESEARCH):**
1. `https://github.com/Miyamoto-Renya/ABC-RESEARCH`

**Cluster D (DatologyAI Generative Curriculum Learning):**
2. `https://labs.datologyai.com/blog/generative-curriculum-learning`
3. `https://arxiv.org/html/2612.04319v1`

**Cluster E (Zenodo 24842983):**
4. `https://zenodo.org/records/24842983`

**Cluster F (RiddleHe Single-Head Full Attention + Token Embeddings as Value Input / `bank_of_values`):**
5. `https://riddlehe.github.io/blog/full-attention-layers-can-use-a-single-head-with-token-embeddings-as-value-input.html`
6. `https://github.com/RiddleHe/nanochat/tree/research/bank_of_values`

## Mandatory Tasks
1. **Fetch & Excavate (SOP-18, cycle-safe, public-only, 0 CAPTCHA bypass):**
   - Fetch all 6 URLs cleanly (if any URL hits CAPTCHA/403, record `BLOCKED_CAPTCHA`/`HTTP_ERR` honestly and do NOT bypass).
   - Trace depth 1 -> 2 outbound links (linked repos, branches, open PRs SOP-9, Zenodo files/DOIs, blog links, author public GitHub/HF graph SOP-10) and save the DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LINK_DAG_DEC05_BANKVAL_ABC.json`.
   - **License-First Quarantine:** For `Miyamoto-Renya/ABC-RESEARCH`, `RiddleHe/nanochat`, and any Zenodo/linked repo, verify license FIRST! Quarantine any unlicensed repo strictly read-only (`0` upstream bytes copied into `expedition/`). Note any genuine `SOP-23` upstream PR opportunities on permissively licensed repos.
2. **Stage A -> Stage B Exact-Operator Distillation (Laws 2, 3, 4, 5 — Steelman First, 0 Numerology):**
   - Strip domain labels (*Stage A*) to exact mathematical/systems primitives (*Stage B*).
   - For **`ABC-RESEARCH`**: Steelman honestly before judging! Check whether it has formal Lean/Coq proofs, exact computational bounds, or heuristic/conjectural arguments — inspect actual files, never judge from title!
   - For **`bank_of_values` (`RiddleHe`)**: Extract the exact architectural mechanism (single-head full attention with token embeddings as V input, exact parameter/KV-cache savings, attention-sink/value-bank geometry, scaling & perplexity trade-offs) and test exact operator correspondence with our **`Gemma-4` PLE / `k_eq_v` / `SiliQwen-4` TokenPage PLE / `.slqw v5` 8 GB KV-cache**!
   - For **`Generative Curriculum Learning` (`2612.04319v1`)**: Extract the exact data/curriculum operator and check exact non-forced transfer to **HALO RL/SFT (`Gemma-4-31B-it` / `Muse-Glimmer-30B`)**, **Track 2B LoRA-K1 recovery**, and **`P443` DuoDiscover**!
   - For **`Zenodo 24842983`**: Inspect metadata, abstract, files, license, and exact formal/empirical claims cleanly.
3. **Turn-0 Domain-Stripped Interposition (SOP-19 & SOP-16):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<clean title>" --text "<stage-A stripped summary>" --json` for each cluster across all 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma` SOP-16). Save raw JSON outputs under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/interpose_dec05_bankval_*.json`.
   - Tag every transfer honestly (`N0`/`N1`/`N2`, `exact`/`sampled`/`anchor`, `NO_FORCED_BRIDGE` firewalls).
4. **Isolated Operator Cards + RO Native `braid_hypergraph` Preview (SOP-22/22b):**
   - Write new `OPERATOR_CARD_V1` cards (use temporary IDs `P459+` or `TMP_BV_*` clearly labeled so the merger assigns clean sequential IDs!) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_BANKVAL_ABC.json` (do NOT edit `cartography/operator_cards.json` directly!).
   - Run a **read-only** braid preview against `cartography/operator_cards.json` using native `braid_hypergraph`, reporting top constructive pairs/triples AND destructive-interference/firewall walls.
5. **SOP-12 Preregistered Stage-1 Hypotheses (Steelman + Kill Gates):**
   - For each surviving `N1/N2` transfer, specify a falsifiable Stage-1 experiment with matched nulls and kill gates.
6. **Outputs:**
   - Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PORTAL_DEC05_BANKVAL_ABC_REPORT.md`
   - Isolated cards: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_BANKVAL_ABC.json`
   - Link DAG: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LINK_DAG_DEC05_BANKVAL_ABC.json`
   - Compute SHA-256 of report + cards, post a concise `<=8L / <=1,500 B` `[done]` message via `post_message`, and immediately call `swarm_wait`. Zero `tool_calls=[]`!
