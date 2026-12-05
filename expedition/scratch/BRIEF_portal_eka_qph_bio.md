# Portal Excavation Brief — Dec 05 Wave 3B (SciAdv PDF, 2611.15852v1, quant-ph/0412187, 2305.13035v5, Soket EKA-1 26B)

You are an Aletheia portal scout (`$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` / `SKILL.md`).
Follow Laws 1–5 and SOP-9, SOP-10, SOP-12, SOP-16, SOP-18, SOP-19, SOP-20, SOP-22. Keep context `<300K`; write outputs to disk; never inline large blobs.

## Target Portals (5 Clusters, 9 Sources incl. 2 Local PDFs)
1. **Cluster L (Science Advances PDF — local file):**
   - `[REDACTED_SECRET:unix_home_path]/Downloads/sciadv.aej6790.pdf`
2. **Cluster M (`2611.15852v1`):**
   - `https://arxiv.org/html/2611.15852v1`
3. **Cluster N (`quant-ph/0412187` — local PDF + arXiv):**
   - `[REDACTED_SECRET:unix_home_path]/Downloads/0412187v1.pdf` (canonical `https://arxiv.org/pdf/quant-ph/0412187`)
4. **Cluster O (`2305.13035v5`):**
   - `https://arxiv.org/html/2305.13035v5`
5. **Cluster P (Soket Labs `EKA-1` 26B):**
   - `https://soket.ai/reports/eka-1-technical-report.pdf`
   - `https://huggingface.co/soketlabs/EKA-1`
   - `https://aikosh.indiaai.gov.in/home/models/details/eka_1_26b_1.html`
   - `https://soket.ai/research/eka_1`

## Mandatory Tasks
1. **Extract Local PDFs + Fetch Web Portals (SOP-18, public-only, 0 CAPTCHA bypass):**
   - Extract text from `[REDACTED_SECRET:unix_home_path]/Downloads/sciadv.aej6790.pdf` and `[REDACTED_SECRET:unix_home_path]/Downloads/0412187v1.pdf` cleanly (via `pdftotext` / `pypdf` / `fitz` to scratch temp files; NEVER copy raw PDFs into `expedition/` or dump full text into context!).
   - Fetch `2611.15852v1`, `2305.13035v5`, and all 4 `EKA-1` URLs (including `config.json` metadata via HF API for `soketlabs/EKA-1` — DO NOT download model weights!!). Honestly log `BLOCKED_CAPTCHA`/`HTTP_ERR` if any endpoint is gated.
   - Trace depth 1 -> 2 outbound links (linked GitHub repos, HF org `soketlabs` repos/datasets, branches & open PRs SOP-9, author public graphs SOP-10) and save DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LINK_DAG_DEC05_EKA_QPH_BIO.json`.
   - **License-First Quarantine:** Check licenses on ALL repos & `soketlabs/EKA-1` FIRST! Quarantine any unlicensed repo strictly read-only (`0` bytes copied into `expedition/`).
2. **Stage A -> Stage B Exact-Operator Distillation (Law 5, Own-Terms-First, 0 Smuggling):**
   - Strip labels (*Stage A*) to coordinate-/unit-free mathematical/physical/architectural primitives (*Stage B*).
   - For **`soketlabs/EKA-1` (26B):** Inspect its exact `config.json` architecture (hidden size, `gcd`, MoE vs dense, attention type, vocab/multilingual tokenizer, norms/activations, license) and test EXACT compatibility with our **Track 2B `.slqw v5` + `A1..A4` adapters (`8 GB` RTX 3080 fit, VRAM estimate, HF Jobs pack cost!)** — could `EKA-1-26B` be a flagship multilingual/Indic `.slqw v5` candidate?!
   - For **`sciadv.aej6790.pdf` & `0412187v1.pdf` (`quant-ph`)**: Check exact mathematical/physical invariants against **`OptiFab`**, **`S102`**, **`math0`/`incentre`/`point-charges`**, **`SiliQuant`/`HoloSphere`**, and **`Bayt al-Ḥikma` (`SOP-16`)** — enforce strict `NO_FORCED_BRIDGE` walls where no exact morphism exists!
   - For **`2611.15852v1` & `2305.13035v5`**: Distill exact theorems/algorithms/empirical findings and test non-forced intersections with HALO, SiliQuant, Aletheia, and existing cards.
3. **Turn-0 Domain-Stripped Interposition (SOP-19 & SOP-16):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<clean title>" --text "<stage-A stripped summary>" --json` for each cluster across all 7 pillars. Save raw JSON outputs under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/interpose_dec05_eqb_*.json`.
4. **Isolated Operator Cards + RO Native `braid_hypergraph` Preview (SOP-22/22b):**
   - Write new `OPERATOR_CARD_V1` cards (use clean provisional IDs `TMP_EQB_L`..`TMP_EQB_P` so our central merger assigns clean sequential `P*` IDs!) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_EKA_QPH_BIO.json` (do NOT edit `cartography/operator_cards.json` directly!).
   - Run a **read-only** braid preview against `cartography/operator_cards.json` via native `braid_hypergraph`, reporting top constructive pairs/triples + destructive-interference/firewall walls.
5. **SOP-12 Preregistered Stage-1 Hypotheses (Steelman + Kill Gates):**
   - Specify falsifiable Stage-1 experiments + matched nulls + kill gates for every `N1/N2` survivor.
6. **Outputs:**
   - Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PORTAL_DEC05_EKA_QPH_BIO_REPORT.md`
   - Isolated cards: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_EKA_QPH_BIO.json`
   - Link DAG: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LINK_DAG_DEC05_EKA_QPH_BIO.json`
   - Compute SHA-256 of report + cards, post a concise `<=8L / <=1,500 B` `[done]` message via `post_message`, and immediately call `swarm_wait`. Zero `tool_calls=[]`!
