# Task: Full-Depth Portal Excavation (`LPI-341`) — `zenodo.org/records/18109461`, `arxiv.org/html/2610.39302v1`, and Peer Spinor / Associative Householder-WY / Escapement-NMR Thread

CPU-only excavation task (`$0.00` cloud spend). Do NOT touch the GPU, `heavy_model_loader.lock`, or active Dory/Opus working directories.

## Portals to Excavate to Exhaustion (`Law 1`, `SOP-10`, `SOP-18`, `SOP-19`, `SOP-27`)
1. **Zenodo Record:** `https://zenodo.org/records/18109461` (fetch metadata JSON via `https://zenodo.org/api/records/18109461`, list ALL attached files, versions, author ORCID/links, GitHub/HF outbound links, read text/PDF/README/code if public & reasonable size!).
2. **arXiv Paper:** `https://arxiv.org/html/2610.39302v1` (fetch full HTML text — fallback to `https://arxiv.org/abs/2610.39302v1` + PDF text extraction if HTML unavailable — extract exact title, authors, abstract, all core equations, theorems, architectures, benchmarks, code repo links, and prior-art citations!).
3. **Author-Graph & Nested-Link Expansion (`SOP-10` + `SOP-18`):**
   - For the authors of BOTH records (and any linked GitHub repos, HF orgs, or sibling Zenodo versions), enumerate public repos (`isPrivate==false`, non-`main` branches, open PRs!) and public linked datasets/papers cleanly (respect public endpoints only, zero CAPTCHA bypass).
   - Save the crawled link DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_silc_lpi341/LINK_DAG.json`.
4. **Contextual Anchor — The 5 Peer Images Already Read (`silc.png` + `1.png`..`4.png`):**
   - `silc.png`: `425K SU(2)+Glial O(T)` (0% Norm/RoPE/buried MLP), `1x(256)=2.108 -> 4x(1024)=2.109` (`+0.0008` drift), `Lyap lambda_L = -0.159` (`K=6->8: -0.183`, `88.2%` kick recovery), `S_act = 2.62` (`18.3x` lower outliers), `Q1.15` Hierarchical EVAL mod 5 `71.75%` OOD (`+28.25 pp` vs `Looped-TF`), `52.2%` Depth-10 (`+22.4 pp`).
   - `1.png`: "vanilla Transformer decoder falls out as the broken limit of the complex $(\omega, \gamma)$ spinor loop when forced onto a flat real vector space."
   - `2.jpeg`: "Why Timed Pulses Require a Resonant Spinor Field (The Escapement / Pulsed-NMR Law)" — solves what SNNs got backwards about pulsed activations with timing.
   - `3.png`: Associative ket-bra contraction $\sum_j |v_j\rangle\langle k_j | q_i\rangle = \left(\sum_j |v_j\rangle\langle k_j|\right)|q_i\rangle$.
   - `4.png`: Head-to-head (`20k` steps / `81.92M` TinyStories tokens, RTX 4060): Previous Pairwise LLG (`3.59M`) vs **New Associative Householder-WY (`3.13M`)**: `-12.8%` params, `-24.1%` FLOPs, **`+25%` faster & `-40%` VRAM at `T=512` (flat $O(T)$)**, **`Val 1x/4x bpb = 0.816/0.783` (`-0.0331` negative drift!)**, `Test 4x PPL 8.17 (bpb 0.773)`, **`K`-extrapolation `K=6->8->12->16`: `9.40 -> 9.59 -> 11.73 -> 17.02` (`-8.47` PPL better at `K=16`)**, `fp_loss = 0.0115` (`2x` tighter), Glial tension `1.77` (`4.6x` better conditioned, uncertainty sensor revived `r=+0.202 / AUROC=0.589`), **`1.732x` outliers / `+0.0004` W8A8 INT8 bpb (lossless!)**.

## Exact-Operator Interposition & Synthesis (`Law 5`, `SOP-19`, `SOP-25`, `SOP-27`)
1. Run Turn-0 Domain-Stripped Interposition:
   `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "..." --text "..." --json`
   using the stripped mathematical operators from BOTH Zenodo `18109461`, arXiv `2610.39302v1`, and `1.png..4.png`!
2. Map EVERY concrete exact operator (zero vocabulary smuggling!) onto our 7 pillars — especially:
   - **Dory 2.0 4B (`GDP` = Gated Delta Product of Householder reflections $I - \beta_t k_t k_t^\top$ via WY representation!!)** — EXACT algebraic comparison between Dory's real-valued GDP Householder-WY (`n_h` reflections) and the peer's **complex $(\omega, \gamma)$ Associative Householder-WY** (`4.png`) + `fp_loss` + `1.732x` outlier bound! Can any concrete piece be folded into Dory 2.0 4B Stage-1B OR a next-gen `CrystalSpec` / `HoloSphere` / `Weft` architecture?
   - **Classical Horology / Escapement (`LPI-01`) + EIM-1 Timed Dot-Register (`LPI-335`) + `2.jpeg` Escapement / Pulsed-NMR Law:** Strip the physics/horology labels to exact differential/discrete operators — what exact mathematical condition makes sparse timed pulses (`90.04%` zero `relu^2` activations in Dory, or EIM-1 dot-register bursts!) drive a resonant complex $(\omega, \gamma)$ state without losing phase information?
   - **Our `HoloSphere` / `SiliQuant` / `P538` Cayley-Unitary / `Caelis` / `Bayt al-Ḥikma` pillars:** Honest novelty check (`N0`/`N1`/`N2`), what overlaps vs what is genuinely new, and falsifiable Stage-1 kill gates (`KG-341-*`)!
3. Also update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` cleanly with a concise entry for `LPI-341` (`zenodo/18109461` + `arxiv/2610.39302v1` + `silc.png`/`1..4`).

## Deliverables & Receipt
- Write full excavation report to: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/PEER_LPI341_ZENODO_ARXIV_EXCAVATION.md`
- Write compact receipt (`<= 45L`) to: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/PEER_LPI341_EXCAVATION_RECEIPT.md`
- Save link DAG to: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_silc_lpi341/LINK_DAG.json`
