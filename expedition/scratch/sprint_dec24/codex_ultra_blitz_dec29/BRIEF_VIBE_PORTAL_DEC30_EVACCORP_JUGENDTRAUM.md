# Lossless T⁰ Portal Harvest, Author-Graph (`evaccorp`), SOP-9/10/12/18/19 Interposition & Delta Check: `arXiv:2612.39689v1`, `evaccorp/spinor_loop_transformer`, `evaccorp/HexODE`, & `scholze/Jugendtraum.pdf`

You are running Mistral 5 Flash (strictly CPU-only, `CUDA_VISIBLE_DEVICES=""`, zero GPU, zero Lean).
Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/portal_dec30_evaccorp_jugendtraum`

## Targets (4 Portals from PI)
1. `https://arxiv.org/html/2612.39689v1` (also check abstract/PDF fallback `https://arxiv.org/abs/2612.39689` / `https://arxiv.org/pdf/2612.39689` if HTML fails or is truncated — save verbatim raw text & compute SHA-256!)
2. `https://github.com/evaccorp/spinor_loop_transformer` (specifically `spinor_loop_transformer.pdf` + ALL code/docs/branches/open PRs per SOP-9!)
3. `https://github.com/evaccorp/HexODE` (full repo + ALL branches/open PRs per SOP-9, AND delta-check against any prior local harvest in `$HOME/Projects/expedition/`!)
4. `https://people.mpim-bonn.mpg.de/scholze/Jugendtraum.pdf` (download fresh, compute SHA-256, compare against our recorded SHA-256 `6d7e95abfee8d1224ce0c8243555dfe02827fadfaea371e49f58841913e226a0` — report whether IDENTICAL or UPDATED with exact diff/page changes!)

## Mandatory SOP Checklist (DO NOT SKIM — `K-11` / `LPI-346` Lossless Coverage!)
1. **Raw T⁰ Download & Lossless Harvest (`SOP-26` / `LPI-346`):**
   - Save EVERY raw fetched artifact under `raw/` (`2612.39689v1.html` / `.txt`, `spinor_loop_transformer.pdf` + extracted full text `pdftotext` / `pypdf`, `Jugendtraum.pdf` + extracted text, cloned or API-fetched full tree of `evaccorp/spinor_loop_transformer` and `evaccorp/HexODE`).
   - Run `$HOME/Projects/expedition/scripts/lossless_coverage_gate.py harvest` (check `--help` first for exact flags!) to register T⁰ raw provenance for all 4 portals!
   - NEVER summarize from abstracts/titles alone: extract ALL theorems, equations, architectures, hyperparameters, benchmarks, exact operators, failure modes, and citations verbatim from full text!
2. **Full-Branch, Open-PR & Author-Graph Excavation (`SOP-9`, `SOP-10`, `SOP-18`):**
   - Enumerate ALL non-`main` branches and open/closed PRs on `evaccorp/spinor_loop_transformer` and `evaccorp/HexODE` via `gh api`.
   - Enumerate ALL public repos of GitHub user/org `evaccorp` (`isPrivate==false`, `gh api users/evaccorp/repos` / `orgs/evaccorp/repos` — try both!) + their branches, stars, descriptions, and outbound links (depth 1→2 DAG saved to `outbound_links_dag.json`, cycle-safe, public-only, 0 CAPTCHA bypass).
   - Check if `spinor_loop_transformer` or `HexODE` links to any Hugging Face models/datasets/spaces, papers, or companion repos!
3. **Prior-Ingestion Delta Check (`HexODE` & `Jugendtraum.pdf`):**
   - Search `$HOME/Projects/expedition/` (`cartography/`, `scratch/`, `verification/`) for prior records of `HexODE`, `evaccorp`, and `Jugendtraum.pdf`.
   - Explicitly report:
     * Was `HexODE` already ingested? What commit/branch/files exist locally vs live on GitHub right now?
     * Does live `Jugendtraum.pdf` match SHA-256 `6d7e95abfee8d1224ce0c8243555dfe02827fadfaea371e49f58841913e226a0` byte-for-byte, OR did Scholze upload an updated revision (and if updated, what changed)?
     * Check whether `2612.39689v1` is pure math, physics, or ML/inference (CRITICAL for `H4` routing — clearly tag `DOMAIN_CLASS: ML_NO_CLAUDE` vs `DOMAIN_CLASS: PURE_MATH_PHYSICS_H4_CLEAN`!).
4. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `SOP-16`):**
   - Strip domain vocabulary (`Stage A → Stage B`) to raw bare operators for each of the 4 portals.
   - Run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<title>" --text "<bare_operator_summary>" --json`
     for EACH portal across all 7 pillars (`SiliQuant/Weft`, `HoloSphere/SiliKernels/HoloEmit/SiliSense`, `math0/quotient-lp/incentre/point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma` `SOP-16`), saving raw JSON outputs to `interpose_*.json`!
   - Especially inspect exact-operator convergence between:
     * `evaccorp/spinor_loop_transformer` & our **SpinorFlow AI ($S^2/S^3$ LLG+BAOAB) / Guided Capacity Expansion / `U7` contractive quaternion observer / `HoloSphere` / `Weft-Loom` (`#90`) / `SiliSense`**!
     * `evaccorp/HexODE` & our **discrete/hexagonal ODE integrators, `BAOAB`/symplectic/Kagome/hexagonal lattice flows, `SpinorFlow`, `SiliKernels`**!
     * `arXiv:2612.39689v1` & all 7 pillars!
     * `Jugendtraum.pdf` & **`constantterm/gln` / `jihaoliu 2612.0205` / absolute shtukas / `Foundation-0/math0` / `Bayt al-Ḥikma`**!
5. **SOP-12 / SOP-7 Living Ledger Registration (Zero-Drop, `<= 25` WIP Cap!):**
   - Record `LPI-427` in `$HOME/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (`ALIVE`).
   - Append a structured JSONL record to `$HOME/Projects/expedition/cartography/PI_INBOX.jsonl`.
   - Update `$HOME/Projects/expedition/cartography/frontier_portals.md` with exact SHA-256s, URLs, commit SHAs, branch/PR counts, author-graph repos, and bare operators.
   - Check `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` open WIP count (`<= 25`!) and add concrete falsifiable Stage-1 experiment proposals with explicit kill gates & `H4`-compliant peer routing (`gpt-6.3-astra` for ML/spinor/inference; `claude-opus-5-6` ONLY for strictly `H4`-clean pure math/physics).
   - Append a concise SHA-256 preregistration / portal-harvest record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
6. **Final Report (Structured & Lossless):**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/portal_dec30_evaccorp_jugendtraum/PORTAL_HARVEST_DEC30_REPORT.md` containing:
     * Exact top-line table: Portal, URL, Live SHA-256 / Commit SHA, Prior-Ingestion Status (NEW / UNCHANGED / UPDATED), `DOMAIN_CLASS` (`ML_NO_CLAUDE` vs `PURE_MATH_PHYSICS_H4_CLEAN`), Recommended Frontier Peer (`gpt-6.3-astra` vs `claude-opus-5-6`);
     * Full `evaccorp` author-graph table (all public repos, branches, open PRs);
     * Verbatim key equations, definitions, theorems, architectures, and benchmarks extracted from `2612.39689v1`, `spinor_loop_transformer.pdf` + repo, `HexODE`, and `Jugendtraum.pdf` (delta or key open doors);
     * Exact-operator (`Stage A → B`) cross-pollination table (`portal_ingest_interpose.py` hits + Law-5 typed maps & obstructions, zero smuggling);
     * Top 3 highest-+EV falsifiable Stage-1 experiments / why-peel strikes to immediately launch next!
