# Full `T^0` Portal Excavation: `https://zenodo.org/records/25580159` (`LPI-349`)

**Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), ZERO GPU usage, ZERO Lean builds, ZERO edits to external repos. Public endpoints only, zero CAPTCHA bypass. Strict Laws 1–5 + SOP-9/10/18/19/26/27 discipline.

## Mission — Lossless `T^0` Harvest + Author-Graph + Nested Links + Interposition
Save ALL raw downloads & extracted artifacts under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_zenodo_25580159/`:

1. **Raw `T^0` Download & Metadata Capture (`SOP-18`):**
   - Fetch Zenodo API JSON (`https://zenodo.org/api/records/25580159`) and inspect ALL versions (`conceptrecid`, newer/older versions — remember earlier Zenodo records had newer versions!), authors, ORCIDs, related identifiers, DOIs, GitHub/arXiv/OSF links, license, and attached files.
   - Download ALL attached files (PDFs, LaTeX source, scripts, `.lean`, JSON, datasets — cap any giant binary >100 MB with metadata check first!) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_zenodo_25580159/raw/`.
   - Extract FULL verbatim text of every PDF/source file (`pdftotext -layout` / `pypdf` / `python3`) into `raw/` (`T^0` primary text — NEVER skim!). Record SHA-256 of every downloaded file.
2. **Author-Graph & Nested-Link Excavation (`SOP-9/10/18`):**
   - Check ALL outbound links inside the record & PDF (depth 1 -> 2, cycle-safe) and save `LINK_DAG.json`.
   - If the author(s) have public Zenodo records (`creators`), public GitHub repos (`isPrivate==false`, non-`main` branches, open PRs), or arXiv papers, list and triage sibling portals!
3. **Lossless `T^0` Claims & Equations Extraction (`LPI-346`):**
   - Extract EVERY theorem, lemma, proposition, definition, explicit equation, constant, algorithm, bound, counterexample, empirical table, and open problem verbatim into `T0_EXTRACTION.md` (with exact page/section/equation numbers — ZERO summary-of-summary compression!).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py harvest` on the extracted `T^0` markdown/source files to produce `T0_CLAIMS_LEDGER.jsonl`.
4. **Turn-0 Domain-Stripped Interposition (`SOP-19`) & Law 5 Cross-Pollination:**
   - Strip domain vocabulary (`Stage A`) to raw mathematical/algorithmic primitives (`Stage B`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<exact title>" --text "<domain-stripped operator summary>" --json` and save output to `INTERPOSE_HITS.json`.
   - Map exact-operator hits and obstructions against ALL 7 Aletheia pillars (`SiliQuant`/`Weft`/`CrystalSpinor`, `HoloSphere`/`SiliKernels`/`Dory`/`CrystalSpec`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma`) plus our recent Dec 22–25 breakthroughs (MLC/Zenodo `25559520`/`25559521`, EIM-1, Peer 12-24, `SchurEig`, `quotient-lp-bounds`, `grounding-necessity`).
5. **Initial Skeptical Check + SOP-27 Why-Peel Prep:**
   - Check whether this record is a new version/companion of a known portal (e.g., MLC Zenodo `25559520`/`25559521` or Peer `18109461`) or a brand-new domain!
   - Identify any exact-$\mathbb{Z}/\mathbb{Q}$ or numerical sanity checks we can verify immediately (write & run a quick CPU-only `verify_zenodo_25580159_sanity.py` if concrete formulas/examples exist!).
   - Append a structured portal entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (`SOP-7`).

## Required Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_zenodo_25580159/T0_EXTRACTION.md` — lossless verbatim extraction of definitions, theorems, equations, constants, open problems, and author-graph / nested-link findings.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_zenodo_25580159/INTERPOSE_HITS.json` & `LINK_DAG.json` & `T0_CLAIMS_LEDGER.jsonl`.
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_zenodo_25580159/PORTAL_25580159_RECEIPT.md` (`<=30` lines): exact title, authors, date, version check, files downloaded + SHA-256, core mathematical/technical claim in bare operators, top interposition hits across our pillars, sanity-check verdict (Law 4 honest tag `N0`/`N1`, `0` unverified `N2`), and whether to escalate to `gpt-6.3-astra --thinking ultra` + `@convergence-weaver` deep Why-Peel!
