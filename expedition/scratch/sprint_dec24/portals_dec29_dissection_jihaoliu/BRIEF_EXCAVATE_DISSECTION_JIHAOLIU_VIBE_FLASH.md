# Worker Brief — Lossless T⁰ Excavation, SOP-27 Why-Peel & Convergence Weaving (`LPI-423`: `dtq1997/polygon-dissection` + `jihaoliu.org/2612.0205`)

**Environment & Hygiene Rules (STRICT):**
- CPU / network only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`. **ZERO GPU use, ZERO Lean builds.**
- Disk headroom on `/home` is tight (~26 GB free): DO NOT clone large binary repos without checking size first (`gh api repos/dtq1997/polygon-dissection --jq .size`). If size <= 50 MB, you may fetch files via `gh api` or shallow-clone and inspect; delete any temporary clone after capturing raw text/source into `raw/`!
- Save all raw T⁰ captures in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_dissection_jihaoliu/raw/`.
- Apply Laws 1–5 + SOP-9, SOP-10, SOP-12, SOP-16, SOP-18, SOP-19, SOP-22b, SOP-25, SOP-27 (T1–T4 false-bedrock sieve).

---

## Target Portals (User Breakthrough Wave — 2026-12-29 12:37Z)
1. **`https://github.com/dtq1997/polygon-dissection`**
   - Capture repo metadata, README, full file tree, non-`main` branches (`SOP-9`), open & closed PRs (`SOP-9`), open & closed issues, key source/Lean/math/code files, and exact quantitative results / theorems / algorithms / Lean claims!
   - **`SOP-10` Author-Graph Scan:** Enumerate ALL public repos (`isPrivate==false`) of GitHub user `dtq1997` for adjacent portals, formalizations, tools, or datasets.
2. **`https://jihaoliu.org/abs/2612.0205/`** & **`https://jihaoliu.org/pdf/2612.0205.pdf`**
   - Capture the full HTML abstract page AND download the full PDF (`2612.0205.pdf`) into `raw/`.
   - Extract the **COMPLETE** lossless text of `2612.0205.pdf` (using `pdftotext` or `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `pypdf`/`fitz`/`pdfplumber`) so EVERY theorem, corollary, conjecture resolved, numerical constant, proof mechanism, and dependency is read verbatim (zero skimming!).
   - **`SOP-10` / `SOP-18` Outbound-Link & Author Scan:** Inspect `https://jihaoliu.org/` (and any companion code/Lean/repo links inside `2612.0205.pdf` or `abs/2612.0205/`) for sibling 2026 breakthroughs or Lean formalizations!

---

## Required Analysis Stages

### Stage 1 — Lossless T⁰ Synthesis
- For `dtq1997/polygon-dissection`: exact problem solved (e.g., Wallace–Bolyai–Gerwien / Hilbert 3rd / Dehn / Hinged / Minimum-piece / Equitable / Lean proof / algorithm — report ONLY what is verbatim in the repo!), exact theorem statements or piece counts, languages/verifiers used, branches/PRs/issues, and `dtq1997` portfolio highlights.
- For `jihaoliu.org/2612.0205`: exact title, authors, date, main theorems (verbatim statements & exact constants), proof architecture (what key lemma/obstruction/bound breaks through the prior wall?), whether any Lean/formalization or companion repo exists, and sibling links on `jihaoliu.org`.

### Stage 2 — Law-5 Stage A→B Bare-Operator Distillation & SOP-19 Interposition
- Strip ALL domain labels (`Stage A`) down to raw mathematical/computational operators (`Stage B`): e.g., piecewise-isometric decompositions, valuation/invariant obstructions, polyhedral/fan/toric/birational invariants, boundedness/ACC/LCT operators, partition/covering/packing maps, etc.
- Run canonical SOP-19 interposition for each portal AND their combined bare operators:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "..." --text "..." --json`
  across all 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma` SOP-16).
- Classify EVERY hit strictly as **`EXACT-OPERATOR TRANSFER`**, **`PARTIAL/STRUCTURAL`**, or **`VOCABULARY-ONLY (REJECTED)`** (zero Law-5 smuggling!).

### Stage 3 — Convergence Weaving (`SOP-22b` Braiding)
Weave the distilled bare operators of `LPI-423` (`polygon-dissection` + `jihaoliu 2612.0205`) against:
1. Today's sibling wave **`LPI-422`** (`constantterm/gln` 18.2M-line Lean library, `helenristov/pnp-lab` structural recognition & model repair, `arXiv:0808.2669v1` CTC fixed-point resolvent $R_z = z(I-(1-z)M)^{-1}$)
2. **`LPI-421`** (Equilibrium-derivative laws / `CLOCK_WALL` obstruction & sharp floors)
3. **`math0` / `incentre-lattices` / `point-charges` / `quotient-lp` / `Bayt al-Ḥikma`** (SOP-16 geometric constructions/dissections — ONLY if an exact operator matches!)
4. **`HoloSphere` / `SiliQuant` / `Weft` / `Aletheia`** (partition/tiling/quantization/formal-verification operators)
For EVERY proposed braid (`A × B`), specify the exact typed map/invariant, the falsifiable kill gate, and explicitly reject any superficial analogy!

### Stage 4 — Mandatory SOP-25 × SOP-27 Recursive "Why?" Peeling + T1–T4 False-Bedrock Sieve
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_dissection_jihaoliu/SOP27_WHY_PEEL_LPI423_DISSECTION_JIHAOLIU.md` applying Future-Back Inversion + Recursive "Why?" peeling + the T1–T4 false-bedrock sieve to BOTH portals:
- **Why** did these two results succeed where prior approaches hit a wall? What hidden basis/parametrization/invariant assumption was dropped or inverted?
- Peel each breakthrough layer-by-layer (T1 prototype/bug/naming, T2 representation/basis swap, T3 dual/quotient/inversion flip, T4 certified mathematical bedrock or explicit open boundary).
- Check Law-2/3/4 honesty: what is proved vs conjectured vs empirical vs open? What exact falsifiable test or independent verification check should we run first?

### Stage 5 — Top 3 Highest-EV Frontier Strikes + SOP-12 Registration (`LPI-423`)
1. Design the **Top 3 highest-EV next strikes** with exact model routing (strict stack: `claude-opus-5-6` pure math/Lean, `gpt-6.3-astra` numerical/algorithmic/ML, `mistral-5-0-flash` verification/packaging), exact executable experiment/proof goal, and explicit falsifiable Stage-1 kill gates.
2. Perform full **SOP-12 registration** (`LPI-423`):
   - Append to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl`
   - Append to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (`ALIVE`)
   - Append to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`
   - Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` strictly maintaining the **`<= 25` open WIP cap** (archive/close a stale/superseded row 1-for-1 if adding `LPI-423` would exceed 25!)
   - Append SHA-256 preregistration receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`

---

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_dissection_jihaoliu/PORTALS_LPI423_DISSECTION_JIHAOLIU_REPORT.md` starting on Line 1 with:
   `# VERDICT: LPI423_EXCAVATED_PEELED_AND_WOVEN`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_dissection_jihaoliu/SOP27_WHY_PEEL_LPI423_DISSECTION_JIHAOLIU.md`
3. Full raw captures & extracted PDF text under `raw/`, plus clean SOP-12 registration receipt (`<= 25` WIP verified, `0` `__pycache__`).
