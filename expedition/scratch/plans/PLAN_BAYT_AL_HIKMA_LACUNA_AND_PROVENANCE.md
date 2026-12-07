# Execution Plan: Lacuna Markup & Exact Coordinate Provenance Schema for Historical Scientific Manuscripts (`Bayt al-Ḥikma`)

> **Status:** Clean-room architectural transfer scoped with strict script-specific separation; ready for local deterministic schema/verifier pilot and distributed scholar/manuscript digitization expansion.  
> **Related Tracker:** Cross-linked with `Foundation-0/bayt-al-hikma#14` (Breakthrough Tracker).

---

## 1. Objective & Strict Methodological Boundary (Own-Terms-First)

Historical scientific manuscripts in Classical Arabic, Persian, and Syriac (astronomy, optics, algebra, geometry, mechanics, and medicine) suffer from physical damage — lacunae (missing characters/words due to ink fading, wormholes, or torn folios), scribal variants, marginal scholia, and inconsistent modern edition citations.

Recent open-source epigraphic and scientific curation tooling (notably Google DeepMind's Apache-2.0 `predictingthepast` / Aeneas–Ithaca 4-task epigraphic schema and the `[section, paragraph, sentence]` integer coordinate provenance design from scientific citation-checking pipelines) demonstrates clean **structural task decompositions** for damaged historical texts and verifiable provenance.

**Hard Structural Obstruction (Zero Weight Borrowing / Zero Lexical Smuggling):**
- Classical Greek and Latin epigraphic models (`predictingthepast` / Ithaca / Aeneas) are trained on left-to-right alphabetic inscriptions over narrow epigraphic context windows (`<= 768` chars) with Latin/Greek character vocabularies. **Their model weights, tokenizers, and epigraphic priors MUST NOT be reused or fine-tuned blindly for Classical Arabic / Persian / Syriac scientific manuscripts**, which have right-to-left (RTL) abjad morphology, optional diacritics (`tashkīl`), complex mathematical notation / abjad numerals, multi-folio logical dependency chains, and marginal commentary layers.
- What transfers cleanly — and **only** what transfers cleanly — is the **domain-agnostic formal schema**: (1) a 4-task lacuna & attribution benchmark specification, and (2) an exact integer coordinate provenance contract. Every linguistic, paleographic, and mathematical convention is modeled **strictly on the manuscripts' own terms**.

---

## 2. Clean-Room Technical Architecture

### 2.1 Four-Task Manuscript Restoration & Attribution Schema (Clean-Room)
Adapted structurally for Arabic/Persian/Syriac scientific codices (zero borrowed Greek/Latin weights):
1. **Task 1 — Bounded Lacuna Restoration (`lacuna_restore`):** Given a diplomatic transcription with explicit physical-damage spans (`<lacuna len_chars="k" uncertainty="±u" reason="tear|fade|stain"/>`), predict top-$K$ candidate restorations preserving exact consonantal skeleton (`rasm`) and mathematical/terminological consistency, outputting calibrated probabilities and explicit abstention when context is under-determined.
2. **Task 2 — Provenance Region & School Attribution (`origin_attr`):** Hierarchical classification of manuscript copying region / scientific school (e.g., Baghdad, Cordoba, Maragheh, Samarkand, Cairo, Damascus) with strict `unambiguously_attributed` vs `uncertain / insufficient_evidence` separation.
3. **Task 3 — Composition & Copy-Date Estimation (`chronology`):** Separate explicit prediction heads for **authorial composition date** vs **witness copy date** (preventing the classic conflation of treatise date with later scribal colophon date), evaluated via exact interval coverage and MAE in years.
4. **Task 4 — Parallel Witness & Intertextual Retrieval (`parallel_retrieval`):** Retrieve exact parallel passages, commentaries (`sharḥ`), and verbatim mathematical proofs across catalogued witnesses using exact `[witness_id, folio_side, line, span]` coordinates.

### 2.2 Exact Coordinate Provenance Contract (`[witness, section, folio/paragraph, line/sentence]`)
- **Zero Quote Fabrication:** Every claim, translation, mathematical transcription, or editorial conjecture binds to an immutable UTF-8 NFC/diplomatic witness digest (`SHA-256`) and exact integer coordinates `(witness_id, section_idx, paragraph_or_folio_idx, sentence_or_line_idx)` plus optional character span `[start, end)`.
- **Explicit Attribution Classes:** Distinguish `diplomatic_reading` (directly attested in witness ink), `editorial_conjecture` (modern or medieval emendation), `lacuna_hypothesis` (model or scholar fill), and `general_context` (non-evidentiary historical background).
- **Unicode & RTL Hygiene:** Fail-closed normalization guards preventing bidirectional control-character spoofing (`Cf`, hidden joiners, mixed-script confusables) while preserving legitimate Arabic `ZWJ`/`ZWNJ` orthographic boundaries (critical for Persian and Arabic mathematical notation!) via an explicit allowlist.

---

## 3. Execution Plan: Local Pilot vs. Distributed Team Handoff

### Track A — Locally Piloted (Core Maintainers)

1. **A1. Formal Schema & Deterministic Coordinate Verifier (`Foundation-0/bayt-al-hikma`):**
   - Author the JSON Schema + pure-stdlib Python verifier (`provenance_verify.py`) enforcing:
     - Exact `SHA-256` binding to diplomatic source files,
     - Valid integer `[section, paragraph, sentence]` / `[folio, line]` bounds,
     - Strict RTL/Unicode safety (allowing authentic Arabic/Persian `ZWNJ` while blocking stealth invisible controls and spoofing),
     - Zero silent fallback to whole-document matching.
   - Verify with `3×` isolated Python (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` bare `assert`s, and adversarial negative controls (corrupted coordinates, altered diacritics, fake lacuna lengths, RTL bidi-override injections).
2. **A2. Small Open-Corpus Pilot (`50–100` Public-Domain / CC-Licensed Passages):**
   - Construct a fully transparent, version-pinned pilot benchmark from open public-domain / CC-licensed Arabic scientific heritage texts (strictly witness-disjoint train/val/test splits — never splitting sentences from the same folio across train and test!).
   - Run deterministic baseline evaluators (exact `rasm` / n-gram / BM25 parallel retrieval + exact programmatic character/word error rate and interval calibration; zero LLM-as-judge).
3. **A3. Exact-Operator Mathematical Cross-Check Hook:**
   - For mathematical/astronomical treatises containing numerical tables (`zīj` sexagesimal entries) or geometric constructions, pair textual coordinate provenance with exact rational (`fractions.Fraction` / base-60 integer) checkers so scribal numeral corruptions are flagged mechanically alongside paleographic lacunae.

### Track B — Team-Executable Elsewhere (Start Directly From This Issue!)

Historians of science, philologists, paleographers, and ML/NLP engineers worldwide can contribute directly via PRs and datasets without any dependency on local compute:

1. **B1. Open Manuscript Digitization & Diplomatic Transcription Corpus (Arabic, Persian, Syriac):**
   - **Target:** Curate openly licensed (`CC0` / `CC-BY` / Public Domain) diplomatic transcriptions of scientific manuscripts (e.g., digitized collections from QDL, Gallica, Leipzig, Berlin, Süleymaniye open metadata, OpenITI public-domain scientific subsets) encoded directly into the `[witness, folio, line]` + `<lacuna/>` JSONL schema.
   - **Strict Provenance Rule:** Every record must include license metadata, shelfmark/catalog URI, diplomatic-vs-normalized layer separation, and `SHA256SUMS`.
2. **B2. Scholar Annotation & Inter-Annotator Calibration Study:**
   - **Target:** Establish a gold-standard multi-scholar validation set (`>= 500` masked/damaged spans across astronomy, optics, algebra, and medicine) distinguishing genuine physical lacunae from scribal variants, measuring human inter-annotator agreement (`CER`, top-5 restoration recall, and abstention rates) as an honest empirical ceiling.
3. **B3. Native Script-Specific Model Training & Evaluation (Zero Roman/Greek Weight Reuse):**
   - **Target:** Train and evaluate clean-room Arabic/Persian/Syriac character + `rasm` + subword restoration models from scratch (or strictly from openly licensed native Arabic/multilingual foundations with explicit contamination audits against evaluation texts), scored strictly by deterministic programmatic metrics (character/rasm accuracy, top-K recall, calibration ECE, chronological MAE, and parallel-passage MRR).
4. **B4. Sexagesimal (`Zīj`) & Geometric Diagram Verification Modules:**
   - **Target:** Extend the exact-arithmetic verification hook to automatically verify Ptolemaic/Islamic trigonometric and planetary tables (`sin`, `tan`, shadow tables, mean motions) in exact base-60 arithmetic, using mathematical consistency as a lossless constraint for damaged numerical cells.

---

## 4. Acceptance Criteria & Verification Gates

1. **Own-Terms-First Compliance:** Zero reuse of Greek/Latin epigraphic weights; explicit separation of diplomatic ink reading, normalized text, `rasm` skeleton, and editorial conjecture.
2. **Strict Witness-Level Disjointness:** Automated tests must verify zero overlap of `(witness_id, treatise_folio)` between training, validation, and held-out test splits.
3. **Programmatic Non-Autorater Evaluation:** All four tasks scored exclusively by deterministic code (exact coordinate resolution, CER/rasm-CER, top-$K$ recall, calibration ECE, year-interval MAE, MRR) with active negative controls (random-span null, shuffled-chronology null, corrupted-coordinate reject).
4. **License & Hygiene Integrity:** Every ingested text must verify open redistribution rights (`CC0`/`CC-BY`/Public Domain) and pass isolated `3× -I` unit tests and safety/Unicode-hygiene scans.

---

## 5. Prior Art & Attribution

- Epigraphic restoration task decomposition (`4`-task restoration, attribution, dating, parallel retrieval): Assael et al. (2022, *Nature*, Ithaca); Sommerschield et al. (Aeneas / `google-deepmind/predictingthepast`, `Apache-2.0`).
- Integer coordinate citation provenance & attribution taxonomy: Google DeepMind 2026 citation-checking technical whitepaper (`[section, paragraph, sentence]` coordinates, `unambiguously_attributed` vs `general_context`).
- Open Arabic textual heritage infrastructure: OpenITI (`CC-BY` / open textual corpus conventions), TEI-XML diplomatic manuscript encoding standards.
- **Novelty Scope:** Clean-room schema transfer and exact-arithmetic + coordinate-provenance engineering for Classical Arabic/Persian/Syriac scientific manuscripts; strict domain/script separation with zero unproven claims.
