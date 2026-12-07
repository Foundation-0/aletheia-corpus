# Task: Stage M3a — Build Domain-Stripped Contrastive Operator Corpus for M3 (`aletheia-operator-fingerprint`)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero multi-GB weight loads, zero raw `/home/` paths, `WEIGHTS=0` in `expedition/`, do NOT modify shared ledgers yet.

## Speed Discipline (CRITICAL — finish in <300s)
Write batch Python scripts in `track-s254-aletheia-micromodels/m3_operator_fingerprint/` to mine our corpus in seconds instead of inspecting files turn-by-turn.

## Scientific Goal (`SOP-19` & `SOP-22` — Law-5 Exact Operator Embedding)
Standard embeddings & BM25 (`portal_ingest_interpose.py`) fail in TWO opposite directions:
1. **False Negatives (Lexical Wall):** Two domains use different nouns (e.g., "desert-ant absence head" vs "formal JSON abstention gate", or "medieval quadrature" vs "rank-1 minimax LP") for the **SAME mathematical operator**.
2. **False Positives (Law-5 Vocabulary Smuggling):** Two texts share flashy domain words ("resonance", "curvature", "entropy", "geometry", "quantum") while having **COMPLETELY DIFFERENT mathematical operators**.

## 1. Mine Real Operator-Bridge Positives + Hard Law-5 Smuggling Negatives
Write `track-s254-aletheia-micromodels/m3_operator_fingerprint/build_operator_corpus.py` (stdlib + sqlite3 only, `0` bare `assert`s, `3x -I` clean):
1. Inspect existing structured sources on disk:
   - `cartography/frontier_portals.md` (`346` portals with pillars, tags, transfer notes, obstructions)
   - `cartography/UNLOCK_FRONTIER.md` (forward unlocks / `OPERATOR_CARD_V1` / `LOCK × KEY` pairs, if present)
   - `tools/epistemic_rag.sqlite` (or wherever `portal_ingest_interpose.py` loads `epistemic_rag.sqlite` from — inspect `tools/portal_ingest_interpose.py` to find the exact path & schema!)
   - `verification/AUDIT_LOG.md` & `track-s95-aletheia-specialist-foundry/` (`CS-03` Law-5 smuggling datasets / `weaver` eval pairs!)
   - `Foundation-0/bayt-al-hikma` or local `bayt-al-hikma` / `publish/` historical-corpus interposition records if present locally.
2. Define a clean canonical taxonomy of **16 Domain-Free Mathematical Operator Primitives** (`OP01..OP16`, e.g., `OP01_MINIMAX_LP_DUALITY`, `OP02_COVERING_PACKING_CODEBOOK`, `OP03_GRAM_HSIC_SPECTRAL_WHITENING`, `OP04_SIGNED_CYCLE_TOPOLOGICAL_OBSTRUCTION`, `OP05_EXACT_Q_INTEGER_ORACLE`, `OP06_ABSTENTION_FAIL_CLOSED_GATE`, `OP07_GROUPWISE_QUANT_BITALLOC`, `OP08_SPARSE_HASH_PROJECTION`, `OP09_RING_PHASE_PATH_INTEGRATION`, `OP10_LOW_RANK_FACTORIZATION_ADAPTER`, `OP11_TRANSPORT_OT_COUPLING`, `OP12_CATEGORY_STRING_DIAGRAM_REWRITE`, `OP13_MUTATION_ADVERSARIAL_TOMOGRAPHY`, `OP14_CONTENT_ADDRESSED_MERKLE_LEDGER`, `OP15_RESOURCE_CONTENTION_GOVERNOR`, `OP16_FORMAL_PROOF_AXIOM_KERNEL`) — refine exact names based on the true dominant operators present in our `346` portals & `epistemic_rag.sqlite`!
3. Build a clean, **strictly cluster/portal-grouped** contrastive dataset (`train / val / test` = `65/15/20` with **ZERO portal/track overlap** between splits!) containing:
   - **Anchors** (real portal/track/paper descriptions & excerpts with their ground-truth `operator_class` + `domain_label`)
   - **Cross-Domain Positives `(A, B, label=1, pair_type="cross_domain_bridge")`**: same exact operator class, DIFFERENT domain vocabulary (low lexical Jaccard overlap!)
   - **Hard Law-5 Smuggling Negatives `(A, C, label=0, pair_type="hard_smuggling_neg")`**: HIGH surface vocabulary overlap (or real `CS-03` smuggling pairs from `s95`/`AUDIT_LOG.md`!), DIFFERENT mathematical operator!
   - **Easy Negatives `(A, D, label=0, pair_type="easy_neg")`**: different operator & different domain.
4. Benchmark the **BM25 / TF-IDF lexical null baseline** right inside the builder on held-out `test` pairs:
   - Verify explicitly that BM25/TF-IDF struggles to separate `cross_domain_bridge` positives from `hard_smuggling_neg` negatives (AUROC near/below `0.65` on hard pairs — proving genuine non-trivial Law-5 headroom for M3b!).
5. Export to `$HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint/data/operator_pairs.jsonl` + `track-s254-aletheia-micromodels/m3_operator_fingerprint/dataset_manifest.json`!

## 2. Verify Corpus & Anti-Leakage (`3x -I`)
- Write `track-s254-aletheia-micromodels/m3_operator_fingerprint/test_build_operator_corpus.py` (`0` bare `assert`s) testing:
  - Strict portal/source-ID disjointness across `train`/`val`/`test` (`R5` leakage guard)
  - Hard negative lexical overlap >= cross-domain positive lexical overlap (proving Law-5 anti-smuggling hardness!)
  - Deterministic bit-identical rebuild + zero raw `/home/` paths or secrets
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) — ALL PASS!

## 3. Required Final Receipt (`<= 18 lines`)
Write `scratch/M3A_OPERATOR_CORPUS_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
- Exact anchor count, total pairs (`cross_domain_bridge`, `hard_smuggling_neg`, `easy_neg`), operator classes covered, split counts (`train/val/test`, strictly disjoint).
- Lexical BM25/TF-IDF null baseline AUROC on held-out `test` (overall vs `cross_domain_bridge vs hard_smuggling_neg` hard slice!).
- `3x -I` test count & result + SHA-256s of `build_operator_corpus.py`, `dataset_manifest.json`, and `operator_pairs.jsonl`.
