# Brief: PI Insight Cave-Expedition (`SOP-12` Auto-Dispatch) — `Bayt al-Ḥikma` + `TokenPage` + `NullModem` Linguistic/Conceptual Token Grouping for `Qwen4-35B-A3B`'s `38.15 GiB` PLE Table

## PI Insight
*"our linguistic analyses, for example in bayt-al-hikma and tokenpage and nullmodem, can help group tokens more efficiently. ie. we have systems to linguistically/conceptually group tokens through our bayt-al-hikma cross-language analyses"*

## Hard Guardrails (`SOP-12`, `Law 2`, `Law 2b`, `Law 3`, `Law 4`, `Law 5`, `SOP-16`, `H4`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`.
- **HARD `H4` ZERO-CLAUDE RULE:** Zero Claude anywhere!
- **STRICT `WEIGHTS=0` LOCALLY (ONLY fetch `Qwen/Qwen4-35B-A3B` lightweight tokenizer JSON metadata if needed — NEVER download `.safetensors`/`.bin`/`.gguf` weights!), CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO bare `assert`s, `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`).**
- **STRICT ZERO-PEEKING SELECTION:** Select hyperparams ONLY on primary seeds (`0..4`), evaluate ONCE on held-out blind (`10..14`) and fresh blind (`20..24`). Include an **adversarial unclustered random-embedding kill-gate** so we NEVER assume conceptual clustering works without proving when it wins vs when it ties!
- **SOP-12 Disk Capture:** Append preregistered card `EXP-SILIQWEN4-LINGUISTIC-PLE` to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and log Preregistration Amendment + SHA-256 in `$HOME/Projects/expedition/verification/AUDIT_LOG.md`!

## Exact Research & Experimental Plan
1. **Audit Our Own 3 Repos FIRST (`OWN_TERMS_FIRST`, `SOP-16` — ZERO Guessing!):**
   - Locate and inspect our actual **`bayt-al-hikma`**, **`tokenpage`**, and **`nullmodem`** repos across `$HOME/Projects/` and GitHub (`Foundation-0`, `Moissanite-Labs`, `ahrazzle` — bounded `<=120L` slices, check license, exact algorithms, clustering/root-mapping/paging/residual-coding operators!).
   - Extract the EXACT reusable mathematical/systems operators from each of the 3 repos:
     - `bayt-al-hikma`: cross-lingual / root-concept / script / cognate / morphological grouping structures!
     - `tokenpage`: virtual memory / page-aligned token-table layout, working-set page locality, hot/cold tiering, page-fault reduction!
     - `nullmodem`: structural delta/residual/entropy coding / codebook packing!

2. **LIVE Analysis on `Qwen/Qwen4-35B-A3B`'s REAL Tokenizer Vocabulary (`WEIGHTS=0`!):**
   - Inspect `Qwen/Qwen4-35B-A3B`'s real `tokenizer.json` / `vocab.json` (save under `$HOME/Projects/expedition/scratch/qwen4_meta/`, ZERO weights!) — remember `audit-check` skips raw HF `tokenizer.json` (`CYA-GAP-01/06`), NEVER inline raw vocab dumps in reports!
   - Partition ALL real `Qwen4` tokens (`~151K–248K` vocab — verify exact `vocab_size`!) by:
     - Exact Unicode script / domain family (English/Latin prose, Python/C/JS code identifiers & operators, Math/LaTeX/digits, Arabic/Semitic roots & stems, CJK, Cyrillic/Devanagari/European, Byte-fallback / special tokens).
     - Morphological/prefix-stem/root cluster cardinality (exact cluster counts & distribution).
   - Measure **REAL `TokenPage` Page Locality (`4 KiB` / `64 KiB` pages touched per 512-token document!)** across 4 realistic test domains (English prose, Python/Rust code, Math/Formal proof, Arabic/Multilingual cross-lingual text) comparing:
     - **(L0) Native BPE-ID Order**
     - **(L1) Pure Zipf Frequency Order**
     - **(L2) `Bayt al-Ḥikma` + `TokenPage` Script/Morphological/Concept-Clustered + Intra-Cluster Frequency Order**!
     - Prove exact **working-set page-count reduction (`×`)** and **dramatic RAM/SSD-paging / L3-cache locality gain**!

3. **Live `$0` CPU Controlled Compression Benchmark (`scratch/probe_qwen4_linguistic_ple.py`, `15` seeds `0..4 → 10..14 & 20..24` blind):**
   Compare **5 PLE Storage/Compression Architectures** across **Regime A (Realistic Clustered/Morphological-Manifold PLE — even when globally HIGH-RANK across 40 layers!)** AND **Regime B (Adversarial Unclustered Isotropic Random PLE — honest kill gate!)**:
   - **(G0) Flat BPE-ID Uniform Quantization (`INT8` / `4-bit ℤ¹`)**
   - **(G1) Pure Zipf Frequency-Tiered (`no conceptual grouping`)**
   - **(G2) Global Cross-Layer SVD Low-Rank** *(show how global SVD struggles when cross-layer rank is high, whereas local concept-cluster centroids STILL crush!)*
   - **(G3) `Bayt al-Ḥikma` Concept/Root Centroid `C[g]` + `NullModem`/`D₄`-Lattice Residual `δ[t]` (`E[t] = C[g] + Q_D4(δ[t])`) + `TokenPage` Contiguous Page Packing**!
   - **(G4) Full Fusion (`G3` + `GL(d)` Gauge Whitening + `<180 MB` On-GPU Hot-Concept/Hot-Vocab Cache)!**
   - Measure: total RAM/Disk footprint (`GiB` vs `38.15 GiB` BF16), `wMSE` / cosine error at iso-bytes (`2.0 bpw` & `1.5 bpw`), pages touched per doc, and exact Brev `sm_120` 60-second live diagnostic (`real intra-cluster vs inter-cluster cosine similarity` on actual `Qwen4` PLE weights so we verify Regime A vs Regime B directly on real silicon before packing!).

4. **Deliverables & Hygiene Gate:**
   - Script: `$HOME/Projects/expedition/scratch/probe_qwen4_linguistic_ple.py` (`3x -I` bit-exact, `0` bare `assert`s, `15` seeds).
   - Report: `$HOME/Projects/expedition/scratch/QWEN4_LINGUISTIC_TOKENPAGE_PLE.md` (with exact repo audit of `bayt-al-hikma`/`tokenpage`/`nullmodem`, real `Qwen4` vocab script/cluster anatomy, `TokenPage` page-locality speedup, `G0..G4` Regime A/B blind verdicts, and exact `.slqw v4` integration spec for `B2 Pro`!).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/QWEN4_LINGUISTIC_TOKENPAGE_PLE.md --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths, `PYCACHE=0`).
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report/script paths, SHA-256s, real `Qwen4` vocab/`TokenPage` page-cut numbers, and `G0..G4` blind verdicts, then call `swarm_wait`.
