# PORTALS_DEC30_DIGEST — Batch LPI-432 (2026-12-30T21:15Z, read-only T0 harvest)

## Portal 1: `openevidence/chiasm` (NEW — no prior record)
- Zero-tuning unified SNP/indel/SV caller (C++20/OpenMP), MIT, 16★, 4 forks, 6 open issues. `main` @ `5ca5e4d4b9893d7d35c15bf77029a796ed56600b`, created 2026-12-16, pushed 2026-12-30T13:13Z.
- **SOP-9:** 0 non-`main` branches; PRs: 24 total (2 open, 22 closed). Open: #20 `fix(trio): ascertainment-consistent genome-wide parental prior and specific-ALT error model` (head `fix/issue-18-trio-joint-prior`, +2597/−134, 2 files, fixes #18 de-novo SNV mislabeling); #26 `fix(trio-joint): declare PASS/LowGQ/Paralog FILTER headers in VCF` (+90/−0).
- **Lossless:** full tarball `chiasm/chiasm_main.tar.gz` SHA-256 `3b1da90b38182457d50cb20292a3c9410da063e3cb735474ab4256ccb45be13b` (122 files, extracted at `chiasm/src_main/`); all 113 text files verbatim in `RAW_CHIASM.md` SHA-256 `be5ee41b19b60ec56331bd533fb5d1db1665482ab86f46fb25bc7b03d2a064d7`.
- **SOP-10:** 30 public repos under `openevidence`. Updated since `meridian` (2026-12-29T10:19Z): chiasm, parallax, solvus, scansion, stadia, panbiota (30★), orrery, septum. Core C++ suite: chiasm 16★, carina (de novo assembler) 2★, cladon (MSA/phylo) 3★, solvus 4★, stadia (aligner) 0★, vernier, weft; Python: panbiota 30★, meridian 32★, fissure 5★, meniscus 6★, nomos 6★. Plus 3 unrelated forks (django-rest-framework, openai-python, terraform modules).
- **SOP-18 outbound:** openevidence.com; NCBI GIAB v3.5/v4.2.1 benchmark BAM/VCF/bed URLs (ftp-trace.ncbi.nlm.nih.gov); UCSC hg38 chr20.fa.gz; GitHub user-attachments figure asset. No paper/preprint links.
- **Bare operators (Stage A→B):** SIMD/OpenMP word-level alignment DP; RLE/ordinal encodings; haplotype assembly/phasing; cavity-phase calling; SV graph traversal/placement; ascertainment-consistent Bayesian trio prior + Mendelian consistency; parameter-free statistical calling.

## Portal 2: `lukehutch/gr-qc` (NEW — no prior record)
- Six standalone papers: GR/QM/cosmology/particle theory arc with per-paper Lean 4 formalization + verification trees. TeX, 32★, 7 forks, 0 open issues. `main` @ `c49d9242af046267a0103ba405f46582332a1f7e`, created 2026-11-27, pushed 2026-12-30T00:51Z.
- **SOP-9:** 0 non-`main` branches; **0 PRs** (all states).
- **Lossless:** all 225 text blobs (44 .tex, 40 .lean, 8 .py, 17 .md, 34 .bib, 35 .json, etc.; 15.8 MB) verbatim in `RAW_GR_QC.md` SHA-256 `1bd0e4ca8329c349061cbd0404703f1c0544c8115d4288921c934074d661bd57`; binary artifacts (55 PDF, 28 PNG, 10 EPS, 7 PS, 5 JPG, 24 gz) indexed in `grqc/git_tree.json`.
- Papers: I spectral gradient mechanics (F=−ℏ∇ω, m_g=m_i, unitary BMV); II quaternionic Dirac; III vacuum-bandwidth → Einstein equations (√2 ℓ_P floor); IV Planck-to-Hubble (7 laws, radiative compute ceilings, H1 H0*=68.7505); V quaternionic–octonionic SM (17 species, N_g=3, 3 sterile Majorana ν, optional axion); VI octonionic reality (Glennie G_8 64-setting qutrit test, ≤4/27 in J_3(𝕆), conditional Born/MLR, uncomputability corollary).
- **SOP-10:** 126 public repos under `lukehutch`. Top: pikaparser 156★ (TeX), android-multitouch-controller 70★, gr-qc 32★, allpapers 31★ (paper-source skill), flutter_reactive_value 30★, serverx 21★, skills 20★, squirrelparser 13★; math/CS-relevant: derive (MoE for math/physics/CS), matharena, matmul-9-ov-4 (Lean).
- **SOP-18 outbound:** ~40 arXiv abs/src links (gr-qc/hep-th/quant-ph/astro-ph + 2501.01497 Hod, 2504.21626 Dobkowski reply, 1910.13920 Majorana, etc.); 2 Zenodo records (14502265, 1424276/1424266); PDG 2024; numerous personal-page PDFs; self-links to github.com/lukehutch/gr-qc.
- **Bare operators:** frequency-gradient force law; ℍ/biquaternionic Dirac–Maxwell; bandwidth axioms → Einstein; Planck floor √2 ℓ_P; horizon laws + Landauer radiative caps; ℍ₀⊂𝕆 internal 7D algebra; Glennie degree-8 qutrit obstruction (zero in ℝ/ℂ/ℍ); Lean 4 machine-checked proofs.

## Portal 3: arXiv:2612.39689v1 (ALREADY INGESTED as LPI-427 — re-verified)
- Zhou (U. Tokyo), Liu (Westlake), Suzuki (U. Tokyo/RIKEN AIP): "Gradient Descent is Optimal for Nonconvex Optimization when d≥7". Fresh HTML fetch **byte-IDENTICAL** to LPI-427 harvest: SHA-256 `6dcd4da878a37d4cb7fe37abde370d0beffc89040d43a4d775b3ea7472d193e6` (PDF `e423eb35…`, txt `379d5251…` unchanged). Full text in `RAW_2612_39689.md` SHA-256 `3f5ca2ff0b59b8eb5665da5a32739a2013e4a65cf9cf4fe304b72b4b67d3d718`.
- **No missed equations/theorems/links vs line 7187 entry:** entry already lists randomized first-order query lower bound, recursive time-partition leaf counting, candidate-query localization, scale normalization (Lemma 2), minimax threshold d≥7, Θ(1/β). Confirmed Theorem 1/7: 𝒞_{d,β}(ε,1,1) ≥ c_β ε^{−min{(d−1)/3,(1+β)/β}} for d≥7; Corollary 8 general (L,Δ); GD optimal from d=7 (β=1, exponent 2). Prior pairing was evaccorp/spinor_loop_transformer × HexODE × Scholze Jugendtraum — **the chiasm/gr-qc pairing is new to this batch**.
- **Why paired here (honest assessment):** no exact-operator link to chiasm (genomics) exists; gr-qc shares only the meta-pattern "exact-algebra obstruction + machine-checked formalization" (dimension threshold d≥7 vs Glennie G_8 associative-vs-octonionic obstruction). Pairing is batch-convenience, not operator convergence.

## SOP-19 Interposition (INTERPOSE_HITS.json SHA-256 `10f69f445ea8d89840be6ebd31aa1527a2443047bb34be009668842df77630b6`)
- arXiv: pillars_hit 2/7 — optimization_quantization (minimax_lp_chebyshev, score 1), pure_math_formal (asymptotic_complexity_constructivity, score 1).
- chiasm: 3/7 — bio_connectome (neural_belief_message_passing), historical_heritage (classical_exact_operators), physical_engineering (physical_mechanics_field), all score 1 — generic-primitive hits only, **no exact-operator convergence** with expedition pillars.
- gr-qc: 3/7 — pure_math_formal (formal_lean_certificate, **score 2, top hit**), architecture_silicon (hardware_memory_sparsity), physical_engineering (theoretical_field_manybody_physics).
- Cross-pollination: arXiv×gr-qc = shared formal-obstruction pattern (both H4 pure-math/physics); arXiv×chiasm and chiasm×gr-qc = none. No hits against orda-aska #101/#102/#104/#106, Moissanite-Labs kernels#103/weft-loom/holosphere, or aletheia/Bayt al-Hikma beyond generic primitives.

## Ledger State (read-only)
- Highest LPI ID in `PI_IDEAS_LEDGER.md`: **LPI-431**. This batch would be **LPI-432**.
- `EXPERIMENTATION_QUEUE.md` open WIP: **20 matching rows** (recount at row 160, 2026-12-30 20:30 UTC) ≤ 25 SOP-12 cap.

## Recommended next actions (steelman)
1. **gr-qc Paper VI Glennie G_8 qutrit protocol** — exact-operator convergence candidate with Foundation-0 algebra track; classify **H4 pure-math/physics** (octonionic obstruction, Lean-certified). Steelman: formalize G_8 identity checks in math0 style; cross-audit vs associative-algebra zero proofs.
2. **gr-qc Papers I–IV gravity arc** vs `Foundation-0/continuum` #101/#102/#104/#106 — **H4 physics**; steelman: benchmark frequency-gradient law F=−ℏ∇ω and √2 ℓ_P floor against continuum Kerr-Newman bounce targets; treat all gr-qc claims as unverified third-party until reproduced.
3. **arXiv 2612.39689** — already shipped to math0#500 (LPI-427 COMPLETED); no new action; keep paired-note correction in ledger.
4. **chiasm** — **ML/inference-adjacent bioinformatics (H4-boundary, not pure math)**; no expedition pillar convergence; recommend HOLD unless PI wants a bio track. Open PRs #20/#26 are upstream-fix oriented, not expedition-relevant.
