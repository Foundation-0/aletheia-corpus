# FMM/Budnitz Harvest Receipt (SOP-9/10/18/19) — read-only, public only

## GitHub: heht24-cyber/fmm-oblique-records (29MB, local: t0_raw/fmm-oblique-records, .git removed)
- Branches: [main] only. Open PRs: #1 "Harden scheme JSON parsing in verify_all.py" (head: user's fork ahrazzle/fmm-oblique-records, branch fix/sparse-reader-validation; files: verify_all.py, test_load_scheme.py → t0_raw/pr_heads/pr1_*.py).
- Author graph: 25 public repos (siblings: hypergraph-ramsey-bounds, figure-identifiability, forest-slice, ...).
- Content: 58 independently verified characteristic-0 rank records (1,461 multiplications saved); 10 classic ≤16 in schemes_classic_le16/*.json.gz, 48 large in schemes_large/*.json.gz; 14 pure dyadic Z[1/2] records (valid over F3, F5, ... — NOT F2); CRT exact verifier verify_all.py; paper.tex; RESULTS_TABLE.md; results_summary.json.
- Key scheme files for Witt-carry mod-4 testing: schemes_classic_le16/9x11x11_m702_dyadic.json.gz (rank 702, Z[1/2], denom 256), 9x11x15_m949_dyadic, 11x11x16_m1224_dyadic; large dyadic e.g. schemes_large/9x17x30_m2648_dyadic.json.gz.

## GitHub: dronperminov/FastMatrixMultiplication (248MB, local curated t0_raw/fastmatrixmultiplication, 136MB/3340 files, .git removed, blobs ≥100KB pruned except small shapes)
- Branches: [master] only. Open PRs: #51 "Add rational (Q) 4x4x4 rank-48 scheme, complexity 569" (head: user's fork ahrazzle/FastMatrixMultiplication; file schemes/known/ahrazzle/4x4x4_m48_Q.json → t0_raw/pr_heads/4x4x4_m48_Q.json, z2:false).
- Author graph: ~100 public repos; sibling dronperminov/numerical-fast-matmul (tensor decompositions).
- Rings: ZT (ternary {-1,0,1}), Z, Q, and Z2 = binary field F2 (Scheme z2 flag, coefficients mod 2). Tools: lift_schemes.py + src/lifting/ternary_solver.py (CP-SAT Z2→ZT lifting), find_alternative_schemes.py, meta flip graph schemes/known/meta_flip_graph/*.m, jakobmoosbauer_flips/, serendipitous_product_builder.py.
- F2 assets: schemes/known/alpha_tensor/factorizations_f2.npz (per-shape F2 factorizations, keys "2,2,2.npy"...); CHANGELOG.md sections "Binary field rediscovery/improvement (Z2)" (e.g. 3x3x8: 55 mults, 7x7x8: 273).

## jacobbudnitz.com/mathematics (SOP-18; local: t0_raw/jacobbudnitz_mathematics.html/.txt, budnitz_links.json)
- 642 proof pages across 60+ subfields (Discrete geometry 115, Combinatorics on words 36, Algebraic combinatorics 30, Graph theory 20...); badges: 321 priority, 519 novel, 375 Lean-verified, kill count 50. Link DAG: 653 internal + 23 external links. Archive repo budnitzjacob-design/math-proofs-record/public-archive (157 Lean files, 187 manuscripts) → t0_raw/meta/budnitz_lean_files.txt, budnitz_manuscripts.txt.
- Solves fetched (HTML shells → /manuscripts/*.pdf → pdftotext in t0_raw/budnitz_pdfs/):
  - no-binary-proper-lifting-has-algebraic-degree-two: F2 Boolean rules on cyclic rings Z/nZ; every 2-power ≥ 4k obstructed; exact squared Walsh sums; filtration by powers of 1+X in F2[X]/(X^n−1).
  - one-sided-mod-two-canons: modulo-2 paving A·B = J_G in non-abelian F2[G]; complete dihedral characterization; chiral right-not-left motif.
  - partition-rank-compatibility: explicit 12-good pair refuting the 10-good test of partition matroid rank compatibility (EFX, fair division).
  - walsh-gq: valid formulas on finite Henkin extensions = modal logic S4.2; Lean-verified (fmp_S42) → t0_raw/budnitz_lean/walsh-gq-lean-audit.txt.
  - binary-correlation: rank-4 binary matroid basis odds ratio ≤ 9/8, sharp on S8 (over F2^4 vectors).
  - binary-cyclic-abelian: binary cyclic abelian-avoidance threshold A(2) = 5.
  - thresholds-for-a-modular-intersection-bound: Hegedűs conjecture holds iff ground set ≥ 2q−3 (prime power q); mod-4 residue thresholds.
  - substitution-output-moduli: one binary rule forces exact period-m modular counting; Lean-verified.
  - wildcard-residue-classes: binary universal partial cycles of order 16·2^k with prescribed wildcard residue classes mod 16.
  - Also: bidigit-primes (two 4001-digit primes, bi-digit product), c4-third (Maker–Breaker C4 bias 1/3), prime-passing-cycles, war-cycle-divisibility, blocked-gaps, psl5 (min derangement proportion 188/651 at q=2), strong-four-factors.
- Top why-peeling/verification candidates: no-binary-proper-lifting (F2 cyclic-ring obstructions ↔ our mod-p lifting), one-sided-mod-two-canons (F2[G] left/right asymmetry ↔ scheme symmetry), partition-rank-compatibility + binary-correlation (rank/matroid over F2).

## SOP-19 interpose → interpose_fmm_budnitz.json (schema aletheia.turn0_interpose.v1)
- pillars_hit 3/7: architecture_silicon (primitive fast_transform_fourier_hadamard via "walsh"), optimization_quantization (discrete_sign_pruning_mask via "ternary"), pure_math_formal (combinatorial_matroid_polytope via "matroid"); law5_guard: TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION.
- rag_available=true; top RAG matches (all EXACT_OPERATOR_VERIFIED): repo Foundation-0/ramanujan (ppr 4619/1e6), Track S84 K16 higher-order mesh, Track S122 Portal x/π spherical multipoles, Track S130 LoopCDStrang Lean 4.36 proofs, Track S87 universal higher-order atlas.
