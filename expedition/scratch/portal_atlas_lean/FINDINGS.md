# FINDINGS — facebookresearch/atlas-lean (worker: vibe/mistral-5-0-nano)

## Totals & velocity
- Open PRs: 23,447 (5,227 drafts; 4,211 created in last 48h ≈ 2,100/day; only 3 open >30d). Closed sample: 300 (101 merged, 199 closed-unmerged). Branches scanned: 3,000. Authors: 42 (+1 bot: dependabot).
- Top contributors: CharlesArnal 10,064 PRs (16 merged), akiezun 5,896 (78 merged — top merger), neelsomani 2,682, toskua 1,920, Paul-Antoine-Bonin 1,089.
- Structure: "graph of Mathematics, formalized"; root dirs library/ (MathlibExt/, WantedExt/, CSLibExt/, PhyslibExt/ per PR paths), graph/, autoform/, verified-software/; lean-toolchain + lakefile.toml present (exact Lean version not fetched).

## Domain breakdown (open + merged sample)
algebra 7,635 · graph_theory 6,562 · logic_computability 5,019 · other 3,963 · analysis 3,323 · optimization 2,489 · biology_medicine 2,445 · number_theory 1,759 · combinatorics 1,159 · lattice_geometry 583 · erdos 24 · bell_numbers 5 (full 21-domain table in CATALOGUE.md §2).

## Top theorem deep dives (deep_dive/, 20 PRs)
1. #40921 Erdős–Faber–Lovász for large n — 100 files, +37,930 (akiezun; Kang–Kelly–Kühn–Methuku–Osthus, Rödl nibble)
2. #54164 Erdős Problem 477 proved with f = X^256 (+4,162); #58493 Prob 180; #58449 Erdős–Rado; #55277 Prob 791 Mrose; #52257 Prob 278; #50053 Erdős–Gyárfás
3. #50503 Leech vs 3×E8 primitive shell differences, ratio bounds 658767/659008 to 15447/15424
4. #42391 two inverse transforms for ordinary Bell polynomials; #31320 Touchard congruence (odd perfect numbers); #51014 Sylvester five-prime bound
5. #44354 5-dim kissing number = 40 recorded as open conjecture; #44629 upper-bound exponent 0.39661
6. #58361 Delsarte asymptotics of smallest Krawtchouk root; #43948 quantum MacWilliams; #58367 quantum Gilbert–Varshamov
7. #52240 Schur complements preserve effective resistances; #58011 radial Coulomb operator; #48362 Steklov level maximization

## Anti-duplicate overlap sweep (overlaps_and_alerts.json; 23,447 open + 300 closed + 3,000 branches + 20 deep_dive)
- Erdős: 480 mentions, 68 distinct numbers; target set {1082,628,151,243,273,361,686,1056,311,642} → 0 hits, NO duplicates. Genuine problem refs incl. 119, 180, 278, 477, 791, 1051, 1080 (erdosproblems.com/1080); 198 (×60) is Annals-volume citation noise, plus year/noise ints.
- Keyword hits: lie 475, bernoulli 253, p-adic/supercongruence 239, weierstrass 111, gauge 86, bell 72, hankel 49, jacobson 46, stirling 43, lattice_gaussian 30, kerr 13, cerny 9, ecdlp 3, H4 2, faulhaber 1, fejer_riesz 1. Zero hits: OEIS 54767, Fuss-Catalan, 600-cell, 4-design, trifference, ISP.

## SOP-19 Turn-0 interposition (sop19_interpose.json) — 2/7 pillars hit
- Moissanite-Labs optimization_quantization (siliquant/weft), score 3: convex_covering_packing ("covering"+"lattice": additive complements, Leech/E8 shells), asymptotic_crossover_finite_regime.
- Foundation-0 pure_math_formal (math0/quotient-lp-bounds/point-charges/incentre-lattices), score 2: spectral_inertia_duality ("schur complement", PR #52240), asymptotic_complexity_constructivity.
- RAG EXACT_OPERATOR_VERIFIED: Track S211 hypersphere-tensors-torus Pure-Init Lean 4.36.0; Track S90 heritage exact operators; Foundation-0/ramanujan; Moissanite-Labs/holosphere; Track S149 cave-expedition. No hits: architecture_silicon, bio_connectome, historical_heritage, physical_engineering, verification_swarm.

## Staged opportunities (no PRs opened, nothing pushed)
- Schur-complement resistance operator (#52240) ↔ quotient-lp-bounds Farkas peeling (Track S204) — exact-operator transfer audit.
- Lattice shell-difference ratios (#50503) ↔ siliquant lattice-quantization codebooks; Bell inverse transforms (#42391) ↔ umbral/quantization pipelines; kissing/spherical-code bounds (#44354/#44629) ↔ BlockH4/H4 work.
- akiezun's bulk MathlibExt duplicate-deletion pipeline as a verification_swarm template.

## SHA-256
CATALOGUE.md: ca86e2952b4e2a721a020db143e8cd34ce3fcaf7820b19ff566912ff37ae9bef · overlaps_and_alerts.json: 75b736aa573246a293a8e359af1b1b59149eaf66dab157319ef00c746897fb59
