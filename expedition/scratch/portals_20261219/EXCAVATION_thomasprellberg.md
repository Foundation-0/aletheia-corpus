# Portal Excavation: `thomasprellberg` (Thomas Prellberg)

**Date:** 2026-12-19
**Method:** Aletheia Method SOP-10 / SOP-9 / SOP-18 / SOP-19 / SOP-22 / SOP-23
**Scope:** Read-only. No GitHub writes, no PRs, no comments.

---

## 1. Author Profile (SOP-10)

| Field | Value |
|---|---|
| Login | `ThomasPrellberg` (API-normalized from `thomasprellberg`) |
| Name | Thomas Prellberg |
| Bio | null |
| Company | null |
| Blog | "" (empty) |
| Location | null |
| Public repos | 7 |
| Public gists | 0 |
| Followers | 0 |
| Following | 0 |
| Account created | 2026-02-04T09:37:42Z |
| Org memberships | None (public) |

**Identity resolution:** The `thomasprellberg.github.io` repo description states: *"Academic homepage of Thomas Prellberg, Professor of Mathematics at Queen Mary University of London."* The homepage README confirms 135 publications, 113 DOI links, 101 arXiv links. Research areas from publication titles: lattice (24), walk (18), self-avoiding (15), no-three-in-line (7), enumeration (4), wedge (3), knot (2), constraint (1), polyomino (1).

---

## 2. Full Public Repo Census (SOP-10)

| # | Repo | Fork? | Language | Stars | Pushed | License | Description |
|---|---|---|---|---|---|---|---|
| 1 | `no-three-in-line-wavefront-certificate` | No | TeX | 1 | 2026-12-19T01:20:49Z | None | Companion proof and computational certificate for ordered wavefront construction for the no-three-in-line problem |
| 2 | `ntil` | No | Python | 1 | 2026-12-19T10:11:13Z | None | NTIL catalogue — 17 open issues, records.json (1.7MB), RLE boards up to n=32000 |
| 3 | `thomasprellberg.github.io` | No | Python | 0 | 2026-12-14T18:01:31Z | None | Academic homepage, 135 publications, searchable bibliography |
| 4 | `optimizationproblems` | **Yes** (teorth) | None | 0 | 2026-12-19T14:59:37Z | Apache-2.0 | Fork of Terry Tao's optimization problems collection; 7 non-default `ntil-98a-*` branches |
| 5 | `checkerboard-no-three-in-line-certificate` | No | None | 0 | 2026-12-08T12:50:41Z | None | Exact rational certificate and verifier for NTIL on checkerboard grid (AJC T374) |
| 6 | `no-three-in-line---CP-SAT` | No | Python | 1 | 2026-02-07T21:45:48Z | MIT | CP-SAT (OR-Tools) code for no-three-in-line |
| 7 | `no-three-in-line` | **Yes** | Cuda | 0 | 2026-02-06T10:57:00Z | None | GPU (CUDA) enumeration of maximal NTIL solutions; fork of mvr's repo |

**Default branches:** `main` (repos 1-6), `master` (repo 7).

---

## 3. Deep Repo Inspection (SOP-9 / SOP-18)

### 3.1 `no-three-in-line-wavefront-certificate` (flagship math repo)

**Branches:** `main` only (c6e3a8453184).
**Open PRs:** 0. **Recent commits:** 5, all refining the asymptotic lower bound for constant C_98a.

**File tree (key directories):**
- `baseline/` — audit.cpp, certificate.txt, h.in, t.in, lines.py, release.cpp, verify.py, check.zip
- `directional/` — Sweep98a.pdf/.tex, check.py, checkstripe.py, dual.py, dual8.json, lp32.json, stripe.json, experiments/, upper/cap.py
- `manuscript/` — Sweep.pdf, Sweep.tex (18KB), counts.tex, figure.py, wavefront-fields.pdf/png
- `one-pass/` — OnePass98a.pdf/.tex, check.py, v96_c98a_record.dat (131KB)
- `peeling/` — Peel98a.pdf/.tex, bounds.cpp, deep.cpp, deep.py, dual/, dual_new/
- `prime-tail/` — README.md, changed.dat (157KB), verify.py, patch.py, fortyeight.log, f2000000.json
- `prime-rescaling/` — Prime98a.pdf/.tex, check.py
- ZIP archives: OnePass98a.zip, Peel98a.zip, PrimeTail98a.zip, Sweep98a.zip

**Core mathematical content (from `manuscript/Sweep.tex`):**

The main theorem: `liminf_{n→∞} D(n)/n > 1.56400215` where D(n) is the max size of a no-three-in-line set on an n×n grid.

**Key Lemma (Lemma 2 in Sweep.tex):**
Given a density H ≥ 0 constant on mesh cells of [0,1]², and a clock T(x,y) = √x + √y + Φ(x,y) with Φ piecewise-affine:
- Line load: A_L = Σ_{i∈L} m_i ≤ A for all lines L
- Angular kernel: J(p) = ∫₀^π (∫_ℝ F_p(p+t·e_θ) dt)² dθ ≤ K
- Then: `liminf D(n)/n ≥ M · min{2/A, π/√(3K)}` where M = ∫H

**Proof technique:** Möbius inversion over primitive lattice directions, yielding the factor log n / ζ(2) = log n · 6/π². The angular integral J(p) sums over all primitive directions weighted by 1/h².

**Certificate format:** 40×40 integer array (b_ij) for density H = b_ij/10⁷, 41×41 integer array (c_ij) for clock correction Φ = c_ij/10⁸. Exact rational arithmetic throughout.

**Latest bound (prime-tail, 2026-12-19):** C_98 ≥ 1.568320049862615 via 48-cell patch to the mod-17 two-stage sweep of radon_spectrist (DualverseAI). Uses rescaling factor s = 1.00000073888263036.

**Verification:** Python 3.9+ with `Fraction` exact rational arithmetic + C++20 with `__int128` and `-ftrapv`. SHA-256 pinned inputs. No Lean.

### 3.2 `ntil` (catalogue repo)

**Branches:** `main` only (c0c194716574).
**Open PRs:** 0. **Open issues:** 17 (all NTIL configuration submissions).

**File tree:**
- `data/records.json` (1.7MB) — JSON array of {n, credit, source, method, date, k, rle} records
- `docs/boards/*.rle` — Conway RLE files for grid sizes 1 to 32000+
- `tools/verify.cpp` (4.8KB) — multithreaded C++17 collinearity verifier
- `tools/catalogue.py` (6.5KB) — RLE parse/encode, exact checking, static export
- `tools/submission.py`, `tools/updates.py`, `tools/update-bounds.js`
- `.github/workflows/catalogue.yml` — CI for automated submission checking

**Verifier algorithm (verify.cpp):**
- Sort points; check duplicates and vertical triples
- For each pivot point, hash slopes dy/dx modulo prime 2³¹-1 (Mersenne prime)
- Hash collisions resolved by exact integer cross-multiplication (|products| < 10¹²)
- Multithreaded with atomic work-stealing (32 pivots per fetch)
- Each pivot gets its own epoch in the hash table (no clearing needed)

**Open issues (all configuration submissions):**
| # | Grid | Points | Credited to |
|---|---|---|---|
| #17 | 512×512 | 886 | Xuanyi Liu, Shixu Liu, Xiaochen Liao, Jingsong Zhou, Dewei Li (Chongqing) |
| #16 | 500×500 | 872 | Same group |
| #15 | 404×404 | 700 | Same group |
| #14 | 604×604 | 1,024 | Same group |
| #13 | 844×844 | 1,422 | Same group |
| #12 | 1228×1228 | 2,040 | Xuanyi Liu, Shixu Liu + students, Dewei Li |
| #11 | 755×755 | 1,275 | Same |
| #10 | 620×620 | 1,048 | Same |
| #9 | 387×387 | 672 | Same (original C++ program) |
| #8 | 100×100 | credit update | — |
| #7 | 200×200 | 362 | Same group |
| #6 | 100×100 | 192 | Same group |
| #5 | 126×126 | 225 | kiro_conic on rStation + OpenAI Codex |
| #4 | 122×122 | 221 | Zhang/Zhuang/Wang/Kaplan (arXiv:2606.26399) + Codex |
| #3 | 121×121 | 220 | Same |
| #2 | 120×120 | 218 | Same |
| #1 | 117×117 | 210 | Same |

**Notable records in records.json:**
- n=100: 188 points (47 quarter-turn orbits, found 2026-12-13 using CaLFwSAT seed 100020)
- n=64000: 104,749 points (wavefront sweep with graph completion)
- Sources: Flammenkamp database, OEIS A272651, kiro_conic, conic_lift_synthesist, Prellberg's own searches

### 3.3 `optimizationproblems` (fork of teorth/optimizationproblems)

**Branches:** `main` + 7 non-default `ntil-98a-*` branches:
| Branch | Ahead | Key commit |
|---|---|---|
| `ntil-98a-156400215` | 101 | 05ca1bec "99a: improved upper bound 1785064249/5079674880*" |
| `ntil-98a-directional-sweep` | 776 | 92502458 "57b: improve Landau's constant lower bound to 0.5220*" |
| `ntil-98a-one-pass` | 554 | a4ebdebd "98a: improved lower bound 1.5680058536* [Gu2026]" |
| `ntil-98a-peeling` | 869 | 4310642c "Merge #953: 57a: upper bound 0.4718564447*" |
| `ntil-98a-prellberg` | 1 | 5f46e0f7 "98a: lower bound 1.56010135* [Pre2026]" |
| `ntil-98a-prime-rescaling` | 1126 | bc863866 "98a: sweep the last squares to reach 1.5681156341037* [Pre2026e]" |
| `ntil-98a-rescaling` | 735 | 822defe4 "Merge #883: 93a: unconditional upper bound 0.3033145476*" |

**`constants/98a.md` on main:** Documents the asymptotic lower density constant C_98 = liminf F(n)/n for the no-three-in-line problem. Current known lower bounds table:
- 3/2 (HJSW 1975) — classical
- 1.51206* [A2026] — agolkjaoi, 715-phase schedule rescaling
- 1.53002475* [D2026] — DualverseAI, quadratic wavefront, 20×20 rational density
- 1.5347854861* [LaV2026] — Alexander LaVerdi, 24×24 density, dual verifier + C int128 replay
- 1.55045* [A2026b] — agolkjaoi, two-stage construction
- 1.55163* [FYS2026] — factory-yang-song, 83 late-cell density change

All asterisked = "pending independent outside verification."

**Outbound links from 98a.md:**
- arXiv: 2612.02903 (Kamenetsky), 2612.12629 (Prellberg Theorem 2)
- GitHub: agolkjaoi/no-three-in-line-lean, dualverse-ai/no-three-in-line, alexanderlvdi/baku-verified-results, factory-yang-song/optimizationproblems
- rStation: rstation.ai/problems/no_three_in_line/papers/135, /146
- Journal: JCTA 18 (1975) 336-341 (HJSW)

### 3.4 `checkerboard-no-three-in-line-certificate`

**Branches:** `main` only (e32262faf879). **Single commit.**
**Contents:** README.md + odd_fat_certificate.zip (11.4KB)
**Description:** Exact rational data and Python verifier for the "odd-fat continuum certificate" used in Theorem 4.5 of *"No-three-in-line sets on the checkerboard grid"* (Australasian Journal of Combinatorics, manuscript T374). Verifier requires Python 3 + Shapely.

### 3.5 `no-three-in-line---CP-SAT`

**Branches:** `main` only (6faf475fd82f).
**Contents:** no_three_in_line.py (17KB), Table 1.txt, CITATION.cff, pyproject.toml, LICENSE (MIT)

**CP-SAT model (from source):**
- Direct model F_n: variables x_ij on grid points; for every line with ≥3 points: Σ x_ij ≤ 2; for every row: Σ x_ij = 2
- Symmetry-reduced model F_n^sym: variables y_ij on fundamental domain H_n; rotational symmetry ρ(i,j) = (j, n-1-i); line representatives per Γ-orbit where Γ = ⟨ρ⟩ (even n) or ⟨ρ²⟩ (odd n)
- Primitive direction enumeration with gcd(dx,|dy|)=1
- Line intersection set deduplication
- Optional `--verify` flag for post-hoc collinearity checking

**Note:** README states *"This codebase was generated from the companion paper using an LLM and then validated and edited for correctness."*

### 3.6 `no-three-in-line` (CUDA fork)

**Branches:** `master` only (6d64e00d7977).
**Origin:** Fork of mvr's CUDA NTIL enumerator (github.com/mvr/no-three-in-line).
**Contents:** board.cu (39KB), three_board.cu (47KB), three_kernel.cu (24KB), three_board_c4.cu, common.hpp, queue_generic.hpp, vendor/cpads/ (parallel radix sort), test/ (8 CUDA test files), results/ (RLE output for n=7..19), deploy/runpod/

**Key result:** 19×19 solutions up to symmetry: 32,577 (one new value over previously known).

### 3.7 `thomasprellberg.github.io`

**Branches:** `main` only (397e0218e5dc).
**Contents:** Static academic homepage with 135 publications (data/publications.json, 79KB), BibTeX (docs/prellberg.bib, 58KB), theses (data/theses.json), RLE board images, build tools.

**Recent publications (2025-2027):**
- [2027] Constraint satisfaction programming for the no-three-in-line problem (JCTA vol 225)
- [2026] A discrete wavefront construction for the no-three-in-line problem
- [2026] Three methods, one problem: classical and AI approaches to no-three-in-line
- [2026] Moment obstructions and continuum-to-discrete bounds for checkerboard no-three-in-line sets
- [2026] No-three-in-line sets on the checkerboard grid (AJC T374)
- [2026] A positivity conjecture of Prellberg and Stanton
- [2026] Cayley-graph density of Thompson's group F
- [2026] Three Irrationality Results for the Dilogarithm: Rhin-Viola and Viola-Zudilin
- [2026] Enumeration of k-convex polyominoes by semi-perimeter

**Outbound links:** Queen Mary (webspace.maths.qmul.ac.uk/t.prellberg/), arXiv author search, Google Scholar (eE4RxbAAAAAJ), Crossref, DBLP, OpenReview, Zenodo.

---

## 4. Law-5 Domain-Stripped Interposition Results (SOP-19)

**Input text (bare operators):** Ordered wavefront sweep T(x,y)=√x+√y+Φ(x,y); density H on mesh cells; line load A_L ≤ 2-ε; earlier-pair blocking kernel R_v ≤ (1-2ε)log n; angular integral J(p); lemma liminf D(n)/n ≥ M·min{2/A, π/√(3K)}; Möbius inversion over primitive directions with ζ(2)=π²/6; two-stage mod-17 sweep; exact rational certificates (Fraction/int128); LP duality with convex quadratic supporting planes; modular slope hashing mod 2³¹-1; CP-SAT with rotational symmetry ρ(i,j)=(j,n-1-i); CUDA bitonic sort; checkerboard continuum certificates; C_98 > 1.56832.

**Pillar hits: 4/7**

### Hit 1: Pure Math & Formal Proofs (math0/quotient-lp/point-charges/incentre) — Score 3
| Primitive | Term | Assessment |
|---|---|---|
| `spectral_inertia_duality` | "zeta" | **CONDITIONAL** — ζ(2)=π²/6 appears via Möbius inversion in the angular kernel sum. Genuine analytic number theory operator, but used as a constant factor, not as a spectral inertia duality. |
| `formal_lean_certificate` | "certificate" | **NO-TRANSFER** — Certificates are Python `Fraction` + C++ `__int128` exact rational verifiers, NOT Lean. Zero `.lean` files across all 7 repos. |
| `asymptotic_complexity_constructivity` | "lower bound" | **EXACT** — Asymptotic lower bounds for a combinatorial constant (C_98) via explicit constructive certificates. This is precisely the math0/Erdős-problem domain. |

**Critical finding:** The `peeling/README.md` directly references **`Foundation-0/math0`**:
> "[Arifuddin](https://github.com/Foundation-0/math0/tree/46ddfa8134799151ed3e362c7733efcd3458a4e8/teorth_c98a)"

This means someone (Ahraz Arifuddin) has already deposited no-three-in-line certificate work into `Foundation-0/math0` at commit `46ddfa8`, and Prellberg's peeling construction builds on top of it. **This is a live, confirmed connection to our pillar repo.**

### Hit 2: Architecture & Silicon (HoloSphere/SiliKernels/HoloEmit) — Score 3
| Primitive | Term | Assessment |
|---|---|---|
| `fast_transform_fourier_hadamard` | "kernel" | **NO-TRANSFER** — "kernel" here is the integral kernel J(p), not a GPU compute kernel. Vocabulary collision. |
| `hardware_memory_sparsity` | "cuda" | **NO-TRANSFER** — CUDA appears only in the forked `no-three-in-line` repo (mvr's code), not original work. |
| `matrix_sort_hardware_crossover` | "bitonic" | **NO-TRANSFER** — Bitonic sort is in the vendored `cpads` library of the CUDA fork. Not original. |

### Hit 3: Optimization & Quantization (SiliQuant/Weft) — Score 2
| Primitive | Term | Assessment |
|---|---|---|
| `convex_covering_packing` | "lattice" | **NO-TRANSFER** for SiliQuant — "lattice" is the integer lattice ℤ², not crystal lattice quantization. **CONDITIONAL** for quotient-lp — the LP duality with convex quadratic supporting planes (dual.py, cap.py) is a genuine minimax LP operator. |
| `asymptotic_crossover_finite_regime` | "asymptotic" | **NO-TRANSFER** — "asymptotic" refers to liminf_{n→∞} D(n)/n, not finite-N quantization crossover. |

### Hit 4: Historical & Foundational (Bayt al-Hikma) — Score 1
| Primitive | Term | Assessment |
|---|---|---|
| `classical_exact_operators` | "rotational" | **NO-TRANSFER** — "rotational symmetry" ρ(i,j)=(j,n-1-i) is a grid symmetry, not a classical geometric operator from the Bayt corpus. |

### No-hit pillars (0/7):
- **Bio & Connectome** (S102): Correctly no hit.
- **Physical & Manufacturing** (OptiFab): Correctly no hit.
- **Verification & Governance** (Aletheia): Correctly no hit — despite "certificate" and "verifier" vocabulary, the verification is computational (Python/C++), not formal (Lean), so it does not match the Aletheia formal-verification pillar.

### RAG hits (EXACT_OPERATOR_VERIFIED gate):
- `astra:findings_astra_w5c_modular_certs_dec11` — "Modular certificates" — **CONDITIONAL**: Our mod-17 two-stage sweep and mod-2³¹-1 slope hashing are modular arithmetic operators, but applied to combinatorial geometry, not to the certificate domain of that finding.
- `track:s17-zone-canon-sylvester-inertia` — Exact-ℚ Sylvester Inertia — **CONDITIONAL**: Both use exact rational arithmetic (Fraction/int128), but for different purposes (combinatorial certificates vs. matrix inertia).

---

## 5. Steelman & Convergence Triage (Laws 2, 4 / SOP-22 / SOP-23)

### (a) Verified/Reusable Theorems or Artifacts

| Artifact | Location | SHA | Status |
|---|---|---|---|
| Ordered-sweep Lemma (Lemma 2) | `no-three-in-line-wavefront-certificate/manuscript/Sweep.tex` | c6e3a845 | Proven in LaTeX, machine-checked via Python/C++ verifiers |
| Theorem 2 (ordered-sweep theorem) | arXiv:2612.12629 | — | Referenced as external dependency; Prellberg's own theorem |
| NTIL collinearity verifier | `ntil/tools/verify.cpp` | c0c19471 | C++17, multithreaded, mod-prime slope hashing + exact cross-multiplication |
| RLE catalogue parser/encoder | `ntil/tools/catalogue.py` | c0c19471 | Python, exact, handles n up to 10⁶ |
| CP-SAT direct + symmetry-reduced models | `no-three-in-line---CP-SAT/no_three_in_line.py` | 6faf475f | Python/OR-Tools, MIT licensed |
| Checkerboard odd-fat certificate | `checkerboard-no-three-in-line-certificate/odd_fat_certificate.zip` | e32262fa | Exact rational + Shapely verifier, AJC T374 |
| Wavefront density/clock tables | `baseline/h.in`, `baseline/t.in`, `one-pass/v96_c98a_record.dat` | c6e3a845 | 40×40 and 96×96 integer arrays, SHA-256 pinned |
| LP dual certificate optimizer | `directional/dual.py`, `directional/upper/cap.py` | c6e3a845 | Exact rational LP duality with convex quadratic supporting planes |
| Peeling/reordering constructions | `peeling/Peel98a.tex`, `peeling/bounds.cpp`, `peeling/deep.cpp` | c6e3a845 | 7 replay checks, all PASS |

**Sorry/axiom status:** No Lean files exist. No `sorry` keywords. All verification is computational (exact rational arithmetic in Python/C++), not proof-assistant-based. The LaTeX proofs are human-readable but not machine-formalized.

### (b) Open Problems / Unresolved Obstructions

1. **C_98 upper bound**: The only known upper bound is the trivial C_98 ≤ 2 (row count). The gap between lower bound (1.56832) and upper bound (2) is enormous. No nontrivial upper bound technique exists.

2. **Independent verification gap**: Every lower bound in `constants/98a.md` is asterisked ("pending independent outside verification"). The entire edifice rests on computational certificates that no outside party has replayed.

3. **No Lean formalization**: The ordered-sweep theorem (Theorem 2, arXiv:2612.12629) and all derivative bounds lack proof-assistant formalization. The `agolkjaoi/no-three-in-line-lean` repo name suggests a Lean effort exists elsewhere, but Prellberg's own repos contain zero Lean.

4. **17 open issues in `ntil`**: All are new configuration submissions awaiting catalogue integration. The CI workflow (`catalogue.yml`) processes these automatically.

5. **Checkerboard grid**: The AJC T374 paper proves results for the checkerboard variant, but the relationship between checkerboard and standard grid bounds is not fully exploited.

6. **Finite-n vs asymptotic gap**: All lower bounds are asymptotic (liminf). The best finite-n configurations (catalogued in `ntil`) are found by entirely different methods (CP-SAT, CUDA enumeration, student searches). Bridging the asymptotic constructions to finite-n improvements is an open direction.

### (c) Exact-Operator Convergences

| # | Operator | Source | Target | Tag | Notes |
|---|---|---|---|---|---|
| 1 | Asymptotic lower bound via constructive certificate | Prellberg C_98 work | `Foundation-0/math0` | **EXACT** | Already connected: `Foundation-0/math0/tree/46ddfa8/teorth_c98a` is referenced in peeling/README.md. Erdős-type combinatorial constant with exact rational certificates. |
| 2 | Möbius inversion over primitive lattice directions | Sweep.tex proof | `Foundation-0/math0` | **EXACT** | ζ(2)=π²/6 emergence from Möbius summation is a core analytic number theory operator. Direct match to math0's Erdős/analytic combinatorics domain. |
| 3 | LP duality with convex quadratic supporting planes | `directional/dual.py` | `Foundation-0/quotient-lp-bounds` | **CONDITIONAL** | The dual.py implements exact rational LP duality for certificate optimization. Quotient-lp does Farkas peeling / LP bounds. Same operator class (minimax LP duality), different application domain. |
| 4 | Exact rational arithmetic certificates (Fraction/int128) | All verifiers | `Foundation-0/point-charges` | **CONDITIONAL** | Track S21h is "Exact-Rational Witness to Pure-Init Lean Certificate Compiler for Foundation-0/point-charges". Prellberg's exact rational certificates could feed into this pipeline, but they are not Lean-native. |
| 5 | Modular slope hashing mod prime | `ntil/tools/verify.cpp` | `Foundation-0/math0` | **CONDITIONAL** | Modular arithmetic for collinearity detection. Could be formalized in Lean as a verified collinearity checker. |
| 6 | Angular integral operator J(p) | Sweep.tex Lemma 2 | `Foundation-0/continuum` | **CONDITIONAL** | J(p) = ∫₀^π (∫ F_p(p+t·e_θ) dt)² dθ is a squared chord integral / X-ray transform operator. Continuum's Schur/Krein machinery operates on integral operators. Same operator class, different spectral context. |
| 7 | Two-stage modular sweep (mod 17) | prime-tail/README.md | `Foundation-0/math0` | **CONDITIONAL** | Partitioning ℤ² by x+4y≡0 (mod 17) and sweeping stages separately. Modular decomposition of lattice — could connect to math0's modular form / lattice work. |
| 8 | Rotational symmetry reduction ρ(i,j)=(j,n-1-i) | CP-SAT repo | `Foundation-0/incentre-lattices` | **NO-TRANSFER** | Grid rotation symmetry for CP-SAT variable reduction. No connection to incentre lattice operators. |
| 9 | CUDA bitonic sort / GPU enumeration | `no-three-in-line` (fork) | `Moissanite-Labs/silikernels` | **NO-TRANSFER** | Forked code, not original. GPU enumeration of combinatorial configurations is unrelated to SiliKernels' PTX/AVX-512 focus. |
| 10 | Checkerboard continuum certificate | checkerboard repo | `Foundation-0/continuum` | **CONDITIONAL** | "Odd-fat continuum certificate" with Shapely geometry. Continuum-to-discrete bounds. Could connect to continuum's discretization machinery. |

### (d) Upstream Contribution Opportunities (SOP-23) — READ-ONLY

1. **Lean formalization of the ordered-sweep theorem** (Theorem 2, arXiv:2612.12629): The theorem is the linchpin of all C_98 lower bounds but has no proof-assistant formalization. A Lean formalization in `Foundation-0/math0` would be the single highest-leverage contribution. **Kill gate:** If the theorem's proof relies on non-formalizable analytic arguments (bounded variation, Möbius inversion with error terms), formalization cost may exceed value.

2. **Independent verification of C_98 ≥ 1.56832**: The prime-tail certificate (48-cell patch) is the current world record but is unverified by any outside party. Running `prime-tail/verify.py --fetch` and publishing the replay log would be immediate value. **Kill gate:** If the verifier depends on pinned upstream files that have changed or are unavailable, reproduction fails.

3. **Modular collinearity checker as a Lean-verified tool**: The `ntil/tools/verify.cpp` algorithm (mod-prime slope hashing + exact cross-multiplication) is elegant and could be formalized as a verified collinearity checker in Lean. **Kill gate:** If the mod-prime hashing approach cannot be proven correct in Lean without excessive effort (hash collision freedom requires careful prime selection proofs).

4. **Bridge asymptotic certificates to finite-n improvements**: The wavefront constructions give asymptotic bounds; the `ntil` catalogue tracks finite-n records. A method to "download" asymptotic density certificates into finite-n configurations would be novel. **Kill gate:** If the O(n) error terms in the asymptotic construction overwhelm any finite-n gain for practical grid sizes.

5. **CP-SAT model improvement**: The symmetry-reduced CP-SAT model (F_n^sym) could be extended with additional symmetry breaking or better variable ordering. **Kill gate:** If OR-Tools CP-SAT has already saturated this approach (the 2-per-row formulation is well-studied).

---

## 6. Outbound Link Map (SOP-18)

### arXiv
- `2612.12629` — Prellberg, "A discrete wavefront construction for the no-three-in-line problem" (Theorem 2 — the ordered-sweep theorem)
- `2612.02903` — Kamenetsky, "A super-polylogarithmic excess in the no-three-in-line problem"
- `2606.26399` — Zhang, Zhuang, Wang, Kaplan (NTIL configurations, Appendix G.1)

### GitHub (collaborator/competitor repos)
- `teorth/optimizationproblems` — Terry Tao's optimization constants collection (upstream of the fork)
- `dualverse-ai/no-three-in-line` — DualverseAI / radon_spectrist's NTIL lower bound work
- `agolkjaoi/no-three-in-line-lean` — agolkjaoi's Lean-annotated NTIL repo
- `alexanderlvdi/baku-verified-results` — LaVerdi's verified results repository
- `factory-yang-song/optimizationproblems` — FYS2026 contribution fork
- `theslyprofessor/no-three-in-line-c98a` — Tiruviluamala's C_98a repository
- `Alswek123/no-three-in-line-ordered-sweeps` — Alswek123's clock/refinement work
- `d3lefts/d3lefts` — Devin Wright's research repository
- **`Foundation-0/math0`** — Our own pillar repo, referenced at commit `46ddfa8` (teorth_c98a directory)

### Other platforms
- `rstation.ai/problems/no_three_in_line/papers/` — rStation AI research platform (papers 22, 35, 135, 146)
- `leapsinbounds.org/constants/` — Leaps in Bounds catalogue
- `oeis.org/A272651` — OEIS sequence for NTIL
- `oeis.org/A000769` — OEIS sequence for maximal NTIL solutions
- `doi.org/10.5281/zenodo.25248575` — Zenodo (Kawane's exterior angular maxima)
- `wwwhomes.uni-bielefeld.de/achim/no3in/` — Flammenkamp's NTIL database
- `webspace.maths.qmul.ac.uk/t.prellberg/` — Queen Mary homepage
- Australasian Journal of Combinatorics (AJC T374) — checkerboard NTIL paper
- JCTA vol 225 (2027) — CP-SAT for NTIL paper

---

## 7. Summary Assessment

Thomas Prellberg is a professional mathematician (QMUL professor) whose GitHub presence is entirely focused on the **no-three-in-line problem** — a classic Erdős-type combinatorial geometry problem. His work sits at the intersection of:

- **Asymptotic combinatorics**: Pushing the lower bound constant C_98 from 1.5 (HJSW 1975) to 1.56832 (Dec 2026) via ordered wavefront sweep constructions
- **Exact computational certificates**: Python `Fraction` + C++ `__int128` verifiers with SHA-256 pinned inputs
- **Constraint programming**: CP-SAT formulations with symmetry reduction
- **GPU enumeration**: CUDA-based exhaustive search (forked)

The **strongest convergence** with our pillars is with **`Foundation-0/math0`** — and this connection is not hypothetical: Prellberg's own `peeling/README.md` already references `Foundation-0/math0/tree/46ddfa8/teorth_c98a`, meaning someone in our ecosystem (Ahraz Arifuddin) has already deposited related work there. The Möbius inversion / ζ(2) analytic number theory operator and the asymptotic lower bound constructive certificate paradigm are **EXACT** operator matches.

The **primary gap** is the absence of Lean formalization. All verification is computational (exact rational arithmetic), not proof-assistant-based. This is both a vulnerability (no machine-checked proofs) and an opportunity (Lean formalization would be genuinely novel and valuable).

The interposer's **Architecture & Silicon** hits are vocabulary-only false positives ("kernel" = integral kernel, not GPU kernel; "cuda"/"bitonic" = forked code). The **Optimization & Quantization** hit is partially valid for `quotient-lp` (LP duality operator) but not for SiliQuant (lattice = ℤ², not crystal).
