# Portal Excavation: `theslyprofessor` (Nakul Tiruviluamala)

- **Date:** 2026-12-19 · **Method:** Aletheia SOP-10 census, SOP-9/SOP-18 deep inspection, SOP-19 Law-5 turn-0 interposition, SOP-22/23 steelman & convergence triage
- **Mode:** READ-ONLY. No repos modified, no PRs/issues/comments opened on GitHub. Only public GitHub APIs + public web fetched.
- **Raw artifacts (this dir):** `repos_raw.json`, `census.txt`, `deep/scan.json` (branches/PRs/commits × 97 repos), `deep/readme/*.md`, `deep/tree/*.json`, `deep/lean_scan.json`, `interpose_text.txt`, `interpose_out.json`

---

## 1. Author Profile & Public Repo Census (SOP-10)

**Profile** (`gh api users/theslyprofessor`):

| Field | Value |
|---|---|
| Name | Nakul Tiruviluamala |
| Bio | Professor of Recording Arts & Technology (SWC) \| Independent Math Researcher (teorth/optimizationproblems) \| Midimaze |
| Location | San Diego, CA |
| Blog | https://links.nakultiruviluamala.com (music/links page — **no math notes**; outbound links are YouTube/SoundCloud/Apple Music/midimaze.com) |
| Public repos | **107** (97 original, 10 forks) |
| Gists | 0 · Public orgs | 0 · Followers | 5 · Following | 9 |
| Created | 2016-07-26 · Updated | 2026-12-17 |

Profile README (repo `theslyprofessor`) adds: UCSD PhD student; research in "computational combinatorics, analytic inequalities, formal verification (Lean 4 / zero-float rational and interval arithmetic), and music technology"; claims 34 merged bound improvements (actual count below is higher); Zenodo concept DOI `10.5281/zenodo.25338546`; preprint DOI `10.5281/zenodo.25338528`.

**Language distribution (107 public):** Python 64, Lean 26, TeX 4, TypeScript 2, C 1, None 10. **All repos have 0 stars.**

**Census highlights (full list in `census.txt`):**

- **Flagship:** `opt-certs-2026-12` (Lean+Python, pushed 2026-12-19) — 865 files, ~152 MB, 517 `.lean` + 119 `.py`; per-constant dirs `C_<id>_v<n>/` each with standalone `verify_*.py`, exact certificate JSON, README proof summary. Pinned cert commit referenced upstream: `059163751e408b5b9ebebb0ce750ddda023480d0`; latest `246ca22bead4`.
- **Lean formalization fleets:** `opt-lean-palomar-2026-12` (37 kernel-verified modules, latest `1cfbe3b9a06c`), 22 × `palomar-c-*-v2` (Challenge.lean/Solution.lean pairs + `comparator.json` + `formalization.yaml` + Palomar preflight CI), `palomar-c5b-v2`, `palomar-c53a-v2`, `palomar-c70a-v2`, `erdos539-425-lean4` (`c9310ae4ec60`, 111 KB `Erdos539And425.lean` + 109 KB paper TeX + PDF).
- **~60 standalone Python zero-float verifiers** (one per Erdős/optimization constant), e.g. `wirsing-constant-c83a` (`11b1c7a462db`), `caccetta-haggkvist-c96a` (`9fe1c325f1ef`), `stanley-wilf-1324-c30a` (`77de8f6609c6`), `davenport-heilbronn-dbn-c21c` (`2e53142457cf`), `epstein-zeta-dbn-c21b` (`ce21d4e31047`), `saw-connective-c38a` (`dcd6d600f8ae`), `kls-buser-c20c` (`42ad0ddd1782`), `random-3sat-c52a` (`6e81afd46d08`, C language), `dual-matmul-c15b` (`8596083a610f`), `tsp-subtour-c75a` (`6beb0dd0a8d6`), `quantum-maxcut-c50a` (`5809df6c71a5`), `union-closed-c6a` (`611b20809cac`), `sunflower-capacity-c49a` (`cb72275c3aeb`), `marton-pfr-c18a` (`d2778586bac2`), `reciprocal-fourier-c97a` (`e0f20bccf173`), `signed-autocorr-c1d` (`a10f579dc870`), `sidon-c1a-stage6` (`bab6483554ab`), `capset-c4a` (`a31d8495f11e`), `uncommon-4term-cosine` (`281113efd2aa`, TeX, Zenodo-backed preprint), `product-dth-power-density` (`758341cee8e3`, TeX + PDF + `wave108k_arxiv_submission.tar.gz`), `komlos-c24a-zero-defect` (`919692e3f242`, TeX+PDF), `sarkozy-c4b` (`08fa054431a5`, TeX), plus C_1c/3a/3b/3c/3e/4b/4c/6a/7b/9a/10a/10b/12a/13a/13b/16a/17a/18a/21b/21c/22c/24a/30a/31a/31b/33a/38a/42a/45a/47a/49a/50a/51a/52a/53a/57c/59a/68a/70a/75a/80a/81a/82a/83a/84a/84b/86a/88b/89a/90a/91a/93a/94a/95a/96a/97a/98a/100a/101a/103a/104a families.
- **Fork check:** `optimizationproblems` (fork of `teorth/optimizationproblems`) is **254 commits behind, 0 ahead** — no unique work; pushed date reflects fork-sync only. Other forks (pd4web, elementary, obsidian-excalidraw, makemd, opencode, mcp-servers-nix, dream, psychic, update-time-on-edit) are audio/Obsidian/tooling forks, no math signal.
- **Non-math originals:** `qlab-sync` (TLA+/BFS-verified QLab bridge), `zellij-pane-tracker` (only repo with a non-default branch `copilot/mimic-ipc-protocol` and 1 open PR — not math), `zenvault` (Obsidian plugin).

**Upstream record:** `search/issues?q=repo:teorth/optimizationproblems is:pr is:merged author:theslyprofessor` → **109 merged PRs** (profile README says 34 — outdated). Recent examples: #1292 (51a digits), #1291 (83a), #1290 (59a), #1285 (93a LB > 0.3029511681), #1281 (1b on 2× fewer cells), #1280 (3e via 32-var chain), #1264 (consolidation of 8 bounds from `opt-certs-2026-12@059163751e40`), #1243 (80a, 100-digit LB), #1242 (21c, 150-digit LB).

**Zenodo (SOP-18 outbound):** `10.5281/zenodo.25338546` = concept DOI "Machine-Checked Bound Certificates for Optimization Constants (34 Merged Records)"; `10.5281/zenodo.25338528` = "Uncommon 4-Term Arithmetic Progressions" preprint; `10.5281/zenodo.25139858` = "An Improved Explicit Lower Bound for the Centered Planar Square Hardy-Littlewood Maximal Constant (C_47a > 1.707175791470)". No arXiv IDs in READMEs, but `product-dth-power-density` contains an arXiv-submission tarball.

---

## 2. Deep Inspection Findings (SOP-9 / SOP-18)

**Branch/PR posture (all 97 originals scanned):** every math repo is **single-branch (main), 0 open PRs, 0 closed PRs**. No hidden work in non-default branches. Commit counts are small (1–10); activity is a dense burst 2026-12-13 → 2026-12-19.

**Lean `sorry`/axiom audit (`deep/lean_scan.json`, 145 files fetched):**

- Regex hits for `sorry`/`native_decide`/`axiom`/`admit` occur **only in header comments** (e.g. "Zero `sorry`, zero `native_decide`, zero custom axioms") and in `Challenge.lean` placeholder `sorry` (the Palomar challenge format: Challenge.lean states the theorem with `:= by sorry`; Solution.lean proves it without importing Challenge).
- `opt-lean-palomar-2026-12`: 37 modules, each with `AXIOMS.txt` + `BUILD.log` containing `#print axioms` output. Sample (`C_53a_v2`): every theorem depends only on `[propext]`, `[propext, Classical.choice, Quot.sound]`, or no axioms. `comparator.json` permits exactly `["propext","Quot.sound","Classical.choice"]`.
- `formalization.yaml` follows the mathlib-initiative schema v0.4, declares `review.status: "unreviewed"` ("Not independently peer-reviewed") and honestly discloses `automation.methods: [agent]` — "Prepared with AI assistance under Nakul Tiruviluamala direction, review, and verification."
- CI: `.github/workflows/palomar-preflight.yml` calls reusable workflow `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@caa4979...` in `mode: full` — an external formalization registry ("Palomar") that comparator-checks submissions.
- **Conclusion: the zero-sorry / standard-axioms-only claims hold up under inspection** (comment-level matches only; Challenge.lean placeholders are by design).

**Verification culture (recurring across ~60 Python repos):** pure Python 3 stdlib; **zero float literals, zero `float()` calls, zero `math` import, zero true division** — enforced by a **self-AST check**; exact `fractions.Fraction` / integer / dyadic (`2^-B`) / decimal outward-rounded interval engines (often **two independent engines**, e.g. binary `2^320` Mercator + decimal `10^96` atanh); Taylor-jet enclosures; **planted-error negative controls** (typically 6/6 rejected); runtimes milliseconds-to-seconds. Example commands: `python3 -W error verify_*.py`, `python3 -O -I verify_c97a.py certificate_c97a.json --all`.

**Core mathematical operators per repo (Stage-A raw):**

| Repo | Constant | Operator / method |
|---|---|---|
| `wirsing-constant-c83a` | C_83a (Wirsing) | Gauss-Kuzmin-Wirsing **positive transfer operator** on C([0,1]); subdominant eigenvalue modulus via **Collatz-Wielandt bracketing**; degree-750 dyadic polynomial witness at 2^-1480; 355 certified digits (width 4.78e-356), >1.7e11× tighter than prior record |
| `caccetta-haggkvist-c96a` | C_96a | Order-6 **flag-algebra** certificate; 43 exact integer **Cholesky PSD blocks**, 242 AM-GM cones, 699 order-5 induction weights, 1,429 signed multipliers + 4,549 weights re-optimized; C_96a < 423/1250 |
| `stanley-wilf-1324-c30a` | C_30a | **Perron-Frobenius / joint spectral radius** via 8th-moment **L^8 Minkowski** norms of step graphons; C_30a < 12.87652 |
| `saw-connective-c38a` | C_38a | **Directed-power transport** recurrences (transfer-matrix-like) for square-lattice SAW connective constant; C_38a > 2.63330775 |
| `kls-buser-c20c` | C_20c | K=9 **spectral-weighted Buser transfer** (Cheeger-type inequality) for KLS constant; C_20c < 5.8983 |
| `binary-ihara-c33a` | C_33a | **Ihara zeta function** of binary (q+1)-regular graphs; A(2) ≥ 9007199254740990/25205528006163757 |
| `davenport-heilbronn-dbn-c21c` | C_21c | **Rouché zero-counting** on Davenport-Heilbronn function; de Bruijn-Newman constant; exact 800-bit interval arithmetic, 60 digits |
| `epstein-zeta-dbn-c21b` | C_21b | Rouché verifier on **Epstein zeta** analytic continuation; de Bruijn-Newman; 50 digits |
| `reciprocal-fourier-c97a` | C_97a | 128-bit **integer FFT** + centered-form Taylor; piecewise-linear rational witness, 2,110 segments, sine-tail bounds via Machin π |
| `signed-autocorr-c1d`, `sidon-c1a-stage6` | C_1d, C_1a | **NTT/CRT** exact convolution (3-prime 60-bit; N=16,777,216) for autocorrelation/Sidon bounds |
| `dual-matmul-c15b` | C_15b | **54-step completion script** with coarse-word count recurrences (tensor-rank-adjacent, Strassen-family) for dual matrix multiplication exponent; dual independent interval engines |
| `tsp-subtour-c75a` | C_75a | **Exact rational LP** certification of subtour-LP integrality gap ≤ 3/2 − 4.9e-18 |
| `online-binpacking-c94a` | C_94a | Exact rational **knapsack / branch-and-bound** LP verifier |
| `quantum-maxcut-c50a`, `real/complex-grothendieck-c10a/b` | C_50a, C_10a/b | **Gaussian rounding on oblate spheroids** / piecewise-affine tail-dip for SDP lower/upper bounds |
| `sunflower-capacity-c49a`, `chvatal-sankoff-*`, `edit-distance-c91a` | C_49a, C_31a/b, C_91a | **Finite automata** / regular-language gap-rate certificates (14-state 15-bit automaton etc.) |
| `marton-pfr-c18a`, `union-closed-c6a`, `kakeya-*`, `ghr-sum-difference-c3a`, `sum-difference-c3e` | C_18a, C_6a, C_3x | **Entropy / covering arguments**: Marton PFR covering exponent (507 identities), union-closed entropy gain, nested semigroup sum-difference constructions |
| `uncommon-4term-cosine` | (preprint) | **Toeplitz tridiagonal cosine spectral proof** + 0.07 s zero-float verifier; Zenodo DOI 10.5281/zenodo.25338528 |
| `davenport-c53a`, `palomar-c-53a-v2`, `opt-lean-palomar C_53a_v2` | C_53a | Rank-3 **Davenport constant**: finite-field zero-sum over F_11³, 8 quadric normal forms, **Bézout intersection bounds**, **Steinitz basis swaps**, **König matching**, Lucas identity, **telescoping DP over all 479 divisors** of M_19; Lean-proved C_53 ≤ 13/4 (beats 231/71 and 56/17); conditional tightening C_53 ≤ 461/142 if c(7)=18 |
| `palomar-c70a-v2` | C_70a | **Milman reverse Brunn-Minkowski** + even slicing, Lean+Mathlib |
| `palomar-c5b-v2` | C_5b | Erdős #757 **Sidon density** lower bound C_5b ≥ 29/53, Lean |
| `erdos539-425-lean4` | Erdős #539, #425 | End-to-end Lean 4.36 + Mathlib formalization + exact rational verification + paper (TeX/PDF) |
| `ising-perceptron-c80a-26digit` | C_80a | **Ising perceptron / Gardner** bracket, 256-bit Taylor-jet exact intervals, 26 digits |
| `bgw-c16a-80digit` | C_16a | Brezis-Gallouet-Wainger; 360-bit exact **Poisson/Euler-Maclaurin**, 80 digits |
| `gamma-quarter-measure-c7b` | C_7b | Irrationality measure of Γ(1/4), exact interval arithmetic |
| `random-3sat-c52a` | C_52a | C11; 106-bit **interval-ODE + exact rational Perron** verifiers; random 3-SAT threshold ≥ 3.556 |
| `ramsey-k4-multiplicity-c89a`, `diagonal-ramsey-c17a`, `planar-triangle-free-c100a` | C_89a, C_17a, C_100a | **Step graphons**, shallow-tangent bootstrap, spectral planar density |
| `centered-maximal-c47a` | C_47a | Weak-type (1,1) **Hardy-Littlewood maximal operator**; 27,736-witness rational point masses (Zenodo 10.5281/zenodo.25139858) |
| `lebesgue-universal-cover-c13b`, `moser-worm-cover-c13a`, `trefoil-ropelength-c22c` | C_13b, C_13a, C_22c | Convex geometry / knot **ropelength**; Taylor-jet interval verifiers |
| `romanoff-c45a-mod48` | C_45a | **Conditional** mod-12/mod-48 Romanoff upper bound (integer log-bin) |
| `behrend-constant-c4c`, `capset-c4a`, `sarkozy-c4b`, `product-dth-power-density`, `no-three-in-line-c98a`, `bounded-prime-gaps-c88b`, `brun-constant-c81a`, `korenblum-c68a`, `real-sum-product-c84b`, `bhh-tsp-c12a`, `komlos-c24a-*`, `turan-powersum-c42a`, `erdos-max-term-c51a`, `bidisc-bohr-c59a`, `univalent-bloch-c57c`, `sign-uncertainty-c93a`, `c7-shannon-capacity-c9a` | various | Behrend construction, cap-set pivot codes, Furstenberg-Sarkozy, Shannon capacity of C_7 (LP/θ), Komlós discrepancy (cosine-Gaussian dominance), Turán power sums (Newton/telescoping), bidisc Bohr radius (Schur), univalent Bloch (Rouché + quadtree), Fejér-Gaussian sign uncertainty, BHH TSP, etc. |

---

## 3. Law-5 Domain-Stripped Turn-0 Interposition (SOP-19)

Tool: `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "GitHub portal theslyprofessor" --file interpose_text.txt --json` (no `--rag-db`; input = bare-operator summary in `interpose_text.txt`; full output in `interpose_out.json`, schema `aletheia.turn0_interpose.v1`).

**Result: 4/7 pillars hit.**

| Pillar | Score | Matched primitives (terms) | Law-5 verdict |
|---|---|---|---|
| `pure_math_formal` (math0 / quotient-lp / point-charges / incentre) | **8** | `formal_lean_certificate` (formalization, lean 4, native_decide) ×3; `spectral_inertia_duality` (divisor, zeta) ×2; `riemannian_sectional_curvature` (cheeger, interval arithmetic) ×2; `asymptotic_complexity_constructivity` (lower bounds) ×1 | `formal_lean_certificate` = **GENUINE EXACT seam** (see §4c). `spectral_inertia_duality`/`riemannian_sectional_curvature` = **CONDITIONAL** (real operator candidates underneath partly-vocabulary terms: zeta zero-counting, Cheeger/Buser). `asymptotic_complexity_constructivity` = vocabulary-only ("lower bounds"). |
| `architecture_silicon` (HoloSphere / SiliKernels / HoloEmit) | 5 | `fast_transform_fourier_hadamard` (convolution, kernel, spectral) ×3; `recurrent_loop_state_transport` (recurrences); `matrix_sort_hardware_crossover` (matrix multiplication) | **Mostly vocabulary-only false positives.** His NTT/CRT + integer-FFT exact convolution is a *different operator family* than FWHT/Monarch (mod-p NTT vs Hadamard over rings); "matrix multiplication" term comes from dual-matmul exponent recurrences, not hardware matrix sort. Only the exactness-audit culture transferably converges (CONDITIONAL at process level). |
| `optimization_quantization` (SiliQuant / Weft) | 2 | `convex_covering_packing` (covering, lattice) | **Vocabulary-only false positive**: Marton PFR "covering" (additive combinatorics) and lattice-walk "lattice" ≠ convex covering/packing in quantization. |
| `historical_heritage` (Bayt al-Hikma) | 1 | `classical_exact_operators` (divisor) | **Vocabulary-only false positive**: "divisor" comes from divisor-lattice telescoping DP in the Davenport proof. |
| `bio_connectome` (S102) | 0 | — | No hit. Confirm NA. |
| `physical_engineering` (OptiFab) | 0 | — | No hit. Confirm NA. |
| `verification_swarm` (Aletheia) | 0 | — | No hit — notable, since his whole portfolio *is* verification; the `formal_lean_certificate` primitive routed to `pure_math_formal` instead. Process-level convergence with Aletheia CS-28 gate culture exists but was not surfaced by the interposer. |

**Genuine exact-operator seams vs false positives (Law-5 separation):**

- **EXACT:** exact-rational certificate → Lean 4 kernel-checked proof with per-theorem `#print axioms` audit and comparator-checked Challenge/Solution format ⇔ Track S21h `point-charges` exact-rational-witness → pure-`Init` Lean 4.36.0 certificate compiler. Same operator pipeline, same axiom allowlist ([propext, Classical.choice, Quot.sound]).
- **CONDITIONAL (audit required):** (i) Rouché-style exact interval zero-counting on analytically continued zeta-like functions (his C_21b/C_21c) ⇔ `continuum` Schur/Krein/TapTripod analytic-continuation machinery; (ii) Cheeger/Buser spectral-gap transfer (his C_20c) ⇔ `math0`/`continuum` spectral work; (iii) exact-rational LP duality + integrality-gap certification (his C_75a/C_94a/C_96a) ⇔ `quotient-lp` Farkas-peeling toolchain.
- **NO-TRANSFER (vocabulary-only):** FWHT/Hadamard (NTT ≠ FWHT), convex covering/packing, heritage classical operators, hardware matrix-sort crossover, recurrent loop state transport, generic "lower bounds".

---

## 4. Steelman & Convergence Triage (Laws 2, 4; SOP-22/23)

### (a) Verified / reusable theorems & artifacts

| Artifact | Path | Commit | Status |
|---|---|---|---|
| 37 kernel-verified Lean modules | `opt-lean-palomar-2026-12/C_<id>_v<n>/C_<id>_v<n>.lean` + `AXIOMS.txt` + `BUILD.log` | `1cfbe3b9a06c` (2026-12-18) | Zero sorry (comment-level matches only); axioms ⊆ {propext, Classical.choice, Quot.sound} per `#print axioms`; e.g. theorem `PalomarBase.C_53a_v2.c53a_v2_master_certificate` |
| 22 Palomar Challenge/Solution pairs | `palomar-c-*-v2/{Challenge,Solution}.lean`, `comparator.json`, `formalization.yaml` | per-repo latest (2026-12-18/19) | Solution.lean sorry-free; comparator allowlist = 3 standard axioms; CI preflight via `PalomarRegistry/PalomarSubmission` |
| Erdős #539/#425 formalization | `erdos539-425-lean4/Erdos539And425.lean` (111 KB) + `paper/main.tex` | `c9310ae4ec60` | Claims 0 sorry/0 admit/0 custom axiom/0 native_decide (matches only in header comment); includes exact-rational Python cross-verifier `anc/certify_erdos539_425.py` |
| Master certificate archive | `opt-certs-2026-12/C_<id>_v<n>/{verify_*.py, certificate_*.json, README.md}` (865 files) | `246ca22bead4`; upstream-pinned `059163751e40…` | Zero-float, self-AST-checked, planted-error negative controls; 109 merged upstream PRs reference these |
| ~60 standalone zero-float verifiers | one repo per constant (see §2 table) | latest SHAs in §2 | Pure stdlib; dual independent interval engines on flagship repos |
| Zenodo archives | DOIs 10.5281/zenodo.25338546 (concept), .25338528 (preprint), .25139858 (C_47a) | — | Public, citable |
| Preprint with arXiv submission | `product-dth-power-density/wave108k_arxiv_submission.tar.gz` + `main.tex`/`main.pdf` | `758341cee8e3` | Wave-108K product d-th power density bounds |

### (b) Open problems / obstructions we could potentially close

No `sorry`s exist in solution code — the open obstructions are **mathematical**, not formal:

1. **Two-sided gaps on every constant** — all bounds are one-sided improvements; none are tight. Our machinery could attack gap-closure on: C_83a (transfer-operator eigenvalue — `continuum`/`SiliKernels` operator theory could tighten his Collatz-Wielandt bracket), C_21b/C_21c (de Bruijn-Newman — `continuum` analytic continuation), C_20c (KLS/Buser — `math0` Selberg/spectral), C_15b (dual matmul — `math0` Strassen/CAT(0) tensor machinery vs his 54-step scripts), C_75a (subtour-LP gap — `quotient-lp`), C_38a (SAW connective constant — `incentre-lattices`), C_30a (Stanley-Wilf — L^p Minkowski PF, `continuum`).
2. **Conditional bounds awaiting helper constants:** C_53a ≤ 461/142 conditional on c(7)=18 (`davenport-c53a`, `palomar-c-53a-v2`); C_45a Romanoff bound conditional on mod-12/mod-48 hypotheses (`romanoff-c45a-mod48`). Discharging these helpers is a concrete, falsifiable contribution target.
3. **Unreviewed formalizations:** every `formalization.yaml` self-declares `review.status: "unreviewed"` — independent kernel re-verification and review is an open need (SOP-23 opportunity, read-only for now).

### (c) Exact-operator convergences (honest tags)

| Tag | Convergence | Target repos |
|---|---|---|
| **EXACT** | Exact-rational certificate → Lean kernel proof compiler with axiom allowlist + comparator format ⇔ his `opt-lean-palomar-2026-12` / `palomar-c-*-v2` pipeline | `Foundation-0/point-charges` (Track S21h compiler), `Foundation-0/math0` |
| **CONDITIONAL** | Rouché zero-counting on analytically-continued zeta functions, exact high-bit interval enclosures (C_21b/C_21c) ⇔ Schur/Krein/TapTripod analytic machinery | `Foundation-0/continuum` |
| **CONDITIONAL** | Cheeger/Buser spectral-gap transfer with spectral weights (C_20c); Ihara zeta (C_33a) ⇔ spectral graph theory | `Foundation-0/math0`, `Foundation-0/continuum` |
| **CONDITIONAL** | Exact-rational LP duality / integrality-gap / flag-algebra PSD certification (C_75a, C_94a, C_96a) ⇔ Farkas peeling / quotient LP | `Foundation-0/quotient-lp-bounds` |
| **CONDITIONAL** | Tensor-rank-adjacent completion scripts + coarse-word recurrences (C_15b dual matmul) ⇔ Strassen/tensor machinery | `Foundation-0/math0` |
| **NO-TRANSFER** | NTT/CRT & integer-FFT exact convolution vs FWHT/Monarch (different operator family); "covering"/"lattice"/"divisor"/"matrix multiplication" keyword hits | (vocabulary-only per Law 5) |

### (d) Upstream contribution opportunities (SOP-23 — READ-ONLY; nothing posted)

1. **Independent audit/reproduction** of his zero-float verifiers (run `verify_*.py`, check planted-error controls) and of the 37 Lean modules (`lake build` + `#print axioms`) — his own yaml invites review ("unreviewed").
2. **Discharge conditional helpers:** c(7)=18 for C_53a ≤ 461/142; mod-48 Romanoff hypotheses for C_45a.
3. **Gap-closure attacks** on the constants in §4b using our `abc-improved`, `incentre-lattices`, `continuum`, `math0`, DAZE machinery — would land as new bound-improvement PRs to `teorth/optimizationproblems` (he has 109 merged; the ledger is actively maintained, latest merges 2026-12-19).
4. **Cross-formalization:** port his exact-rational certificates into our pure-`Init` Lean compiler toolchain (Track S21h) and vice versa — comparator-format interoperability.

---

## 5. Strike Candidates (falsifiable kill gates)

1. **EXACT — point-charges Lean compiler × his Palomar pipeline.** Ingest one of his exact-rational certificate JSONs (e.g. `opt-lean-palomar-2026-12/C_53a_v2`, commit `1cfbe3b9a06c`) into the Track S21h pure-`Init` Lean 4.36.0 certificate compiler. **Kill gate:** compiler emits a comparator-passing `Solution.lean` proving `c53a_v2_master_certificate` with axioms ⊆ {propext, Classical.choice, Quot.sound}; if it cannot, the seam is dead. Targets: `Foundation-0/point-charges`, `Foundation-0/math0`.
2. **CONDITIONAL — continuum analytic zero-counting × de Bruijn-Newman verifiers.** Reproduce or tighten his C_21c 60-digit lower bound (`davenport-heilbronn-dbn-c21c@2e53142457cf`) or C_21b 50-digit Epstein-zeta enclosure (`epstein-zeta-dbn-c21b@ce21d4e31047`) using Schur/Krein/TapTripod enclosure machinery. **Kill gate:** match his certified digits with our tooling; failure ⇒ NO-TRANSFER. Target: `Foundation-0/continuum`.
3. **CONDITIONAL — math0/quotient-lp × exact-combinatorial optimization certificates.** Independently reproduce his C_15b 54-step dual-matmul verifier (`dual-matmul-c15b@8596083a610f`) with Strassen/tensor tooling, or his C_75a exact-rational subtour-LP gap (`tsp-subtour-c75a@6beb0dd0a8d6`) with quotient-lp Farkas tooling. **Kill gate:** bit-exact reproduction of the certified bound; failure ⇒ vocabulary-only. Targets: `Foundation-0/math0`, `Foundation-0/quotient-lp-bounds`.

---

## 6. Caveats

- Sorry/axiom audit was regex-based over fetched file contents (145 Lean files; `opt-certs-2026-12` sampled at 61 of 517 `.lean` files due to size) — comment-level matches were manually verified for representative files, but a full kernel rebuild (`lake build`) was **not** performed.
- The 109-merged-PR count is from GitHub search API; the profile README's "34" appears stale.
- His blog is a music link aggregator; no math notes/paper lists there (checked 2026-12-19, clean fetch, no CAPTCHA).
- All GitHub interaction was read-only; no issues, PRs, comments, or repo modifications were made.
