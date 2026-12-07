#!/usr/bin/env python3
"""Pass #104 Hyperspheric Fold: Wave-31/32/33 Continuum content into cartography ledgers.
Idempotent: aborts if Pass 104 markers already present. Relative paths only."""
import hashlib, json, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TS = "2026-12-01T00:00:00Z"
DATE = "2026-12-01"

def sha(p): return hashlib.sha256((ROOT/p).read_bytes()).hexdigest()
def append(path, text, marker):
    fp = ROOT/path; cur = fp.read_text(encoding="utf-8")
    if marker in cur: raise SystemExit(f"marker already present in {path}: {marker}")
    if not cur.endswith("\n"): cur += "\n"
    fp.write_text(cur + text, encoding="utf-8", newline="\n")
    print("appended", path)

# hygiene guard on payloads
def clean(s):
    for bad in ["/home/", "gemini", "Gemini", "neon-xhigh", "muse-wonder", "qwen4", "claude -p", "Claude", "grok", "Grok"]:
        assert bad not in s, bad
    return s

GS = sha("scratch/NEON_GRAND_SYNTHESIS_CONTINUUM_WEAVE.md")
HO = sha("scratch/COMPACT_HANDOFF_20261201_CONTINUUM_REVIVAL.md")
DJ = sha("scratch/DOSSIER_J_IFRIM_PINEAU_TATARU_2611_36584.md")
A7 = sha("scratch/NEON_ANALYSIS_7_AQUARIUSLAB.md")

# ---------------------------------------------------------------- portals 324-335
portals = clean(r"""
### Portal 324 — `0thernes` 95-Repo Portfolio (Algebra/Spectral + Geometry/Dynamics Audits, Wave-33)
- **Dossier & Public Portfolios (`isPrivate=false`):** `0thernes` (95-repo portfolio; 61 repos deep-audited in `scratch/NEON_ANALYSIS_3A_0THERNES_ALGEBRA_SPECTRAL.md` [21 algebra/spinor/lattice/spectral, `17/20` pure-`Init`, `0` real `sorry`] and `scratch/NEON_ANALYSIS_3B_0THERNES_GEOMETRY_DYNAMICS.md` [40 geometry/ultrametric/dynamics/atlas]): `octonionica` (`2E8/Leech24`), `barker-hadamard`, `CDTerrace`, `monodromia` (PT-Krein), `coded-pir`, `pauli-contextuality`, `spectral-eclipse`, `ultrametrica` (Bruhat–Tits Schur/monopole), `catalytic-register-frontiers` (`FPS`), `apollonian-sandpile` (`detMat`), `erdos-142` (zero-Choice SoS), `secmesh`.
- **Transfers & Law-5 Obstructions:** Integer lattice/spinor granite feeds `LOCK-C5/C10/C14/C15` and Convergence (A)/(C)/(D)/(E); 6-kernel `VerifyAllDecls`/`NonVacuity` pattern feeds `LOCK-C11`. **Law-5/Legal walls:** `round-square` tautology killed (third-party fork, retained only as negative specimen); `ultrametrica` non-commercial license — clean-room proofs + `N0` citation only, zero vendoring; `unsolved-black-hole-problems` proprietary — zero reuse; 13 mirrored third-party repos never credited to the portfolio owner (`Law-4`).

### Portal 325 — `teorth` (`sendov`, `pfr`, `IEANTN`, `estimates`, Wave-33)
- **Dossier & Public Portfolios (`isPrivate=false`):** `teorth` (28 repos surveyed / 21 audited, `scratch/NEON_ANALYSIS_4_TEORTH_TSOTCHKE.md`): `sendov` (pure-`Init` Kronecker–Bernstein packed positivity), `pfr` (`Fibring.lean` rational polymatroid fibring), `IEANTN` (6-grade + `refuted` evidence lattice, receipt drift), `estimates` (Farkas crossover horizons `N*`), `erdos-guy-selfridge` (`N*=43632`).
- **Transfers & Law-5 Obstructions:** Kronecker–Bernstein defeats the `293,760`-coefficient fold bottleneck (`LOCK-C5`); submodular cross-information `I_h=0` is the exact quotient-peeling commutativity criterion (`LOCK-C2`, Convergence D); spare-bridge cut-vertex drift anchors `LOCK-C11/C9`. **Law-5 wall:** `heegner-stark/Lattice.lean` 2D triangle counting has zero bridge to `LOCK-C5/C10` (`NO_EXACT_BRIDGE`).

### Portal 326 — `tsotchke` (`moonlab`, `eshkol`, Quantum Geometric Tensor, Wave-31/33)
- **Dossier & Public Portfolios (`isPrivate=false`):** `tsotchke` (17 repos surveyed / 16 audited): `moonlab` (`qgt.c`, `chern_fhs.c`: Hermitian `Q = g + (i/2)Omega` over `Q(i)`, Berry leakage), `eshkol` (genuine pure-`Init` `verification/lean-kernel/Typing.lean`; Wave-31 Taylor-tower bridge in `scratch/WAVE31_ESHKOL_TAYLOR_BRIDGE.md`).
- **Transfers & Law-5 Obstructions:** Kähler–Schur `Q(i)` geometry anchors `LOCK-C12` and `STRIKE-2`; pure-`Init` kernel typing anchors `LOCK-C11/C16`. **Law-5 walls:** 4 broken QGT core stubs killed (`connection.c`, `curvature.c`, `calculations.c`, `metric.c`); `EshkolGrothendieck*` bundled-struct vacuity and `blc-memo` classical-axiom leakage killed and kept strictly separated from `Typing.lean`.

### Portal 327 — `facebookresearch/atlas-lean` (Lean `v4.36.0`, Mathlib Atlas, Wave-33)
- **Dossier & Public Portfolios (`isPrivate=false`):** `facebookresearch/atlas-lean` (`v4.36.0`, 46,369 `.lean`, `0` `sorry`, `scratch/NEON_ANALYSIS_5_ATLAS_LEAN.md`): `SelfConcordant`/`OttoVillani`, Autissier `PeriodizedGaussianMonotonicity` (`e^{-pi||x||^2}` self-dual), `DirichletForm`, `HermitianPseudoInverse`, `RationalLPCertificate`, `check_axioms`.
- **Transfers & Law-5 Obstructions:** Tier-B continuum backing for the Tier-A pure-`Init` core (`LOCK-C16`); periodized-Gaussian `pi`-self-duality feeds Convergence (A). **Hard legal wall:** root license carries a no-machine-learning rider and `v1/` is `CC BY-NC 4.0` — 100% clean-room re-proof with `N0` mathematical citation only, zero vendoring, zero training/eval use; agent-reviewed statement-fidelity catches (`OrderTransition`, `SpherePackingDensityFour`) logged for `SOP-23` upstream disclosure.

### Portal 328 — `openai/math` Asymptotic Spectrum of Tensors (+ 8 Siblings, Wave-33)
- **Dossier & Public Portfolios (`isPrivate=false`):** `openai/math` `Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors` (Thm 1.1/1.2, Bregman probing, catalysts, `CAT(0)` crossing, 498 spectral-book files, `scratch/NEON_ANALYSIS_6_ASYMPTOTIC_SPECTRUM_TENSORS.md`) + 8 siblings (`CirculantHadamard`, `AmplitudeDamping`, MUB-7 exact Fourier certificates).
- **Transfers & Law-5 Obstructions:** Constructive Strassen catalyst Positivstellensatz anchors `LOCK-C13` (Convergence B/D); circulant exclusion `n notin {1,4}` forces 16D folds onto Hall classes (`LOCK-C5`); exact-`Q` `CAT(0)` motif `31/16` feeds `LOCK-C4/C14`. **Law-4 wall:** raw research release pending human peer audit — cite only independently re-verified results; positive spectral points never transfer to indefinite Krein operators.

### Portal 329 — `aquariuslab/aquarius` (Schur–Steklov `pi` Galois Descent, Wave-33 Crown Portal)
- **Dossier & Public Portfolios (`isPrivate=false`):** `aquariuslab/aquarius` (Paper 1.7.0 `A0–A19`, 147 Lean 4.35.0 declarations, genuine Mathlib, 4 fidelity seams incl. `A2` false at `u=1`; `scratch/NEON_ANALYSIS_7_AQUARIUSLAB.md`).
- **Transfers & Law-5 Obstructions:** Generalized `A17` to all even `N>=2`: `g_d = 2/(N sin^2(pi d/N))`, Steklov continuum limit `2/(pi^2 d^2)`, and the exact classification **`A_N` Schur-complemented against `Odd` lies in `Q` iff `N in {2,4,6,8,12}`** (`N=12` unique maximal Galois-descent ring) — Directives I+II, `LOCK-C1/C4`, `STRIKE-0`. **Legal wall:** missing `LICENSE.md` — zero vendoring; 5 `SOP-23` upstream items `UP-1..5` incl. the verified `A2 u=1` fix.

### Portal 330 — `arXiv:2611.36584v1` Ifrim–Pineau–Tataru, 3D Nonlocalized Gravity Waves (Wave-33)
- **Dossier (`scratch/DOSSIER_J_IFRIM_PINEAU_TATARU_2611_36584.md`):** *Rough global solutions for 3D gravity waves with nonlocalized data* (2026-11-26; TeX 32,288 lines / 1,364,377 B; 131-entry section hierarchy; 152 theorem-class environments: 20 theorems, 35 propositions, 53 lemmas, 11 corollaries, 10 definitions, 20 remarks, 3 conjectures; zero companion code). First critical-threshold local well-posedness for a genuinely quasilinear dispersive flow (`1/12` above scaling at `n=3`, scale-invariant Besov at `n>=5`) and first water-wave global result assuming neither high regularity nor localization, via (a) layered paradifferential expansion, (b) translation-averaged bilinear bounds, (c) paratransported symbols / paracontrolled functions, (d) advected interaction Morawetz transport handling.
- **Transfers & Law-5 Obstructions:** Directive-I exemplar: non-discrete paradifferential/jet structure behind bounded frequency projections, interposing against `LOCK-C4` (`k`-jet towers) and `LOCK-C3` at the statement level only. **Law-5 wall:** analytic PDE at Mathlib scale — no pure-`Init` pinnability claimed; arXiv v1 un-refereed, held at `N0` citation grade pending independent audit (`Law-4`).

### Portal 331 — `arXiv:2611.32334v3` Hadwiger Covering in Three Dimensions (Wave-32)
- **Dossier (`scratch/WAVE32_LATTICES_CIRG_ARXIV_EXCAVATION.md` §1.1):** *Hadwiger's Covering Conjecture in Three Dimensions* (v3 2026-11-27, `CC BY 4.0`, 20 pp): every compact convex `K` in `R^3` with nonempty interior is covered by 8 strictly smaller homothets (`c(K)<=8=2^3`), sharp for affine cubes; ancillary Lean bundle (29 `.lean`, 15,025 lines, zero `sorry`, stock Mathlib) with an 18-line zero-custom-definition challenge surface.
- **Transfers & Law-5 Obstructions:** Covering-vs-packing finite-shell geometry interposes with `LOCK-C10` (`V720`/`V120`); challenge/comparator statement separation feeds `LOCK-C11`. **Law-5 wall:** `2^d` remains conjectural for `d>=4` (only `(4-eps)^d` known in general) — no dimensional extrapolation; Mathlib proof does not enter the pure-`Init` core.

### Portal 332 — `cirg.org/statements/1/` (Lattice-Claim Assessment, Wave-32)
- **Dossier (`scratch/WAVE32_LATTICES_CIRG_ARXIV_EXCAVATION.md` §1.2):** Independent statement assessing the galactic quasi-polynomial quantum module-lattice algorithm as asymptotically real yet `>2^1000` quantum operations from deployed parameter sets.
- **Transfers & Law-5 Obstructions:** Durable value is the finite-regime obstruction discipline itself (asymptotic claim vs concrete crossover horizon, `LOCK-C9`) — not the quantum algorithm (provable finite-regime obstruction). No `N2` claim made by the excavation (`Law-4`).

### Portal 333 — `anthropics/formal-math` (`lattices/` + Siblings, Wave-32)
- **Dossier & Public Portfolios (`isPrivate=false`):** `anthropics/formal-math` (4,328 files / 894,633 lines of Mathlib formalization of four new lattice papers; siblings `3sum-apsp/`, `eth/`, `vp-vnp/`, `zeta23/`; `scratch/WAVE32_LATTICES_CIRG_ARXIV_EXCAVATION.md` §1.3–§4).
- **Transfers & Law-5 Obstructions:** Three exact operators transfer at statement level — CVP/BDD decoding, dual-lattice Gaussian flatness/smoothing (`LOCK-C10`), successive-minima / slope-filtration bounds — plus the Challenge/Comparator pattern (`LOCK-C11/C16`). **Law-4/5 walls:** raw research pending full human peer audit (cite only re-verified results); galactic thresholds (`n>=2^29`) barred from finite claims; Mathlib barred from the pure-`Init` core.

### Portal 334 — `Proven-Commons/proving-grounds` (Wave-31)
- **Dossier & Public Portfolios (`isPrivate=false`):** `Proven-Commons/proving-grounds` (`kexpr-v3`, `PGKernel`; `scratch/WAVE31_PROVING_GROUNDS_EXCAVATION.md` + `scratch/WAVE31_PROVING_GROUNDS_DAG.json`): verified `T4c1` vacuity hole in `CheckStatement.peel` and `0/4,651` pinned statements at audit time.
- **Transfers & Law-5 Obstructions:** Non-vacuity kernel discipline anchors `LOCK-C11` and `STRIKE-6` (two-sided non-vacuous reduction hypergraph). **SOP-23:** two high-priority upstream PRs specified (vacuity-hole fix with `R4/R5/R6` rejection fixtures; clean-room AST axiom gate + first pinned statement batch) — gated on independent blinded verification, nothing filed by this fold.

### Portal 335 — `SOP-23` / `CS-32` Codification & Continuum Grand Synthesis (Wave-33)
- **Codification:** `SOP-23` (alias `CS-32`): Mandatory Reciprocal Upstream Contribution to Originating Public Repos — every verified catch receives a respectful, toolchain-matched, license-compliant upstream PR or constructive issue, strictly after independent blinded verification; plugin rule/skill files validated under the 24,000 B caps; propagation PR into `Foundation-0/aletheia` still owed.
- **Grand Synthesis (`scratch/NEON_GRAND_SYNTHESIS_CONTINUUM_WEAVE.md`):** Reconciles the canonical `LOCK-C1..C16` registry, the five multi-portal convergences (A)–(E), the `Portal x/pi` exact-invariant vs provable-defect table, the consolidated kill list, ranked `STRIKE-1..6`, and the 12-repo `SOP-23` upstream plan; with `STRIKE-0` (Portal 329) added as Wave-33 crown entry. **Law-4:** `N2` tags barred until each strike's named prior-art check clears.
""")
append("cartography/frontier_portals.md", portals, "Portal 324")

# ---------------------------------------------------------------- queue STRIKE-0..6 as EXP-Q118a..g
q = clean(r"""| **`EXP-Q118a` (`STRIKE-0`)** | `2026-12-01` | **Wave-33 Continuum Crown (`Portal 329` × Directive I × Directive II `Portal x/pi` × `LOCK-C1/C4`, `Law-4: N1-pending-prior-art`):** Pure-`Init` Lean `4.36.0` (`[propext, Quot.sound]`, zero classical axioms) + zero-shared-code exact-`Q` oracle proof of the All-Even-`N` Schur–Steklov-`pi` Galois-Descent Theorem: `A_N` Schur-complemented against `Odd` is rational iff `N in {2,4,6,8,12}` (`N=12` row `[109/21, -8/7, -8/21, -2/7, -8/21, -8/7]`, sum `N^2/4`, Steklov limit `2/(pi^2 d^2)`). **Kill gate:** any classical-axiom leak; oracle/Lean disagreement on any even `N<=24`; `N=12` row or sum mismatch. **SOP-23 upstream:** `aquariuslab/aquarius` (generalization + verified `A2 u=1` fix, `UP-1..5`; zero vendoring, missing license). | `scratch/NEON_ANALYSIS_7_AQUARIUSLAB.md` -> `Foundation-0/continuum` | CPU-only (`Lean 4.36.0` + `3x -I`) | **`QUEUED (WAVE-33 POD-0)`** |
| **`EXP-Q118b` (`STRIKE-1`)** | `2026-12-01` | **Wave-33 Rank #1 (Directives I+II × `LOCK-C5/C10`, `Law-4: N2-barred-pending-Venkov/covering prior-art`):** All-`n` Cauchy–Born 4-design Zener isotropy (`A(D_n)=2/(n-2)`, `A(E_8)=A(Leech24)=1`), Kronecker–Bernstein 5-Hall-class `F_16 -> Lambda_16` classification, exact global `V720` covering, and `V120` irrational `pi`-defect (`4y^2+2y-11=0` non-monic => covering angle over `pi` irrational, vs packing `1/10`). **Kill gate:** classical-axiom leak; compressed Bernstein cert `>=30 s` or `<10x`; all 5 Hall classes fail (pivot to all-Hadamard 16D no-go); any `V720` vertex beats `13.8923°` (publish true radius). **SOP-23 upstream:** portfolio lattice/Hadamard repos (6-file contract), `teorth/sendov` benchmark note. | `scratch/NEON_GRAND_SYNTHESIS_CONTINUUM_WEAVE.md` §4 -> `Foundation-0/{incentre-lattices,continuum,math0}` | CPU-only (`Lean 4.36.0` + `3x -I`) | **`QUEUED (WAVE-33 POD-A)`** |
| **`EXP-Q118c` (`STRIKE-2`)** | `2026-12-01` | **Wave-33 Rank #2 (Directives I+II × `LOCK-C1/C12/C7`, `Law-4: Tian prior-art check FIRST`):** Cleared-denominator `Q(i)` Kähler–Schur SOS uncertainty, singular dark-mode Berry-leakage associator, universal `n×n` `CholeskyDD`, Gate-5 `PTKrein` functor vs `EP2` rupture. **Kill gate:** classical-axiom leak; no `4×4 Q(i)` singular Gram witness with nonzero leakage; `CholeskyDD` `>60 s` at `n=16`; Tian (2004–2010) already states the leakage formula (downgrade sub-claim to `N1`). **SOP-23 upstream:** `tsotchke` QGT bug-report issue + exact test vectors; Ramsey-result verifier note. | Grand Synthesis §4 -> `Foundation-0/{continuum,math0,cave-expedition}` | CPU-only (`Lean 4.36.0` + `3x -I`) | **`QUEUED (WAVE-33 POD-B)`** |
| **`EXP-Q118d` (`STRIKE-3`)** | `2026-12-01` | **Wave-33 Rank #3 (Directives I+II × `LOCK-C14/C4/C3`, `Law-4: N0/N1 baseline named`):** Clean-room Bruhat–Tits Schur RG dichotomy (`rho<p` continuum limit vs `rho>=p` pinch), `k`-jet Krawczyk–Bareiss Morse rigidity, global curved conic Bregman boundary, exact-`Q` `CAT(0)` motif `31/16`. **Kill gate:** pre-Lean exact oracle deviates from `4/(R_root+R_eff)` at any `p in {2,3,5}, n in {2,3,4}`; any line copied from the non-commercial ultrametric source; Bernstein fails strict sign on width-`1/8` conic patch. **SOP-23 upstream:** math-discussion-only correspondence (license separation); `tsotchke/eshkol` Taylor-model vectors. | Grand Synthesis §4 -> `Foundation-0/{continuum,math0,point-charges}` | CPU-only (`Lean 4.36.0` + `3x -I`) | **`QUEUED (WAVE-33 POD-C)`** |
| **`EXP-Q118e` (`STRIKE-4`)** | `2026-12-01` | **Wave-33 Phase-2 (Directive I × `LOCK-C13/C6/C1`, `Law-4: Strassen/SBS/e-process N0`):** Constructive finite-catalyst Strassen Positivstellensatz, zero-log 3-regime decoherence/broadcast/catalysis separation, anytime-valid rational `BetTree` period-`p` DSI. **Kill gate:** null hitting rate `>5%` at `T=20` over 1,000 surrogates; period-3 detection power `<0.90`; classical-axiom leak. **SOP-23 upstream:** `openai/math` verification report (independently re-verified results only); portfolio catalysis/contextuality repos. | Grand Synthesis §4 -> `Foundation-0/{fractals,continuum,quotient-lp-bounds}` | CPU-only (`Lean 4.36.0` + `3x -I`) | **`QUEUED (WAVE-33 PHASE-2)`** |
| **`EXP-Q118f` (`STRIKE-5`)** | `2026-12-01` | **Wave-33 Algebraic Bundle (Directive I × `LOCK-C2/C7/C8a/C15`, `Law-4: N1 bundle, named N2 candidates only`):** All-`beta` `Q[q]` Boltzmann lumpability rigidity + constant-shift tropical obstruction, polymatroid-fibring peeling commutator + `W_1` distortion bound, all-`N>=11` `SA_2 = 4N/7` Frobenius tiling, integral CAR/Pascal unimodularity (char-free). **Kill gate:** any base case `N in {13,15..21}` exceeds `4N/7`; Pascal falls back to finite `decide`; peeling bound fails on any of 50 synthetic graphs. **SOP-23 upstream:** `teorth/pfr` abstraction note; portfolio `erdos-142` tiling contribution. | Grand Synthesis §4 -> `Foundation-0/{quotient-lp-bounds,bayt-al-hikma,math0,continuum}` | CPU-only (`Lean 4.36.0` + `3x -I`) | **`QUEUED (WAVE-33 FAST-TRACK, 5A FIRST)`** |
| **`EXP-Q118g` (`STRIKE-6`)** | `2026-12-01` | **Wave-33 Meta-Observer Shield (Directive I meta × `LOCK-C11/C7/C9/C16`, `Law-4: N1 architecture`):** Two-sided non-vacuous reduction hypergraph (`T4c1` cut-closure + cut-vertex drift iff), six-kernel + AST axiom audit engine, constructive Farkas horizon `N*`, Tier-A→Tier-B bridge contract, first 4 live `formal-claims-audit` verdicts. **Kill gate:** hypergraph disagrees with the 10-node evidence fixture on any edge; AST gate accepts a forged unsafe stub; `FarkasHorizon` fails Karatsuba/`43632` certification. **SOP-23 upstream:** `Proven-Commons/proving-grounds` PRs #A/#B; `teorth/IEANTN` drift proof; `facebookresearch/atlas-lean` statement-fidelity issue (zero vendoring). | Grand Synthesis §4 -> `Foundation-0/{formal-claims-audit,cave-expedition,aletheia,continuum}` + `Proven-Commons/proving-grounds` | CPU-only (`Lean 4.36.0` + `3x -I`) | **`QUEUED (WAVE-33 POD-D ZERO-INSIGHT FAST-TRACK)`** |
""")
append("cartography/EXPERIMENTATION_QUEUE.md", q, "EXP-Q118a")

# ---------------------------------------------------------------- atlas 6.117
atlas = clean(r"""
### 6.117 Pass 104 Wave-31/32/33 Continuum Fold (`LOCK-C1..C16`, Convergences (A)–(E), `Portal x/pi` Invariants & Defects)

- **Canonical Lock Registry (`LOCK-C1..C16`, reconciled — one unambiguous index set):** `C1` Krein–Schur congruence & singular dark-mode associator; `C2` emergence-defect stability, quotient-peeling order & `Q[q]` Boltzmann rigidity; `C3` curved Bregman–Fisher–Rao falsifier boundary (`E_cone`); `C4` `k`-jet Krawczyk–Bareiss Morse rigidity & holonomy limit; `C5` all-`n` elastic collapse, 4-design Zener isotropy & spinor-fold classification; `C6` blind decoherence vs readable records & zero-log multi-scale DSI; `C7` projected spectral-inertia sharpness, moment collapse & statement fidelity; `C8` heritage exact-operator functors & global field closure; `C9` galactic-horizon crossover varieties `N*(k)`; `C10` finite-shell covering-vs-packing & dual-lattice Gaussian flatness; `C11` two-sided non-vacuous reduction hypergraphs & receipt drift; `C12` Hermitian Kähler–Schur geometry & PT-Krein dark modes; `C13` constructive Strassen catalyst Positivstellensatz & 3-regime catalysis; `C14` `p`-adic Bruhat–Tits holographic Schur RG; `C15` characteristic-`p`→`Z` carry-cocycle trichotomy; `C16` Tier-A pure-`Init` core → Tier-B Mathlib bridge.
- **Five Multi-Portal Convergences:** (A) `pi`-denominator sphere/Gaussian/lattice duality & spinor-fold rigidity (`C5,C10`); (B) Cave dark-mode projection, Kähler–Schur, PT-Krein & catalysts (`C1,C6,C12,C13`); (C) curved geometry, `k`-jets, ultrametric Schur RG & Morse rigidity (`C3,C4,C14`); (D) zero-log scale invariance, polymatroid fibring & exact Positivstellensatz (`C2,C6,C7,C9`); (E) constructive multi-kernel verification, non-vacuity & Tier-A→Tier-B bridge (`C7,C11,C16`). Each is a collision of 5–6 independent portals on one exact operator (Grand Synthesis §1.2); curvature vocabularies (Amari `e`-curvature, discrete `W_1`, Alexandrov `CAT(0)`) remain strictly typed apart (`Law-5` firewall).
- **`Portal x/pi` Exact Invariants (rational under `pi`-denominator normalization):** sphere-unit Zador `1/(d+2)`; Hopf `S^3` Haar cell measures `1/N`; periodized-Gaussian self-duality (`e^{-pi||x||^2}` fixed by Fourier transform); Berry/FHS Chern integer `(1/2pi)∬Omega in Z`; 4-design Zener ratio `alpha/beta = 3` (`A=1`); Fermi-crossing `A/pi^2 = 1/12`; multinomial-TV residues in `Q(sqrt3)` after cancelling `1/pi`; **Schur–Steklov Galois descent: `A_N` Schur-complemented against `Odd` is in `Q` iff `N in {2,4,6,8,12}`** (Portal 329, `STRIKE-0`).
- **`Portal x/pi` Provable Defects (irrational — the boundary of Directive II):** **`V120` covering angle: `y = 2cos(2 theta_cov) = (3sqrt5-1)/4` obeys non-monic `4y^2+2y-11=0`, hence `theta_cov/pi notin Q`, while packing `theta_pack/pi = 1/10 in Q`** (rational-vs-irrational `pi`-defect separating covering from packing, `C10`); regular-tetrahedron dihedral `arccos(1/3)/pi notin Q` (Dehn obstruction in 3D mean width, Portal 331 adjacency); non-cyclotomic Björck phase; positional base-`pi`, Bessel zeros and odd zeta values permanently outside rational cancellation. Structural separation: `p`-adic Haar measure carries zero `pi` (`C14`).
- **Kill list & legal firewalls folded:** vacuous moonshine/struct-field specimens, 4 broken QGT stubs, lexical Schur/Radon collisions, curvature conflations, codec/ML-wrapper `NO_EXACT_BRIDGE` items; license walls (no-ML rider + `CC BY-NC` tree, non-commercial ultrametric source, proprietary atlas, missing-license crown portal) all resolve to clean-room re-proof + `N0` citation only.
- **Wave-31/32 anchors:** `Proven-Commons/proving-grounds` `T4c1` vacuity hole (`C11`); Wave-32 lattice operators (CVP/BDD, Gaussian flatness, slope filtrations) and Hadwiger-3D covering (`C10`); galactic-claim finite-regime obstruction discipline (`C9`); Ifrim–Pineau–Tataru paradifferential layers as Directive-I statement-level interposition only (`C4`, `N0` grade).
""")
append("cartography/UNIFIED_OPERATOR_ATLAS.md", atlas, "6.117 Pass 104")

# ---------------------------------------------------------------- unlock §20
unlock = clean(r"""
## 20. Pass 104 Hyperspheric Fold Frontier (Wave-31/32/33 Continuum Revival, `LOCK-C1..C16`, `STRIKE-0..6`, `SOP-23`/`CS-32`)

Canonical lock registry `LOCK-C1..C16` and convergences (A)–(E) are recorded in `UNIFIED_OPERATOR_ATLAS.md` §6.117; queue preregistrations are `EXP-Q118a..g`. Every card below requires the exact-`Q` oracle kill-gate to pass **before** Lean compilation, and blinded independent verification before any `SOP-23` upstream submission or `N2` tag (`Law-4`).

| Depth / Rank | `SOP-22` Class | Unlock Card (`S -> M -> D` / Target) | Locks | Falsifiable Stage-1 / Release Kill Gate |
|---|---|---|---|---|
| `D1 #0` | `U-2,U-4` | **`STRIKE-0` Schur–Steklov `pi` Galois descent (`EXP-Q118a`) -> `Foundation-0/continuum` + `SOP-23` crown-portal upstream** | `C1,C4` | `KILL_IF`: classical-axiom leak, oracle/Lean disagreement (even `N<=24`), or `N=12` row/sum mismatch |
| `D1 #1` | `U-2,U-4` | **`STRIKE-1` 4-design Zener + `V120` `pi`-defect + `V720` covering + `F_16` Hall classification (`EXP-Q118b`)** | `C5,C10` | `KILL_IF`: Bernstein cert `>=30 s`/`<10x`; all-Hall failure pivots to 16D no-go; beaten `V720` vertex publishes true radius |
| `D1 #2` | `U-1,U-4` | **`STRIKE-2` `Q(i)` Kähler–Schur SOS + Berry leakage + `CholeskyDD` + Gate-5 functor (`EXP-Q118c`)** | `C1,C12,C7` | `KILL_IF`: no nonzero-leakage singular witness; `>60 s` at `n=16`; prior-art hit downgrades to `N1` |
| `D1 #3` | `U-1,U-3` | **`STRIKE-3` Bruhat–Tits RG dichotomy + `k`-jet rigidity + conic Bregman (`EXP-Q118d`)** | `C14,C4,C3` | `KILL_IF`: pre-Lean oracle deviates from resistance law; any copied non-commercial line; Bernstein sign failure |
| `D2 #4` | `U-1,U-5` | **`STRIKE-4` Strassen catalysis + 3-regime bath + `BetTree` DSI (`EXP-Q118e`)** | `C13,C6,C1` | `KILL_IF`: surrogate hitting rate `>5%`; detection power `<0.90`; axiom leak |
| `D2 #5` | `U-2,U-4` | **`STRIKE-5` Boltzmann/peeling/`4N/7`/CAR algebraic bundle (`EXP-Q118f`)** | `C2,C7,C8a,C15` | `KILL_IF`: base case exceeds `4N/7`; finite-`decide` fallback; peeling bound failure |
| `D1 #6` | `U-4,U-5` | **`STRIKE-6` Non-vacuous hypergraph + `FarkasHorizon` + Tier-A→B bridge + 4 live verdicts (`EXP-Q118g`)** | `C11,C7,C9,C16` | `KILL_IF`: fixture edge disagreement; forged-stub acceptance; horizon certification failure |
| `D2 #7` | `U-4` | **`SOP-23`/`CS-32` propagation PR into `Foundation-0/aletheia` + 12-repo upstream plan (Grand Synthesis §7)** | `C11,C16` | `KILL_IF`: any upstream item filed before blinded verification, license/toolchain mismatch, or vendored code across a legal wall |

**Exact invariants carried as frontier anchors:** `A_N` Galois-descent set `{2,4,6,8,12}` (`N=12` maximal ring); `V120` split `theta_pack/pi = 1/10 in Q` vs `theta_cov/pi notin Q` (`4y^2+2y-11=0`); Zador `1/(d+2)`; Chern `(1/2pi)∬Omega in Z`; Zener `alpha = 3 beta`.
""")
append("cartography/UNLOCK_FRONTIER.md", unlock, "## 20. Pass 104")

# ---------------------------------------------------------------- audit log
audit = clean(f"""
### Pass #104 Wave-33 Preregistration & `SOP-23` / `arXiv:2611.36584v1` Fold (`{DATE}`, `ext-pass104-fold`)

| Audit ID | Date/Time | Author | Target / Claim | Gates Tested | Oracle Class | Novelty | Verdict | Script / Evidence |
|---|---|---|---|---|---|---|---|---|
| **AUDIT-P104-W33-PREREG** | {DATE} | `ext-pass104-fold` (single-agent, CPU-only, zero GPU) | Preregistration (zero-HARKing lock) of Wave-33 Continuum strikes `STRIKE-0..6` as `EXP-Q118a..g`, each with frozen theorem scope, exact-`Q` oracle-first sequencing, R5 must-fail controls, kill gates, `Law-4` tags and `SOP-23` upstream targets; canonical `LOCK-C1..C16` registry; convergences (A)–(E); `Portal x/pi` invariants (`A_N` Galois descent `N in {{2,4,6,8,12}}`) and defects (`V120`: `theta_pack/pi=1/10` vs `theta_cov/pi` irrational via `4y^2+2y-11=0`) | Preregistration lock; schema/tail inspection of all six ledgers before append; hygiene scan of payloads | `exact` (documentary) | `N1` fold; strike `N2` tags barred pending named prior-art checks | **`PREREGISTERED`** (no strike executed by this fold) | `scratch/NEON_GRAND_SYNTHESIS_CONTINUUM_WEAVE.md` SHA-256 `{GS}`; `scratch/COMPACT_HANDOFF_20261201_CONTINUUM_REVIVAL.md` SHA-256 `{HO}`; `scratch/NEON_ANALYSIS_7_AQUARIUSLAB.md` SHA-256 `{A7}`; fold script `scratch/fold_pass104.py` |
| **AUDIT-P104-SOP23-36584** | {DATE} | `ext-pass104-fold` (single-agent, CPU-only, zero GPU) | (i) `SOP-23`/`CS-32` codification receipt: reciprocal upstream contribution mandatory post-verification, 12-repo plan, propagation PR into `Foundation-0/aletheia` still owed (not filed here); (ii) `arXiv:2611.36584v1` dossier intake: 3D nonlocalized gravity waves, 152 theorem-class environments (20 thm / 35 prop / 53 lemma / 11 cor / 10 def / 20 remark / 3 conj), 131 sections, critical-Besov global result, zero companion code | Dossier header/abstract/count verification against source file; `N0` grade assignment (un-refereed v1, no pure-`Init` pinnability claimed) | `exact` (documentary) | `N0` | **`RECORDED`** | `scratch/DOSSIER_J_IFRIM_PINEAU_TATARU_2611_36584.md` SHA-256 `{DJ}`; Portal 330; Portal 335 |
""")
append("verification/AUDIT_LOG.md", audit, "AUDIT-P104-W33-PREREG")

# ---------------------------------------------------------------- value ledger
p = ROOT/"cartography/VALUE_CAPTURE_LEDGER.json"
d = json.loads(p.read_text(encoding="utf-8"))
assert d["schema"] == "aletheia.value_capture.v1.2.45" and "pass104_fold_registry" not in d
strikes = {
 "EXP-Q118a": ("STRIKE-0 Schur-Steklov pi Galois descent N in {2,4,6,8,12} (LOCK-C1/C4) -> Foundation-0/continuum; SOP-23: aquariuslab/aquarius UP-1..5."),
 "EXP-Q118b": ("STRIKE-1 4-design Zener + V120 pi-defect + V720 + F16 Hall (LOCK-C5/C10) -> Foundation-0/{incentre-lattices,continuum,math0}."),
 "EXP-Q118c": ("STRIKE-2 Q(i) Kahler-Schur SOS + Berry leakage + CholeskyDD + Gate-5 (LOCK-C1/C12/C7) -> Foundation-0/{continuum,math0,cave-expedition}."),
 "EXP-Q118d": ("STRIKE-3 Bruhat-Tits RG + k-jet rigidity + conic Bregman (LOCK-C14/C4/C3) -> Foundation-0/{continuum,math0,point-charges}."),
 "EXP-Q118e": ("STRIKE-4 Strassen catalysis + 3-regime bath + BetTree DSI (LOCK-C13/C6/C1) -> Foundation-0/{fractals,continuum,quotient-lp-bounds}."),
 "EXP-Q118f": ("STRIKE-5 Boltzmann/peeling/4N7/CAR bundle (LOCK-C2/C7/C8a/C15) -> Foundation-0/{quotient-lp-bounds,bayt-al-hikma,math0,continuum}."),
 "EXP-Q118g": ("STRIKE-6 non-vacuous hypergraph + FarkasHorizon + Tier-A/B bridge (LOCK-C11/C7/C9/C16) -> Foundation-0/{formal-claims-audit,cave-expedition,aletheia,continuum} + Proven-Commons/proving-grounds."),
}
for k, desc in strikes.items():
    d["queue_items"][k] = {
        "assigned_workers": "ext-pass104-fold (preregistration) -> QUEUED Wave-33",
        "lane": "CPU", "prereg_id": k,
        "queue_status": f"Wave-33 Continuum preregistered Pass #104: {desc}",
        "smith_ev_cost_q": "UNRANKED_PASS104_PREREG",
        "status": "QUEUED_ACTIVE",
        "url_or_ref": f"cartography/EXPERIMENTATION_QUEUE.md#{k}",
    }
d["pass104_fold_registry"] = {
    "archival_target": "Foundation-0/aletheia-corpus (Rule-8, coordinator-push; staged locally, NOT pushed by this fold)",
    "convergences": ["(A) pi sphere/Gaussian/lattice + spinor-fold (C5,C10)", "(B) dark-mode/Kahler-Schur/PT-Krein/catalysts (C1,C6,C12,C13)", "(C) curved/k-jet/ultrametric RG (C3,C4,C14)", "(D) zero-log/polymatroid/Positivstellensatz (C2,C6,C7,C9)", "(E) multi-kernel verification/non-vacuity/Tier-A-B (C7,C11,C16)"],
    "execution_mode": "cpu_only_fold_p104_single_agent",
    "lock_registry": "LOCK-C1..C16 (UNIFIED_OPERATOR_ATLAS.md 6.117)",
    "new_queue_items_registered": sorted(strikes),
    "pass": 104,
    "portal_x_pi_defects": ["V120 theta_cov/pi irrational (4y^2+2y-11=0) vs theta_pack/pi=1/10", "arccos(1/3)/pi irrational (Dehn)", "non-cyclotomic Bjorck phase"],
    "portal_x_pi_invariants": ["A_N Odd-Schur in Q iff N in {2,4,6,8,12}", "Zador 1/(d+2)", "Chern (1/2pi) int Omega in Z", "Zener alpha=3 beta", "Fermi A/pi^2=1/12"],
    "portals_registered": [324,325,326,327,328,329,330,331,332,333,334,335],
    "registered_utc": TS,
    "sop23": "SOP-23/CS-32 codified; 12-repo upstream plan; propagation PR into Foundation-0/aletheia owed (not filed)",
    "source_sha256": {
        "compact_handoff_20261201": HO, "dossier_j_2611_36584": DJ,
        "grand_synthesis_continuum_weave": GS, "neon_analysis_7_aquariuslab": A7,
    },
    "wave31_portals": ["Proven-Commons/proving-grounds (T4c1 vacuity, Portal 334)", "tsotchke/eshkol Taylor-tower bridge (Portal 326)"],
    "wave32_portals": ["arXiv:2611.32334v3 Hadwiger-3D (Portal 331)", "cirg.org/statements/1/ (Portal 332)", "anthropics/formal-math lattices/ (Portal 333)"],
    "wave33_portals": ["0thernes 95-repo portfolio (324)", "teorth (325)", "tsotchke (326)", "facebookresearch/atlas-lean (327)", "openai/math asymptotic spectrum (328)", "aquariuslab/aquarius (329)", "arXiv:2611.36584v1 Ifrim-Pineau-Tataru (330)", "SOP-23/CS-32 + Grand Synthesis (335)"],
}
d["last_updated"] = TS; d["updated_utc"] = TS; d["version"] = "1.2.98"
payload = json.dumps(d, indent=2, sort_keys=True) + "\n"
clean(payload[payload.find('"pass104'):payload.find('"pass104')+4000])  # hygiene on new block (best effort)
tmp = p.with_suffix(".json.tmp"); tmp.write_text(payload, encoding="utf-8", newline="\n")
json.loads(tmp.read_text(encoding="utf-8")); tmp.replace(p)
print("ledger", d["version"], "queue=", len(d["queue_items"]), "tracks=", len(d["tracks"]))
