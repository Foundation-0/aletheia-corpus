# NANO EXCAVATION RECEIPT — `Cyphrme/factoring-trust` (PORTAL-1008)

| # | Field | Value |
| :--- | :--- | :--- |
| 1 | Portal | `https://github.com/Cyphrme/factoring-trust` (public, 12★, created 2026-07-24, updated 2026-12-28) |
| 2 | Title | *Factoring Trust: An Exact Representation of Verification* — Lean 4 mechanization + LMCS manuscript (`factoring-trust.pdf`) |
| 3 | Core result | Under grants (cohesion of commitment map κ along growth + faithful verifier), error-free verification with unbounded certificates factors uniquely as **D ∩ C ∩ M** (determination, certifiability-given-context, monotonicity) |
| 4 | Impossibility faces | Each failed condition = one Boolean-cube face: CAP collision/indistinguishability obstruction, Kleene / Rice–Shapiro Σ⁰₁ boundary, EON trilemma |
| 5 | Secondary results | Eight-setting representation w/ Boolean rank three; Δ⁰₁ completeness; monotone reflector ◆ + adjoint asymmetry + no-best-repair; monimographs (erasure-free = append-only); down-linearity iff for transparency logs |
| 6 | Repo stats | 13 branches (all `paper/*`/`campaign/*` merged into `master`), tags rc1–rc3, **1 open PR** (tyrauber: CI GitHub Actions), **0 issues, 0 releases** |
| 7 | License | Apache-2.0 (Lean code) + CC BY 4.0 (manuscript); GitHub metadata shows "Other" |
| 8 | Lean stack | leanprover/lean4:v4.29.1, lake, mathlib v4.29.1; ranks Core/Log/Evidence (Mathlib-free) + Effective (Mathlib) + Checks (audit gates); 1071 jobs, zero warnings claimed |
| 9 | Author graph (SOP-10) | 30 public repos: Coz cryptographic JSON spec (134★) + 7 Coz siblings, eml/malt/NaryMerkleTree append-only logs, Ed25519Tool (32★), FileVer, ext, Cyphr |
| 10 | Link DAG (SOP-18) | Depth-1: slsa.dev, USENIX'15 Melara (Certificate Transparency), TARK'13 Halpern, SEP logic-justification, Chase–Meiklejohn 2016, Barbosa et al. 2024, Cover–Thomas 2006; depth-2: author's Coz/eml/malt ecosystem |
| 11 | SOP-19 interposition | **4/7 pillars**: pure_math_formal=3, verification_swarm=2, bio_connectome=1, physical_engineering=1; RAG gate `EXACT_OPERATOR_VERIFIED` |
| 12 | Top RAG hits | `Foundation-0/ramanujan`, track-s22b (odd perfect/cyclotomic), track-s166 (Aletheia CS-27..29), track-s237 (f0-ramsey-psd), track-s85, track-s110 |
| 13 | Vacuities/bugs | No `sorry` in Lean sources; scope gaps: polynomial stratum = future work, coupled (x,z)-transitions excluded, Merkle binding cited-not-mechanized; license metadata mismatch |
| 14 | **H4 class** | **H4-CLEAN** (pure math / computability / order topology / formal verification — zero ML/LLM/quant content) |
| 15 | Route | Deep analysis + Why-Peel + Lean/proofs → **`claude-opus-5-6`** |
| 16 | Law-5 convergence | Commitment/cohesion ↔ Merkle consistency proofs; determination ↔ factoring through projection π; certifiability ↔ Σ⁰₁ witness predicates (our exact-certificate compilers); monimograph ↔ append-only log tracks |
| 17 | Upstream PR candidates | Polynomial stratum instance; mechanize Merkle consistency-binding; down-linearity generalization — **hold for PI sign-off** |
| 18 | Receipt artifacts | This file + `INTERPOSE_FACTORING_TRUST.json` (same dir); cartography appended as PORTAL-1008 |

---

## 1. Portal Identity (SOP-9)

- **Repo**: `Cyphrme/factoring-trust` — "An Exact Representation of Verification". Public, `isPrivate=false`, default branch `master`, 12 stargazers.
- **Branches (13)**: `master`, `pub-prep`, `paper/draft`, `paper/connectives`, `paper/prep`, `paper/content`, `paper/correctness`, `paper/widening`, `campaign/intro`, `campaign/reframe`, `lean/review-fixes` (+ `origin/HEAD`). Spot-checked `master..origin/paper/draft` and `master..origin/lean/review-fixes`: **empty diffs — all side branches fully merged**.
- **Tags**: `rc1`, `rc2`, `rc3`. **Releases**: none. **Issues**: none (all states). **PRs**: 1 open — `tyrauber:ci/github-actions-verification` "ci: enforce warningAsError and add GitHub Actions Lean 4 verification workflow" (2026-12-25).
- **Recent commits (15)**: headline — "fix(paper-1): tighten four prose statements", "chore: add Apache-2.0 license for Lean code", "feat(log): characterize down-linearity as an iff", "fix(paper-1): address blind review panel findings", "fix(paper-1): close Lean and citation audits". Active paper-polish cycle through 2026-12-28.

## 2. Lossless T^0 Harvest — Exact Content

**Model** (`docs/paper-1/main.tex`, def:conditions): record space 𝒳 with reflexive growth `↝` (no transitivity/antisymmetry assumed), context space 𝒵 with projection π, commitment map κ: 𝒳→𝒦, claims φ: 𝒳×𝒵→2.

- **Determination (D)**: `∀x ∀z,z': φ(x,z) ⟺ φ(x,z')` — equivalently `D = π*2^𝒳` (factors through record projection).
- **Certifiability given context (C)**: `∃ witness type 𝒲, checker χ: φ(x,z) ⟺ ∃w∈𝒲, χ((x,z),w)`. Record-only variant `C_𝒳` satisfies `C_𝒳 = D ∩ C` at closed strata.
- **Monotonicity (M)**: `φ(x,z) ∧ x↝x' ⟹ φ(x',z)` (z held fixed — load-bearing product-structure decoupling; coupled transitions `(x,z)↝(x',z')` explicitly outside the model).
- **Two grants**: (1) κ **cohesive** along `↝`; (2) faithful execution of the specified verifier.
- **Characterization (headline)**: over a cohesive κ and admissible closed stratum, enduring verification = **D ∩ C ∩ M** — machine-checked biconditional `Factoring.characterization_cohesive` (+ snapshot leg `Factoring.snapshot`); deployed instance `Factoring.characterization`; strata instances `Log.characterization_oracle`, `Effective.characterization`.
- **Collision extraction** (thm:deployed, hypothesis-free on κ): anchor verifier with preimage-carrying check deterministically extracts a distinguishable κ-collision on any monotonicity violation.
- **Representation** (cor:rep-structure): eight admissible settings, **Boolean rank three**, locality/faithfulness (`verdicts_iff_profile`)/forcedness; commitment-independence `verdictAt_commitment_invariant`.
- **Computability** (prop:coincidences): Δ⁰₁ completeness on one log; Σ⁰₁ and Alexandroff upper-set topology coincidences (only external math citation: Cover–Thomas 2006 conditional entropy).
- **Structural transport**: monotone reflector ◆ (def:once) with universal property; **adjoint asymmetry + no best Δ⁰₁ certifiable bound** (prop:no-best-repair); design reduction, Least Owed (prop:least-owed), reindexing **Conservation** (prop:conservation).
- **Erasure** (prop:erasure, def:monimograph): enduring verification of every entry's presence forces erasure-free growth = **monimographs** (append-only logs); EON trilemma `Log.eon_trilemma_impossibility`, endurance iff monotone `Log.endurance_iff_monotone`.
- **Transparency-log case study**: two-view equivocation, prefix down-linearity, **down-linearity characterized as iff** (prop:downlinear-necessary), revocation, computable-stratum equivocation corollary.

**Lean mechanization**: 5 lake libs (`Core`, `Log`, `Effective`, `Evidence`, `Checks`), ~70 modules. Build-enforced gates in `Checks/`: `AxiomScan` (only `propext`/`Classical.choice`/`Quot.sound`), `CorePath`, `Directions`, `Hypotheses`, `Laws`, `ListsOnly`, `Roots` (rank ordering + Mathlib isolation), `Tags`. Grep confirms **zero `sorry`/`admit`** in sources. Paper: 1285-line `main.tex` (LMCS class, TikZ figs, 717-line bib) + compiled `factoring-trust.pdf`.

## 3. Author Graph (SOP-10) & Link DAG (SOP-18)

**30 public repos under `Cyphrme`** — coherent cryptographic-log ecosystem:
- **Coz family** (cryptographic JSON spec): `Coz` (134★), `CozCLI`, `CozX`, `CozGoX`, `Boz`, `CozJS`, `CozPy`, `coz-rust`
- **Append-only log / Merkle**: `eml` (Epoch Merkle Log), `malt` (Merkle Append-Only Log Tree), `NaryMerkleTree`, `FileVer`, `ext` (content-addressable index)
- **Crypto/tooling**: `Cyphr` ("Authentication for the Internet"), `Ed25519Tool` (32★), `CryptoKey`, `TSV`, `Path`/`PathJS`, `Tree`, `OrderedMap`, `WatchMod`, `URLFormJS` (22★), `QRGenJS`, `BrowserTestJS`(+Example), `StarRating`, `UMDTutorial`, `Style`

**Outbound link DAG (public-only, cycle-safe)**:
- Depth 1 (from `main.tex`/README): `slsa.dev`; USENIX Security 2015 Melara et al. (Certificate Transparency); Halpern TARK 2013; Stanford SEP "Logic of Justification"; Chase & Meiklejohn 2016 (App. B.2 Thm B.2); Barbosa et al. 2024; Cover & Thomas 2006. Self-reference to repo URL.
- Depth 2: author's sibling portals `Coz`, `eml`, `malt` — same author, append-only-log/crypto-JSON cluster (natural SOP-10 expansion targets).

## 4. Turn-0 Interposition (SOP-19 / SOP-16)

Domain-stripped Stage A→B summary fed to `tools/portal_ingest_interpose.py` (bare operators: predicate verification over evolving committed state, commitment map, growth relation, D/C/M factorization, Boolean cube, Σ⁰₁/Δ⁰₁ strata, reflector/adjoint asymmetry, append-only monimographs). Full JSON: `INTERPOSE_FACTORING_TRUST.json`.

- **Pillars hit: 4/7** — `pure_math_formal`=3 (`formal_lean_certificate`: axiom/lean 4/mathlib), `verification_swarm`=2 (`eval_governance_efficiency`: audit/verifier), `bio_connectome`=1 and `physical_engineering`=1 (single generic term "topology"/"structural" — weak, treat as noise). `architecture_silicon`, `historical_heritage`, `optimization_quantization`: no hit.
- **RAG gate**: `EXACT_OPERATOR_VERIFIED`. Top hits: `Foundation-0/ramanujan`, track-s22b (odd perfect/cyclotomic factor chains), track-s166 (Aletheia CS-27..CS-29 hardening), track-s237 (f0-ramsey-psd), track-s85 (mesh transformations), track-s110 (geosphere-weft conservation).
- **Law-5 guard**: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION` — no vocabulary smuggling detected; convergences are operator-level (witness predicates ↔ our exact-certificate compilers; commitment cohesion ↔ Merkle consistency; Boolean-cube faces ↔ our CAP/cube observations).

## 5. H4 Routing Classification

**H4-CLEAN.** Pure mathematics: computability theory (Δ⁰₁/Σ⁰₁), order/topology (Alexandroff upper sets), universal algebra (factorization of verification predicates), and Lean 4 formal verification. Zero ML/LLM/quant/inference content. **Route: deep analysis + Why-Peel + Lean/proofs → `claude-opus-5-6`.**

**Concrete scientific questions / falsifiable tests:**
1. Is stratum closure necessary for the characterization, or does D ∩ C ∩ M strictly exceed enduringly-verifiable claims at some non-closed stratum? (test: construct explicit non-closed Γ counterexample)
2. Does down-linearity iff hold for all two-view log models or only the list model? (prop:downlinear-necessary generalization)
3. Is Boolean rank exactly 3 for all non-degenerate instances, or can it collapse to 2? (cor:rep-structure edge cases)
4. Axiom-footprint audit: does no-best-repair (prop:no-best-repair) need more than propext/Choice/Quot.sound?
5. Cross-pillar exact-operator transfer: quotient-lp/Farkas peeling (track-s204), point-charges Lean certificate compiler (track-s21h), Aletheia `trust_core` (track-s168) vs. this portal's D/C/M factorization.

**Potential upstream bugs/PRs (SOP-23 — HOLD FOR PI SIGN-OFF, nothing posted):**
- GitHub license metadata "Other" vs. actual Apache-2.0 + CC BY 4.0 dual licensing (no standalone CC BY file in repo).
- Open third-party PR (tyrauber CI) unreviewed — supply-chain surface for a formally verified artifact.
- Gaps the author self-declares: polynomial stratum = future work (`Core/Foundation/Model.lean`); Merkle consistency/inclusion binding cited (Chase–Meiklejohn, Barbosa) but **not mechanized** (rem:merkle-bridge); coupled (x,z)-transitions excluded from model.
- No independent rebuild performed here (no Lean toolchain invoked); "1071 jobs, zero warnings" is the author's claim.

## 6. Cartography (SOP-7)

Appended to `cartography/frontier_portals.md` as **PORTAL-1008** (new `### PORTAL-1008` section after PORTAL-1005..1007 batch; existing entries untouched).
