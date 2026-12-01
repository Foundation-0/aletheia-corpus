# Wave-32 Excavation — Lattices / CIRG Statement 1 / arXiv:2611.32334v3

- **Wave / SOPs:** Wave-32; SOP-18 (recursive portal DAG), SOP-9 (branch/PR
  sweep), SOP-19 Turn-0 Domain-Stripped Interposition (all 7 pillars × 3
  portals), Law-4 (honest novelty/scope), Law-5 (`OWN_TERMS_FIRST`,
  exact-operator transfer or provable obstruction only).
- **Portals (depth-0):** (P-A) `arxiv.org/html/2611.32334v3`;
  (P-B) `cirg.org/statements/1/`;
  (P-C) `github.com/anthropics/formal-math` → `lattices/` (+ siblings
  `3sum-apsp/`, `eth/`, `vp-vnp/`, `zeta23/`).
- **Companion DAG:** `scratch/WAVE32_PORTALS_DAG.json` (17,437 B).
- **Method note:** single-agent session; read-only `curl -sL` / `gh api`
  only; no remote writes. Every number below was re-derived this session
  from the DAG, a shallow clone of `anthropics/formal-math`, live portal
  fetches, or the interpose tool — not copied from prior prose.
- **Top finding:** P-C is a 4,328-file / 894,633-line Mathlib formalization
  of four *new* lattice papers whose headline is a *galactic*
  quasi-polynomial **quantum** algorithm for module lattices; P-B (CIRG)
  independently assesses exactly that claim as asymptotically real but
  `>2^1000` quantum operations away from ML-KEM-512/ML-DSA-44. For
  Aletheia the durable value is not the quantum algorithm (provable
  finite-regime obstruction, §6) but three exact operators — **CVP/BDD
  decoding, dual-lattice Gaussian flatness/smoothing, and
  successive-minima / slope-filtration bounds** — plus the
  Challenge/Comparator statement-separation pattern. **No `N2` claim is
  made by this excavation** (§7).

---

## 1. Exact metadata, licenses, SHAs, toolchains

### 1.1 Portal P-A — arXiv:2611.32334v3 (Hadwiger covering, 3D)

| Field | Value (verified live) |
|---|---|
| Title | *Hadwiger's Covering Conjecture in Three Dimensions* |
| Authors | Dror Aiger (Google Research), Sariel Har-Peled (Univ. of Illinois), Goran Žužić (Google Research) |
| Versions | v1 2026-11-24, v2 2026-11-25, **v3 2026-11-27** (912 KB source) |
| Subjects | `math.MG`, `cs.CG`; 20 pages, 8 figures |
| License | **CC BY 4.0** (HTML footer) |
| DOI | `10.48550/arXiv.2611.32334` |
| HTML fetch | HTTP 200, 598,834 B, sha256 `9f8c8c775321f1c8f413883df663b56610c555356bc789231460b17ff3085044` |
| Abs fetch | HTTP 200, 40,231 B, sha256 `5d56104868f3bb6cd584ba5b1a4e0ab92333ab610fd129cbf025e11512f2e446` |
| Ancillary | `README.txt` + `hadwiger_3d_lean.tar.gz` (194,099 B per DAG; local tar sha256 `5cecd12e5d28fa5f048ee843e9293eed9fb01f2c327fd031f9a816536d83e0ca`) |
| Lean bundle | Lean `leanprover/lean4:v4.33.1`, **stock Mathlib v4.33.1**, 29 `.lean` files, 15,025 lines (13,422 non-comment), **zero `sorry`**, axioms exactly `{propext, Classical.choice, Quot.sound}` |
| AI disclosure (paper) | Proof discovered by an agentic harness on "Gemini 4 Carbon" with minimal human steering (Aiger, Žužić); same harness produced the Lean formalization; all three authors verified the mathematics and prepared the presentation |

**Theorem 1.1 (exact).** Let `K ⊂ ℝ³` be compact convex with nonempty
interior. There exist `λ ∈ (0,1)` and `v₁,…,v₈ ∈ ℝ³` with
`K ⊆ ⋃ᵢ₌₁⁸ (λK + vᵢ)`; in particular the covering number `c(K) ≤ 8 = 2³`.
Proof spine (all formalized 1-to-1): Boltyanski covering⇔illumination
equivalence (Prop. 2.15, affine-invariant Fact 2.16) → short-curve covering
by one homothet (Lemma 3.1, Helly-free) → `±ξ` illuminates everything
outside the shadow boundary `sh(K,ξ)` (Obs. 3.2–3.3) → mean width `≤ 3` in
John's position (Thms 3.5–3.6) → polyhedral Crofton average gives a shadow
boundary of length `< 12` (Thm 3.11) → assembly (§3.5). Context the paper
itself cites: the `4^d` barrier broken by Huang–Slomka–Tkocz–Vritsiou
[HSTV22] via thin-shell (`c(K) ≤ e^{−Ω(√d)}4^d`), Campos–van
Hintum–Morris–Tiba [CvHMT24] via Bourgain slicing, Klartag–Lehec [KL25]
resolving slicing — i.e. in general dimension only `(4−ε)^d` is known;
`2^d` remains conjectural for `d ≥ 4`. Sharpness: affine cubes need 8
(Obs. 2.17; `unitCube_not_covered_by_seven` in `ChallengeAudit.lean`).

**Challenge surface (18 lines, zero custom definitions):**

```lean
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
theorem hadwiger_covering_3d
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 8 → EuclideanSpace ℝ (Fin 3)),
        K ⊆ ⋃ i : Fin 8, (fun x => r • x + v i) '' K
```

Verification path offered by the bundle: `lake build Challenge
ChallengeAudit Solution`, `scripts/check_clean.py` (zero `sorry`/custom
axioms/metaprogramming/`native_decide`), optional `leanprover/comparator`
on `config.json`.

### 1.2 Portal P-B — CIRG Statement 1 (2026-11-30)

| Field | Value (verified live) |
|---|---|
| Title | *Initial Assessment of Anthropic's Findings on Lattice Cryptography* |
| Author | Cryptography Incident Review Group (`cirg.org`), 21 members per DAG (incl. lattice figures Micciancio, Peikert, Stephens-Davidowitz; complexity figure R. Williams) |
| Date | 2026-11-30; Anthropic privately shared results 2026-11-16 (responsible disclosure) |
| Fetch | HTTP 200, 11,053 B HTML, sha256 `778ea625971b4ceaa59a18072444ffb51cb2b8be9d392f3a7887330b84177246` (≈4,941 chars text) |
| License | No license statement on the page (treat as all-rights-reserved; quote sparingly) |

**Statement text, distilled without paraphrase drift:**

1. Anthropic's most prominent claim is a **quantum quasi-polynomial-time
   algorithm** for certain **module-lattice** problems incl. some
   Ring-/Module-LWE. Footnote 1 gives the running time (ignoring poly
   factors in input length) as `n^{poly(k)·log n}` for module lattices of
   rank `k` over power-of-two cyclotomic rings of degree `n` — i.e.
   `n^{O(log n)}` at fixed rank. It is explicitly *separate* from recent
   classical slightly-subexponential structured-lattice attacks that use
   the ETH refutation (cf. P-C sibling `eth/`).
2. Anthropic reported **no improvement** in classical attacks on any
   mainstream lattice cryptosystem (structured or unstructured) and no
   improvement in quantum attacks on **unstructured** lattices; other
   findings *strengthen* the theoretical foundation of unstructured-lattice
   cryptography (P-C Papers 2–4 reductions). CIRG reads this as meaningful
   evidence *for* unstructured-lattice PQC security.
3. Against NIST standards ML-KEM / ML-DSA the new attack is **galactic**:
   it needs vastly more computation than the best previously known (already
   impractical) attacks, on far costlier large-scale quantum hardware.
   Footnote 2 (CIRG used AI models to optimize/estimate): *even `2^1000`
   quantum operations would be far below its cost* for ML-KEM-512 /
   ML-DSA-44 under attacker-favourable assumptions.
4. The significance is purely **asymptotic and in the degree `n`**
   (footnote 3): security would grow much more slowly than believed *if*
   the standards were scaled by growing `n`; ML-KEM/ML-DSA instead scale
   by rank `k` at fixed `n = 256`, where the speedup does not apply.
   Improvement of the attack is expected; whether it ever touches
   standardized parameters is the open question.
5. Recommendations: continue the PQC transition (delay prolongs reliance
   on systems breakable with far fewer quantum resources); choose the
   highest supportable security level; prefer hybrids across different
   mathematical foundations and crypto-agile designs; NIST should
   prioritize standardizing additional diverse PKEs even at efficiency
   cost; frontier labs should share *what they tried, what resisted, and
   how much effort each target received*.

P-B contains **no theorem and no proof** — it is an expert assessment
*of* P-C (DAG cross-portal edge `cirg --assesses_results_at--> lattices`,
the only cross-portal edge).

### 1.3 Portal P-C — `anthropics/formal-math` (repo level)

| Field | Value |
|---|---|
| HEAD (`main`) | `487d55985d80f85f6b749248c513ec43eae38336` — "Merge pull request #66 from anthropics/lattice-papers", 2026-11-30 14:47 −0800 |
| License | **Apache-2.0** (root `LICENSE`, 11,357 B; per-project `LICENSE`+`NOTICE`, Copyright 2026 Anthropic, PBC) |
| Repo (live `gh api`) | created 2026-08-06, default branch `main`, 1,341 stars, 185 forks, 44 open issues, pushed 2026-11-30 |
| Layout rule | Each subdir is a self-contained Lake project (own `lean-toolchain`/`lake-manifest.json`), Palomar-template shape (`Challenge`/`Solution`/`comparator*.json`); root `LICENSE` is the file Palomar reads |
| Status | "Research artifact. Not maintained and not accepting contributions" (every project README) |
| Clone inspected | 5 projects, ≈90 MB working tree (`lattices` 62 MB, `eth` 11 MB, `zeta23` 6.0 MB, `3sum-apsp` 6.2 MB, `vp-vnp` 5.0 MB) |

### 1.4 SOP-9 — branches & PRs (live, read-only)

**14 branches** (`gh api …/branches`): `main` (`487d55985d80`),
`lattice-papers` (`44431b0b294e`, merged via PR #66, tip retained),
`vp-vnp` (`918c8e2778ae`), `ci-palomar-structure` (`b631d44991d0`),
`ci-per-project` (`f8bbf02a5c79`), `move-zeta23-subfolder` (`1010de02f781`),
`rc2` (`4553859667f8`), `rfurman-patch-1` (`2dabc7afc575`),
`xiprime-pairceiling` (`352b18155649`), `zeta23-authorship` (`adad25a0c116`),
`zeta23-palomar-layout` (`25a81fd7740c`), and 3 `dependabot/github_actions/*`
bumps. (Matches the DAG's "14 branches" note.)

**Recent PRs** (`gh api …/pulls?state=all`, newest 10; `gh pr list`
itself returned GraphQL HTTP 401 unauthenticated, so the REST equivalent
was used): **#66 merged** 2026-11-30 `lattice-papers → main` "Add
lattices: four papers and their Lean formalization" (= P-C `lattices/`);
#65 open `zeta23-simplify` (−23% Lean lines); #62 open (document Zeta23
enclosure replay); #61 open (clarify Comparator/Palomar layout); #59 open
(CI both sides of cross-project rename); #56 open (vp-vnp dark-mode PDF);
#54 merged 2026-11-27 (README vp-vnp row); **#51 merged** 2026-11-23
`vp-vnp → main`; #40/#39 open dependabot bumps. No PR touches `lattices/`
after #66; no branch suggests a correction/retraction of the lattice
claims as of fetch time.

---

## 2. SOP-18 DAG audit (`scratch/WAVE32_PORTALS_DAG.json`)

Re-verified independently this session (fresh Kahn implementation, not
the DAG's stored order):

- **Schema** `aletheia.sop18_portals_dag.v1`, wave 32, generated
  2026-11-30; method: recursive nested-link excavation depth 0→1→2,
  public-only.
- **36 nodes** (unique), **42 edges**, depth counts `{0:3, 1:25, 2:8}`,
  `fetched=true` on **18** nodes, 1 cross-portal link (P-B→P-C above).
- **Kahn: cycle-free — CONFIRMED.** Independent topological sort visits
  all 36 nodes; stored `kahn_topological_order` (36 entries) has the same
  node set and **zero** edge-direction violations; `nodes_in_cycle_if_any
  = []`. Acyclicity is by construction: repo-root→sibling edges never
  point back to the `lattices` portal node.
- **What the DAG did *not* capture** (hence §1 fetches): full theorem
  statements for P-A (it stored only title/authors/license/sizes), P-B
  statement text (title only), PR list (branch count only), per-sibling
  theorem inventories, and axiom/comparator counts for P-C. Three cited
  papers ([KL25], [CvHMT24], [HSTV22]) are honestly marked
  `fetched=false, url=null` — citation key + venue only.
- DAG sha256 (pre-cleanup verification, §9):
  `ec8bced42f917630be07eabecc7e4b64e616549076ecc2db8e8b1444d7c193a7`.

---

## 3. Portal P-C deep dive — `lattices/`

### 3.1 Scale, toolchain, axiom footprint

| Quantity | Value |
|---|---|
| Lean files / lines | **4,328 files / 894,633 lines** (largest of the 5 projects by ~6×) |
| Toolchain | `leanprover/lean4:v4.34.1` |
| Mathlib pin | `d13f23b723b8a846827a245b89c10fc7d3f11612` (+ transitive: batteries `f2effa3d…`, aesop `355695d5…`, Qq `6a489d9a…`, ProofWidgets `106ff4fa…`, plausible, LeanSearchClient, importGraph, Cli `e92c9f15…` [MIT, rest Apache-2.0]) |
| `import Mathlib…` files | 882; `import Batteries…` files 107 — **Mathlib-dependent throughout; zero pure-`Init` surface** |
| `sorry` footprint | Only `Challenge/{Machine,Paper1,Papers2to4}.lean` (3 files, 385 `sorry` occurrences); **0 outside `Challenge/`** |
| Axioms | Exactly `{propext, Classical.choice, Quot.sound}` per `scripts/PrintAxioms.lean` and every comparator config's `permitted_axioms` |
| Comparator | 3 configs, `enable_nanoda=true`: `comparator-machine.json` **63** theorems, `comparator-paper1.json` **185**, `comparator-papers2to4.json` **137** → **385 compared theorems** (132 main `PaperDefs` + 190 `PaperDetails` + 63 machine) |
| Tool pins | comparator `d03acab154d269c06e60e4de7e4cc85deebff94b` (v4.34.0), nanoda_lib `0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929` (0.4.32); `SPLIT_JOBS=1`, `MANUAL_ONLY=1` |
| Build cost (README, unverified locally) | `lake build` ≳1 h on 12 cores / 12 GB / 21 GB disk; comparator configs ≈60+40+5 min, ≤14 GB; **not** submitted to Palomar, no `formalization.yaml`, CI manual-only |

Trust structure (Lake targets): **trusted** statement surface =
`CryptoDefs` (≈1,000-line quantum word-RAM: machine, resources, problems),
`ConsistencyDefs` (Turing machines/circuits/classes the machine is proved
equivalent to: `P_eq`, `BPP_eq`, `PSPACE_eq`, `BQP_eq`, …),
`PaperDefs` (main theorems under printed numbers), `PaperDetails`
(intermediate/detailed forms), `Challenge` (same statements, `sorry`
proofs). **Untrusted** = `Solution` (imports proofs, adds nothing) and
`proof/{Crypto,CryptoConsistency,QLStatement,QL,CryptoMeta,QLMeta}`.
Comparator + `nanoda` (independent Rust kernel) + `lean4export` replay
the 385 theorems against `Challenge` outside Lean's elaborator. What a
reader must still judge by eye: that `PaperDefs` *say* what the PDFs say
(README: "AI readers have compared them with the text") — the standard
statement-fidelity gap, identical in kind to P-A's `Challenge.lean`.

**Departures** (`docs/departures.md`, honest and material): time = word-RAM
steps, not bit-ops/gates (bounds shift by log factors); "program executes
the printed algorithm" = records printed values/calls/random choices in
order, work between events unfixed; cited subroutines without algorithms
(HNF, polynomial roots, random-bit sampling) replaced by the authors' own;
reverse-Minkowski [RSD24] proved via [LRR26]'s proof; Paper 1's ML-KEM/
ML-DSA-style corollaries get explicit thresholds `n ≥ 2^29`/`2^30` that
the paper leaves unnamed; two remarks unformalized (P1 Remark 25.20 open
questions, P4 Remark 6.4 heuristic), P4 Remark 7.17 conditional on Bost's
question as printed. Results "discovered by an internal research Claude
model; formalization written by AI models" — no human-check claim.

### 3.2 The four papers (PDFs in `lattices/papers/`, Apache-2.0 via NOTICE)

| # | Title (exact) | PDF | Main / further stmts |
|---|---|---|---|
| 1 | *Galactic quasi-polynomial quantum algorithms for integral and module lattices* | 2.7 MB | 81 / 104 |
| 2 | *Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP* | 1.5 MB | 24 / 35 |
| 3 | *A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small noise rates* | 1.3 MB | 19 / 35 |
| 4 | *Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to decision LWE in dimension kn with exponential modulus* | 793 KB | 8 / 16 |

Headlines as formalized (`PaperDefs/P01–P04`, no conjecture or cited
theorem assumed — cited inputs are themselves proved):

- **P1 (the CIRG claim).** A quantum word-RAM program solves search
  Module-LWE in time `2^(c·rank⁸·log²n)` for every fixed rank, all large
  power-of-two degrees `n`, moduli `q ∈ [11·rank·noise²·n, 2^n]`, for all
  but a `2^{−n/(240·rank)}` fraction of matrices (`ModuleLWETheorem`,
  `PaperDefs/P01/Cases.lean`). Machinery: hidden-subgroup/sieve over
  isometry groups of integral lattices (Thm 1.1 rotations, Thm 1.4 dual
  short vectors + discrete-Gaussian sampler + decoder), Hermitian/module
  slope filtrations (Thm 10.1 canonical filtration), list decoding
  (Thm 11.14), ideal/module cases, Barnes–Wall lattices (rank `4^j`,
  Thm 31.7, `BarnesWallLatticesExist`). README's own scope: "The results
  are asymptotic, and the algorithms are not practical for the parameter
  sets of ML-KEM and ML-DSA."
- **P2 (reductions, worst→average/decision).** Thm A (classical): SIS
  oracle (`q ≥ Cβ√(n log n)`) ⇒ filtration-by-minima within
  `Cβ√(n log(nm/δ))`, CVP in rank `n−1` similarly. Thm B: Hermite-SVP on
  random/dual lattices ⇒ SIVP within `C√n·g`. Thm C (quantum): LWE
  circuit (`αq ≥ 2√n`) ⇒ filtration within `Cn√(log·)/α`. Cor. 18.2:
  `GapSVP_γ` in rank `m+1` ⇒ filtration within `O(n√(m log m)γ)`. SIS
  shown equivalent (up to poly factors/rank increase) to SVP/SIVP/SMP/
  SAP/CVP (9.1).
- **P3 (dual attack converse).** Thm A: a circuit distinguishing Gaussian
  noise of width `τ` mod `Λ` from uniform ⇔ (quantumly) a nonzero dual
  vector of norm `Õ(√n)/τ` (converse at `O(√log n)/τ`). Thm B: SIVP within
  `Õ(n^{5/4}α^{−1/2})` quantum-reduces to LWE. Thm 20.1: at small noise
  LWE ≡ SIVP within `2^{(1±ε)ϑn}` (`2^ϑ` = root Hermite factor of the
  basic dual attack). Black-box exponent barrier: no poly-time reduction
  to rank `n+O(1)` lowers the SVP↔SIVP `γ`-exponents `2`/`1/2` unless
  both fall in quantum `n^{O(log n)}`.
- **P4 (PKE from GapSVP, classical).** Thm 1.2: `GapSVP` within
  `Õ(kn·α^{−1/k})` classically reduces to decision-LWE in dimension `kn`,
  modulus `q ≥ 2^{n/2}/α`. Cor. 1.4: Regev's scheme (modulus `2^n`,
  dimension `kn`) is IND-CPA-secure classically unless GapSVP is easy
  within `n^{1+1/k+o(1)}` (fixed `k`) or `n(log n)^{3/2+δ}`
  (`k = Θ(log n/log log n)`).

### 3.3 Exact lattice vocabulary present / absent (grep-verified)

Trusted definitions (`PaperDefs/Common/Lattices.lean` unless noted):
`SVP`, `CVP`, `SIVP`/`IsSIVP`, `GapSVP` (as promise search), `SIS`/`SISIn`,
`MinimaFiltration`, `successiveMinimum`, `dual`, `quotientLattice`,
`normalizedDet`/`minNormalizedDet`/`successiveNormalizedDet`, `polygon`
(slope polygon), `IsCanonical`/`Semistable` (canonical/Harder–Narasimhan-style
filtration), `gaussianMass`/`gaussianWeight`, `flatness`,
`smoothingParameter ε L := sInf {s | 0 < s ∧ flatness L s ≤ ε}`,
`kernelLattice`, HNF (`IsHermiteForm`/`IsHNF`), `IsGram`, fractional
ideals / negacyclic rings for Ring-/Module-LWE.

Present in proofs/details (not headline statements): **LLL** —
`IsReducedBasisOf` (`PaperDetails/P02/DilateReduce.lean`), `lll` routine
+ `lll_bounds` + `progBases_spec` (INDEX Facts 2.1/P02, 1.1/P03);
**Babai nearest-plane** — `Consistency.nearestPlane_eq_iff`,
`Euclid.existsUnique_nearest`; **Voronoi** — full MV13 development
(`proof/QL/Cited/MV13/`: open Voronoi cell, Voronoi-relevant vectors,
`voronoiCell` algorithm, coset shortest vectors); **Minkowski** —
first theorem usage (`successiveMinimum X 1 ≤ √r · successiveNormalizedDet
X 1`, P01 PartTwo), `Euclid.minkowski_transference`, **reverse Minkowski**
`RS24.reverse_minkowski`; **transfer/transference** between primal/dual
minima throughout P02/P03. **Sphere packing:** essentially absent as a
topic — single Leech-lattice side development (Conway–Sloane Ch. 4 §11,
`Text.even_leech`) and Barnes–Wall existence; no packing-density,
kissing-number, or covering-radius theorems. **Covering radius** as a
named quantity: absent (decoding radii appear as BDD/list-decoding
hypotheses, not as `μ(Λ)` theory). This absence matters for §6: the
quantization-relevant geometry must be *derived* from CVP/Voronoi objects,
it is not stated for us.

---

## 4. Sibling projects (same repo, same discipline)

| Project | Claim formalized | Lean / Mathlib | Files / lines | Comparator | Statement surface |
|---|---|---|---|---|---|
| `3sum-apsp/` | Alman–Vassilevska Williams (arXiv:2610.06783v1): word-RAM 3SUM `O(n^1.9992)`, (min,+)/APSP `O(n^2.99942)`, Exact Triangle `O(n^{3−0.0017})`, Zero-Weight k-Clique | v4.33.1 / v4.33.1 | 434 / 102,310 | 5 (`endstatement`) + 132 (`paperstatements`) | **`EndStatement.lean`: 139 lines, imports *nothing* (core Lean only)** — the 5 headline claims; `PaperStatements.lean` adds Mathlib |
| `eth/` | Claude: deterministic TM counts k-CNF satisfying assignments in `2^{O(min{k²n log log n/√log n, km/√log m})}` ⇒ `ETHIsFalse` | v4.33.1 / rev `0df444a…` | 1,052 / 152,420 | 2 (`ethIsFalse`, `mainTheorem`) | `MainResults.lean` (Mathlib-only, no proofs) |
| `vp-vnp/` | Claude: Hamiltonian-cycle poly (and permanent, char ≠ 2) need `> m^{c(log m)^{1/3}}` gates, also approximating ⇒ VP ≠ VNP, VNP ⊄ closure(VP) | v4.33.1 / rev `0df444a…` | 324 / 72,932 | 5 | `Statement.lean` (Mathlib-only); README: "no human mathematician has checked the proof" |
| `zeta23/` | Alpöge–Furman (arXiv:2608.13637): liminf ≥ 2/3 of ζ zeros simple on critical line; ≥5/6 distinct; Montgomery–Taylor refinements (0.67250…, 0.83625…); Dirichlet-L analogues (Thms A–E) + ξ′ zeros (≥0.85838 simple on line) + bandwidth-one ceiling (≤0.6818287…) | v4.33.0-rc2 / `51e6992e…` | 326 / 103,032 | 17 (+6 XiPrime) | `Challenge.lean` + `ChallengeDeps.lean` (15 Mathlib-only defs); only project with `formalization.yaml`, `AUDIT.md`, own CI badge |

Common footprint: Apache-2.0 + NOTICE; axioms exactly the 3 standard
ones; `sorry` confined to `Challenge*` (zeta23's 4 non-Challenge "sorry"
grep hits are comments stating none enters); Comparator+nanoda as the
strong check; Palomar submission for all *except* `lattices/`. The
structurally important outlier is `3sum-apsp/EndStatement.lean`: proof
that a headline statement surface **can** be core-only (integers,
rationals, lists, bit-vectors) while the 102k-line proof uses Mathlib —
the exact pattern §8 needs.

---

## 5. SOP-19 Turn-0 interposition — raw runs (all 7 pillars × 3 portals)

Command form (run fresh this session, `python3 -I -B`):
`tools/portal_ingest_interpose.py --title "<short>" --text "<domain-stripped
primitives>" --json`. The tool strips labels to primitives, scores all 7
pillars, and queries the persistent epistemic RAG archive
(`law5_guard = TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`).

| Portal (primitives fed) | Pillars hit | Scores by pillar (hit only) | Top RAG nodes |
|---|---|---|---|
| P-A "Hadwiger covering 3D" (convex covering, homothets, illumination, shadow boundary, mean width, John ellipsoid, Crofton, Minkowski gauge, Lean/Mathlib certificate) | 2/7 | `pure_math_formal` 7, `optimization_quantization` 6 | `track-s165-hadwiger-john-siliquant` (EXACT_OPERATOR_VERIFIED), `track-s174-galactic-shadow-stage2`, `Foundation-0/cave-expedition` |
| P-B "CIRG lattice crypto assessment" (covering radius, Voronoi, galactic crossover, finite regime, quantum, verifier/audit, worst/average-case, smoothing, dual, successive minima) | 5/7 | `optimization_quantization` 8, `verification_swarm` 4, `pure_math_formal` 2, `architecture_silicon` 1, `physical_engineering` 1 | `track-s174-galactic-shadow-stage1/2`, `track-s37-entropy-smoothing-bulk-projection` |
| P-C "formal-math lattices four papers" (CVP/SVP, dual, smoothing, Minkowski transference, LLL, nearest plane, Fourier/Hadamard/Walsh, comparator, zeta/sieve, polytope) | 5/7 | `pure_math_formal` 10, `optimization_quantization` 8, `architecture_silicon` 3, `historical_heritage` 2, `verification_swarm` 2 | `track-s47-hamming-construction-a-lattices`, `track-s75-vp-vnp-formal-audit`, `track-s37-…` |

`bio_connectome` scored 0 on all three portals. Per Law 5 these scores
are **candidates only**; §6 keeps only hits where the *same operator*
(in our own terms first) is present on both sides, and converts the rest
into explicit obstructions or vocabulary discards.

---

## 6. Law-5 audit — genuine exact-operator transfers vs obstructions

### 6.1 Pillar A — Moissanite-Labs (`SiliQuant` / `HoloSphere` / `SiliKernels`)

Own terms first: SiliQuant quantizes weight blocks by (i) an orthogonal
Hadamard-family rotation (`H_8`, `Had.16.3`, `V720` shells), (ii) nearest
codeword in a finite lattice codebook (`E8`/`A16 Block-H4` in Track S165:
52 live RTX-3080 arms, best 3.0 bpw `A16` PPL 5.8319/4.1632 on
Qwen2.5-0.5B/1.5B), (iii) per-block scale/bit allocation. Against those
operators:

**T-A1 — CVP/BDD decoding is *literally* lattice quantization. GENUINE.**
P-C defines `CVP` as search for the lattice point nearest a target
(`PaperDefs/Common/Lattices.lean:579`), proves decoding theorems as
endpoints (P01 Thm B: `ModuleLattices.End.CVP/Decoding`; list decoding
Thm 11.14; unique decoding = BDD Cor. 11.15), formalizes Babai
nearest-plane correctness (`nearestPlane_eq_iff`,
`existsUnique_nearest`) and the Voronoi cell / relevant-vector machinery
(MV13). SiliQuant's dequantizer is the same function `x ↦ argmin_{c∈Λ∩shell}
‖x−c‖` restricted to a finite shell in dimension 8/16. Transferable
*exactly*: (a) Babai-on-LLL-reduced-basis as a *certified* approximate
decoder with a provable approximation factor vs exact enumeration on
`H_8`/`Had.16.3` blocks; (b) Voronoi-relevant-vector characterization of
the decision region of each codeword (= exact quantization cell).
**Obstruction (same breath):** P-C's approximation factors are asymptotic
worst-case over all lattices (`C√n`, `Õ(n^{5/4})`, …) and its runtimes are
quantum word-RAM step counts; neither says anything about finite 3–4.5 bpw
rate–distortion or WikiPPL. Track S165 already falsified the naive
geometric proxy (`KG2 FALSIFIED`, 0/6 arms ≥15% p999 gain; `L∞`-envelope
vs `L₂`-ellipsoid mismatch). So T-A1 licenses *decoder-correctness and
cell-geometry* transfer only — any PPL claim needs its own gate (U-1).

**T-A2 — Dual-lattice Gaussian flatness / smoothing parameter. GENUINE
(operator identity), applicability conditional.** P-C:
`flatness L s = gaussianMass (1/s) (dual L ∖ {0})`,
`η_ε(L) = inf{s > 0 : flatness ≤ ε}` — the exact quantity bounding how
non-uniform a Gaussian of width `s` is modulo `L` (Poisson summation over
`L*`). Under an orthogonal transform `H` (Hadamard rotations included),
`(HΛ)* = H(Λ*)` and Gaussian mass is preserved, so the *same* formula
bounds aliasing of a Gaussian-shaped rotated weight block modulo the
codebook lattice; P03 Thm A is precisely a distinguishability⇔short-dual-
vector duality for this quantity. **Obstruction:** LLM weight blocks are
heavy-tailed, not Gaussian; S165's whitening arms are exactly where this
can fail. T-A2 is therefore a *falsifiable modelling operator* (predicts
quantization-error uniformity from dual shortest vectors of
`E8`/`A16`/`V720`), not a theorem about SiliQuant — gate in U-2.

**T-A3 — Successive minima, Minkowski & transference bounds. GENUINE for
finite codebook geometry, USELESS asymptotically at block size.**
`λ₁(Λ)/2` is the packing radius (worst-case codeword separation);
`λ₁…λₙ` vs `det` (Minkowski first/second, `minkowski_transference`,
reverse Minkowski) bound the product of per-direction resolutions — the
same quantities a bit-allocation rule must respect. But at `d = 8/16`
these are *enumerable integers* for `E8`/`A16`, not asymptotic bounds;
importing P-C's `√n`-lossy forms would be strictly worse than the
enumeration SiliQuant already does. Keep as exact finite certificates
(U-1), discard the asymptotic forms.

**T-A4 — Slope / canonical filtration (`polygon`, `successiveNormalizedDet`,
destabilizing sublattice). CANDIDATE — same convex-hull operator, unproven
on weights.** The slope polygon is the lower convex hull of
`(rank W, log covol W)` over sublattices `W`; the destabilizing
sublattice minimizes normalized determinant. Bit allocation across
sub-blocks is the same lower-hull computation over
`(dimension, log-volume)` of weight sub-blocks. This is a real shared
operator (not vocabulary), but no experiment yet shows weight-block
sublattices have a nontrivial destabilizing term that predicts where
extra bits pay. Candidate only — kill gate in U-3.

**O-A1 — Hadwiger `c(K) ≤ 8` does NOT transfer to `d = 8/16` quantization.
PROVABLE OBSTRUCTION.** The P-A proof is irreducibly 3-dimensional (shadow
boundary is a *curve*, Crofton average length `< 12`, mean width `≤ 3` in
John position). In dimension `d` the conjectured bound is `2^d` and the
best known is `(4−ε)^d` (paper's own intro); a covering-number argument
for 8/16-dim blocks would need `2^8`/`2^16` homothets even if true.
What *did* transfer from Hadwiger-circle geometry — John-ellipsoid
whitening — was already extracted and live-tested in Track S165
(`JohnQuantOperators.lean`, 24/24 pure-`Init` theorems; `KG1 PARTIAL`,
`KG2 FALSIFIED`). Wave-32 adds *no* new P-A→SiliQuant operator; claiming
one would be a CS-03 vocabulary hit ("covering", "lattice", "8").

**O-A2 — Galactic quantum quasi-polynomial ≠ silicon relevance. PROVABLE
OBSTRUCTION (CIRG-grade).** P-B footnotes 2–3 + P1's own thresholds
(`n ≥ 2^29`/`2^30` for the ML-KEM/DSA-style corollaries; speedup in degree
`n`, standards scale rank `k` at `n = 256`; cost `≫ 2^1000` quantum ops at
the smallest parameter sets) are an externally-audited instance of our
Track S174 galactic-crossover gate. The exact transfer to
`HoloSphere`/`SiliKernels` is *governance*, not math: every asymptotic
claim (ours included) must name which parameter grows and state the
finite crossover. The P-B score-1 hits `architecture_silicon`
("quantum computer") and `physical_engineering` ("Gaussian smoothing")
are vocabulary-only and are discarded.

### 6.2 Pillar B — Foundation-0

- **`incentre-lattices` — shared word, different object; one genuine
  sub-operator.** Own terms: the incentre construction is the Wythoff
  point of the cube reflection group → truncated cubic honeycomb /
  CaB₆ `cab` net; results are bar-joint rigidity (unit-spring
  `C11/C12 = (n−1)²`, `ν₁₀₀ = 1/(n²−n−1)`), radius-ratio identity, CaB₆
  hard-sphere packing maximum at `γ = √2−1`, exact cab→fcc fold
  (density `0.2233 → π/√18`). P-C lattices are ℤ-modules with CVP/SVP
  complexity. **Obstruction:** no complexity result (quantum or
  classical) transfers between a periodic *framework* and a ℤ-*lattice
  problem*; "lattice" here is crystallographic vs algebraic.
  **Genuine residue:** both sides compute packing/covering geometry of a
  periodic point set — fcc/hcp are lattices in *both* senses, and the
  MV13 Voronoi-cell formalism (P-C) is the same object as the Wigner–Seitz
  cell whose volume gives the incentre packing densities. That licenses
  a finite Voronoi-cell certificate exchange (U-4), nothing more.
- **`math0` / `quotient-lp-bounds` — GENUINE (duality certificates).**
  Minkowski transference and the slope polygon are primal–dual inequality
  systems; `quotient-lp-bounds`' Farkas/peeling certificates are the
  finite, exact-ℚ way to certify *instances* of such inequalities
  (given Gram matrix ⇒ bounds on `λ₁`, `nd_min`) without real analysis.
  This is the same operator Track S204 exercised (Farkas peeling). Scope
  limit: certifies finite instances, never the asymptotic theorems.
- **`continuum` — vocabulary-only.** Its Schur-complement elastic tensor
  `C = 2^{−n}(K_{εε} − BᵀΔ_F^{−1}B)` shares "Gram/quadratic form" with
  P-C's `IsGram`, but no P-C theorem is about elastic equilibrium and no
  continuum theorem is about successive minima. Discarded per Law 5.
- **`aletheia` — GENUINE (verification operator).** The
  Challenge/Solution/Comparator split with an explicit permitted-axiom
  list and an independent kernel (`nanoda`) is exactly an audit-check
  pattern: statement surface frozen, proof untrusted, axioms enumerated.
  Directly importable as a *process* (§8, U-5); note P-C itself warns the
  remaining trust is statement-fidelity-by-eye, which our audit must not
  paper over.
- **`cave-expedition` — no operator.** RAG surfaced it on P-A/P-C;
  connectome carving/routing shares no operator with CVP, covering
  numbers, or slope polygons. `bio_connectome` pillar score 0 confirms.
  Discarded.
- **`bayt-al-hikma` (SOP-16) — vocabulary-only, explicit N/A.** P-C's
  heritage-pillar score 2 comes from `sieve`/`divisor`/`convex geometry`
  string matches. No Bayt-al-Hikma operator (fixed-radix, al-Kashi
  iteration, Tusi couple) occurs in P-A/P-B/P-C, and no lattice-crypto
  operator occurs in the heritage corpus. Honest zero, recorded so it is
  not re-mined next wave.

### 6.3 Discarded vocabulary hits (for the record)

P-B→`physical_engineering` (Gaussian), P-B/P-C→`architecture_silicon`
(quantum/Fourier strings; P-C's Walsh/Hadamard hits are inside quantum
circuits over `𝔽₂`, not FWHT dataflow — the *only* silicon-relevant exact
fact is orthogonality preserving duals, already in T-A2),
P-C→`historical_heritage` (sieve), all `bio_connectome`. None survives
`OWN_TERMS_FIRST`.

---

## 7. Law-4 — honest novelty & scope accounting

Definitions as used in this portfolio: `N0` = known/prior art (external
or classical), `N1` = new combination/transfer/formalization *by us* on
top of `N0`, `N2` = genuinely new result.

| Item | Class | Basis |
|---|---|---|
| Hadwiger Thm 1.1 + Lean bundle (P-A) | `N0` for Aletheia (authors' claimed new proof; external) | We proved nothing; S165's John-operator extraction predates Wave-32 and is already counted `N1` there |
| CIRG assessment (P-B) | `N0` (external expert judgement, no theorem) | Value to us is as an independent finite-regime audit *pattern* |
| Four lattice papers + 894k-line formalization (P-C) | `N0` for Aletheia (Anthropic/Claude results, Apache-2.0) | Not independently re-proved or re-built by us this session; build/comparator costs quoted, not reproduced |
| Sibling claims (ETH refutation, VP≠VNP, zeta 2/3, 3SUM/APSP) | `N0` (external; vp-vnp/eth explicitly AI-discovered, human-unchecked per READMEs) | Catalogued, not audited for correctness |
| T-A1/T-A2/T-A3 reframing (CVP = quantization decoder; smoothing = aliasing bound; finite λ₁ certificates) | `N1` *candidate* — becomes `N1` only if U-1/U-2 pass their gates | Operator identities are classical (`N0` mathematics); the *application + certification on SiliQuant blocks* would be ours |
| T-A4 slope-filtration bit allocation | Unclassified until U-3 | Same-operator observation is not a result |
| O-A1/O-A2 obstructions | `N1` (negative results, ours, proved above from the portals' own text) | Cheap but real: they close two tempting false transfers |
| This excavation (DAG verification, SOP-9 sweep, SOP-19×3, inventories) | `N1` process artifact; **zero `N2`** | No new theorem, algorithm, or measurement is claimed |

Scope fences: (i) no claim that P-C's papers are *correct* — only that
the formalization is internally disciplined in the ways measured
(axioms, `sorry` confinement, comparator counts) and that P-B's experts
treat the algorithm as asymptotically real; statement-fidelity
(PDF↔`PaperDefs`) was sampled (P01–P04 headers, Cases, departures), not
audited line-by-line. (ii) No local `lake build` of any P-C project was
run (≳1 h + 21 GB for `lattices/` alone); all axiom claims rest on
config/script inspection + grep, labelled as such. (iii) ML-KEM/ML-DSA
security conclusions are CIRG's, quoted, not ours.

---

## 8. Collaborative Open Problem Atlas — what can be pinned in pure-`Init` Lean 4.36.0

Target: `Proven-Commons/proving-grounds` — verified live this session:
toolchain `leanprover/lean4:v4.36.0`, **no dependencies beyond Lean core**,
proofs at `proofs/<problem_id>.lean` (currently empty but `.gitkeep`),
imports restricted to `Init`/`Std`, source pre-filter + `CheckAst` refuse
`#`-commands, metaprogramming, `native_decide`, `sorry`, `axiom`, `IO`,
interpolated strings; credit = GitHub-timestamped commitment
`H = SHA-256(problem_id ∥ handle ∥ nonce ∥ normalized_source)` +
kernel-hash check. Therefore a statement is **pinnable** iff it can be
*stated and proved* over core types (`ℕ/ℤ/ℚ`, lists, finite functions,
decidable predicates) — Mathlib's `ℝ`-analysis, measure, topology,
`Submodule`, `EuclideanSpace` are a **concrete, mechanical obstruction**
(the file will not even parse under the allowed imports).

### 8.1 Pinnable now (finite / decidable / rational cores)

1. **Hadwiger cube sharpness (from P-A).** `[0,1]³` is not covered by 7
   smaller positive homothets. Pure-`Init` route: 8 vertices over `ℚ³`,
   each smaller homothet of the cube contains at most one vertex
   (coordinate-wise interval of length `< 1` contains at most one of
   `{0,1}` per axis ⇒ at most one vertex), pigeonhole on `Fin 8`. P-A's
   Mathlib version exists (`unitCube_not_covered_by_seven`); the Atlas
   contribution is the `Init`-only reproof. *This is the single cleanest
   P-A pin.*
2. **Finite CVP/Babai/LLL certificates (from P-C).** For an *explicit*
   rational basis (e.g. `ℤ^d`, `D₄`, `E₈` Gram matrices as literal `ℚ`
   data): LLL-reduced predicate (size + Lovász conditions over `ℚ`),
   Babai nearest-plane as a core-Lean function, and `decide`-checked
   statements "Babai output = exhaustive-search CVP output on this finite
   target set", "`λ₁ ≥ c` on this Gram by enumeration of the ball
   `{v : vᵀGv < c²}`". All decidable; mirrors S165's
   `JohnQuantOperators.lean` precedent (24/24, `7 []` + `17 [propext]`).
3. **Voronoi-relevant vectors of an explicit lattice (from P-C MV13 +
   §6.2 incentre residue).** "`v` is Voronoi-relevant for Gram `G`" is a
   finite check over the enumerated short vectors; fcc/`D₃` and `E₈`
   relevant-vector sets are pinnable finite certificates that serve both
   SiliQuant cells (T-A1) and incentre packing geometry.
4. **`3sum-apsp` statement pattern (not its proof).** `EndStatement.lean`
   already imports nothing; its *style* (word-RAM as core data, claims as
   `Prop`s over `ℚ` exponents) is the template for pinning *statements* —
   but proving-grounds credits proofs, and the 102k-line Mathlib proof
   does not port. Pin the pattern, not the theorem.
5. **Arithmetic shadows of P-B/P1 thresholds.** E.g. the explicit
   inequalities in `PaperDefs/P01/Cases.lean` parameter ranges
   (`11·rank·noise²·n ≤ q ≤ 2^n`, `n ≥ 2^29` thresholds) as `ℕ/ℚ`
   arithmetic — pinnable but scientifically vacuous alone; only worth
   pinning as part of (2)'s finite instances.

### 8.2 Provably *not* pinnable (Mathlib obstruction, named)

- **Hadwiger Thm 1.1 itself:** needs compact convex sets in
  `EuclideanSpace ℝ (Fin 3)`, John's theorem, spherical measure/Crofton —
  `Mathlib.Analysis.*`. The 18-line Challenge *statement* already fails
  the import filter.
- **All 385 `lattices/` compared theorems:** statements use `Submodule ℤ
  (EuclideanSpace ℝ …)`, `sInf` over `ℝ`, Gaussian `∑'`, probability
  (`PMF`/measures), fractional ideals, quantum circuits. Even
  `smoothingParameter` is an `ℝ`-infimum. Zero verbatim pins; only the
  finite cores of §8.1(2–3) survive translation.
- **`eth` / `vp-vnp` headlines:** Mathlib Turing machines / circuit &
  polynomial formalisms; **zeta23:** `riemannZeta`, `analyticOrderAt`,
  L-functions. Same obstruction.
- **Everything in P-B:** expert recommendations are not `Prop`s; there is
  nothing to pin except via §8.1(5) shadows.

Atlas verdict: Wave-32 yields **one theorem-grade pin** (cube sharpness)
+ **one finite-certificate family** (CVP/Babai/Voronoi for explicit
Gram matrices) + **one statement-style template** (`EndStatement`). Any
claim of pinning "the lattice results" or "Hadwiger" wholesale in
pure-`Init` would be false; the obstruction is import-level and checkable
in seconds.

---

## 9. Cleanup & safety-scan record

- Shallow clone under the user cache (`wave32-formal-math/`, ≈90 MB)
  inspected read-only. End-of-session deletion was attempted but the
  sandbox mounts that cache read-only (`rm: Read-only file system`) and
  unsandboxed escalation is disabled in this session, so the clone
  **remains on disk**; the one-command removal for the user is printed
  in the executive summary. Nothing in the clone was modified.
- This report and `scratch/WAVE32_PORTALS_DAG.json` were scanned with
  `aletheia audit-check … --safety-scan` for host paths / secrets; a
  direct `grep` for absolute home-directory prefixes over the DAG
  returned **0** matches pre-scan. Final scan verdicts and SHA-256 hashes
  are printed in the executive summary, not embedded here (a file cannot
  contain its own final hash).

---

## 10. Ranked next-wave tracks U-1…U-5 (falsifiable kill gates)

**U-1 — Certified finite CVP decoder for `H_8`/`Had.16.3` (Pillar A ×
Atlas; from T-A1/T-A3, §8.1(2)).** Implement LLL+Babai in pure-`Init`
Lean 4.36.0 for the explicit `E₈`/`A₁₆` Gram matrices SiliQuant uses;
prove Babai = exhaustive CVP on the deployed shell, or bound the exact
set of targets where they differ; pin on proving-grounds. *Experiment:*
swap Babai for enumeration in the S165 harness, 3.0/4.5 bpw arms.
**Kill gate:** Babai≠CVP on >0.1% of real weight blocks *or* WikiPPL
regresses >0.5% vs enumeration at equal bpw ⇒ decoder transfer dead,
keep only the Lean certificate.

**U-2 — Smoothing/flatness predictor of quantization error (T-A2).**
Compute `flatness`-style dual Gaussian mass for the rotated
(`H_8`/`Had.16.3`/`V720`) codebook lattices and test whether it predicts
per-layer quantization-error non-uniformity (and downstream wp999) better
than the current `L₂` proxy on S165's saved Qwen2.5-0.5B/1.5B arms.
**Kill gate:** Spearman ρ vs realized per-layer error not exceeding the
`L₂` baseline by ≥0.05 on both models ⇒ Gaussian-dual modelling dead for
heavy-tailed weights (expected failure mode: T-A2's obstruction).

**U-3 — Slope-polygon bit allocation (T-A4, candidate only).** Build the
`(sub-block dimension, log covolume)` lower hull per layer; allocate bits
by destabilizing-subblock slope; A/B against S165's best allocation at
fixed total bpw. **Kill gate:** <1% WikiPPL improvement at equal bpw on
both models, or hull is trivial (single term) on >90% of layers ⇒
candidate operator discarded, recorded as vocabulary-grade.

**U-4 — Atlas first pins (Pillar B × proving-grounds).** Submit (via the
commitment pipeline, human-approved PR) the pure-`Init` Hadwiger cube
sharpness proof (§8.1(1)) and the fcc/`E₈` Voronoi-relevant-vector
certificates (§8.1(3)), the latter cross-registered with
`incentre-lattices`. **Kill gate:** either proof needs anything beyond
`Init`/`Std` or any banned construct under `CheckAst` ⇒ stop; the
obstruction list in §8.2 is then amended, not worked around.

**U-5 — Comparator-pattern audit tooling for Aletheia (§6.2 `aletheia`).**
Add an `audit-check` mode that, given a frozen Challenge file + Solution,
verifies (a) `sorry` confined to Challenge, (b) axiom set ⊆ declared
permitted list via `#print axioms` harvesting, (c) statement-term
equality Challenge↔Solution. Validate it by reproducing P-A's bundle
checks and the `3sum-apsp` 5-theorem config on the *small* projects
(build-feasible), explicitly **not** `lattices/` (cost fence §7).
**Kill gate:** tool passes a seeded mutant (statement weakening or
extra axiom injected into Solution) ⇒ pattern not adopted until fixed;
mutation-testing is part of the deliverable.

Ranking rationale: U-1 has an existing harness, a finite decidable core,
and dual payoff (kernel speed + Atlas pin); U-2/U-3 are cheap offline
re-analyses of saved S165 data with pre-registered death conditions;
U-4 is small but externally visible and forces `Init`-discipline; U-5 is
process leverage for every future formal portal. Explicitly **not**
proposed: any reproduction of the P1 quantum algorithm, any ML-KEM/DSA
parameter work, any `d ≥ 4` Hadwiger attempt (O-A1/O-A2).

---

## Appendix — evidence index

- DAG: `scratch/WAVE32_PORTALS_DAG.json` (36 nodes / 42 edges, Kahn
  re-verified §2). Prior working extracts: `scratch/wave32_work/`
  (portal HTML/txt, Hadwiger Lean bundle, earlier interpose runs —
  superseded by §5's fresh runs where scores differ).
- P-C inventories derived from: root + per-project `README.md`,
  `LICENSE`/`NOTICE`, `lean-toolchain`, `lakefile.toml`,
  `lake-manifest.json`, `comparator*.json`, `.github/pins/lattices.env`,
  `lattices/{PaperDefs,PaperDetails,CryptoDefs,docs/INDEX.md,
  docs/departures.md,scripts/PrintAxioms.lean}`.
- Live fetches this session: `arxiv.org/html/2611.32334v3`,
  `arxiv.org/abs/2611.32334`, `arxiv.org/src/2611.32334v3/anc/README.txt`,
  `cirg.org/statements/1/`, `gh api repos/anthropics/formal-math[/branches,
  /pulls]`, `gh api repos/Proven-Commons/proving-grounds[/contents/…]`.
- Own-portfolio anchors: `track-s165-hadwiger-john-siliquant/`
  (`REPORT.md`, `JohnQuantOperators.lean`, empirical JSON),
  `repos/incentre-lattices/README.md`,
  `tools/portal_ingest_interpose.py` (SOP-19, 7-pillar `PILLAR_SPECS`).
