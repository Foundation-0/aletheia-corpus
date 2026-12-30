# VERDICT: PORTALS_EXCAVATED_AND_INTERPOSED

**Date:** 2026-12-29
**Worker:** CPU/network-only portal excavation (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`)
**SOPs exercised:** SOP-9, SOP-10, SOP-12, SOP-18, SOP-19, Laws 1–5
**Raw capture:** `scratch/sprint_dec24/portals_dec29_gln_pnp/raw/`

---

## 1. Executive Synthesis — Four Portals at Full T⁰ Depth

### Portal 1: `https://math.mit.edu/~drew/gln/` — Andrew V. Sutherland (MIT)

**Title:** *Verification files for Lean proofs of Langlands reciprocity for GL_n and related results*

**Core breakthrough:** A 129,496-file, 18,164,373-line Lean 4.34.1 library (`constantterm/gln`) claiming formal proofs of Langlands reciprocity for GL_n over number fields, plus Ramanujan, Selberg, grand Riemann hypothesis, Riemann and automorphy for motives, Fontaine–Mazur for abelian varieties, and the section conjecture. The MIT page hosts an independent verification protocol: a comparator challenge of **3,858 theorem statements** (29 headline `Results.*` theorems + 3,829 auxiliary definitions) checked against a self-contained ndjson export on isolated AWS machines with network cut.

**Exact mathematical objects (29 headline theorems in `Results` namespace):**
| Theorem | Statement shape |
|---|---|
| `Results.words` | conjunction of 21 clauses |
| `Results.cusp_forms_are_covers` | conjunction of 3 clauses |
| `Results.ramanujan_selberg` | conjunction of 6 clauses |
| `Results.riemann_hypothesis_standard_and_pairs` | conjunction of 14 clauses |
| `Results.base_change_induction_strong_artin` | conjunction of 9 clauses |
| `Results.purity_and_riemann_hypothesis` | conjunction of 6 clauses |
| `Results.eigenvalue_one_quarter_implies_artin` | conjunction of 8 clauses |
| `Results.cusp_forms_equiv_irreducible_representations` | conjunction of 17 clauses |
| `Results.functoriality_all_representations` | — |
| `Results.galois_to_automorphic` / `Results.automorphic_to_galois` | reciprocity both directions |
| `Results.riemann_hypothesis_automorphic_and_sato_tate` | — |
| `Results.arithmetic_representations_de_rham` | — |
| `Results.weight_monodromy_theorem` | — |
| `Results.artin_type_implies_artin` | — |
| `Results.weights_zero_one_iff_abelian_varieties` | — |
| `Results.hasse_weil_smooth_proper` | — |
| `Results.section_conjecture_theorem` | — |
| `Results.p_curvature_theorem` | — |
| `Results.ramanujan` / `Results.riemannForMotives` / `Results.automorphyOfMotives` / `Results.grandRiemann` / `Results.eigenvalueOneQuarter` | — |

**Verification status (as of 2026-12-29 06:34 UTC):** 4 of 8 checks passed; 2 still running (comparator, Lean paranoid); 2 gave no verdict (export too large for con-ron). Nothing rejected. Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`. Challenge.lean SHA-256: `7192667d...f0b54e1d`.

**Critical caveat (stated on the page itself):** *"Whether they say what their names suggest is a separate question, which these checks do not answer: the challenge defines everything its statements use on top of Mathlib, in 37,779 lines."* The kernel checks proof validity, not semantic correspondence to the actual mathematical conjectures.

### Portal 2: `https://github.com/constantterm/gln`

**Metadata:** Created 2026-12-29T06:10:22Z, 370,287 KB, Lean, Apache-2.0, 81 stars, 5 forks, 3 open issues, default branch `main` (only branch), 0 PRs (open or closed).

**Top-level structure:**
```
AbcConjecture/  AbelianVarieties/  AlgebraicGeometry/  AnabelianGeometry/
ArtinConjecture/  AutomorphicForms/  Challenge.lean (1.9 MB)  ForMathlib/
Functoriality/  GaussianModel/  Motives/  PCurvature/  PadicHodgeTheory/
Reciprocity/  Results/  ZilberPink/  comparator.json (227 KB)  lakefile.toml
```

**README (full text):** *"12/25/66–12/25/26, anonymous, Langlands reciprocity, Ramanujan, Selberg, etc. for GL_n over number fields, algebraicity of λ=1/4 Maass forms, grand Riemann, Riemann and automorphy for motives, Fontaine–Mazur for abelian varieties, etc. may be found in Challenge.lean. Eclectic fun, too: cusp forms as covers, and play with anabelian reciprocity."*

The "12/25/66–12/25/26" date range and "anonymous" authorship are notable — this positions the work as a 60-year project culminating on Christmas 2026.

### Portal 3: `https://github.com/helenristov/pnp-lab` — Helen Ristov

**Title:** *LockLab — Structural recognition in Boolean satisfiability*

**Core breakthrough:** A research project exploring P vs NP through structural recognition of Boolean formulas. Three solver engines with polynomial-time guarantees for specific formula families, plus a claim (Note 41) that a polynomial-time universal decision-only rewrite to logarithmic dimension is **equivalent to P=NP**.

**Key quantitative results:**
| Metric | Value |
|---|---|
| Benchmark coverage | 100% (2,855 records, 23 families) |
| Verified flagship answers | 5,403 |
| Inputs certified before search | 543 (38.8× up from 14) |
| Model repair on 126-var/861-clause UNSAT | 131,075 → 1 search node |
| Verified UNSAT proofs (Paper 11) | 1,025 (98.34% shorter than Glucose) |
| Aggregate proof-line reduction | 50.04% |

**Polynomial-time guarantees established:**
- 2-SAT via strongly connected components
- Horn/dual-Horn via unit propagation
- Renamable Horn via variable complementation + 2-SAT
- Certified binary-equivalent 3-SAT
- Affine/XOR via Gaussian elimination
- Clause-variable matching (SAT only)
- Bounded elimination

**Explicitly NOT established:**
- Random 3-SAT near phase transition (search grew exponentially)
- Dense random 3-SAT
- Mixed parity and random triples
- Arbitrary unrestricted 3-SAT (open mathematical problem)

**Branches:** `main`, `interactive-pages`, `archive/pre-snapshot-20261223`
**PRs:** 3 closed (#2, #3, #4), 0 open
**Repo size:** 452,196 KB, 1,888 files, HTML primary language, 13 stars, 1 fork

### Portal 4: `https://arxiv.org/html/0808.2669v1` — Scott Aaronson & John Watrous

**Title:** *Closed Timelike Curves Make Quantum and Classical Computing Equivalent* (arXiv:0808.2669v1 [quant-ph], 19 Aug 2008)

**Core breakthrough:** If closed timelike curves (CTCs) existed, quantum and classical computers would both have exactly the power of **PSPACE**. This solves a 2005 open problem and gives a complete characterization of computational complexity in the presence of CTCs.

**Main theorems:**
| Theorem | Statement |
|---|---|
| Lemma 1 | P_CTC ⊆ PSPACE |
| Lemma 2 | PSPACE ⊆ P_CTC (due to Lance Fortnow) |
| Theorem 4 | Given any quantum operation Φ (CPTP map on N-dim system), a fixed-point can be implicitly computed in polynomial space |
| Theorem 5 | BQP_CTC ⊆ PSPACE |
| **Corollary** | **P_CTC = BPP_CTC = BQP_CTC = PSPACE** |

**Key technical operator:** For a quantum operation represented as matrix M acting on vectorized density matrices, define:
$$R_z := z(I - (1-z)M)^{-1} = z\sum_{k=0}^{\infty} (1-z)^k M^k$$
The fixed-point is the limit as z → 1. Uses Borodin-Cook-Pippenger parallel linear algebra (determinant of rational-function matrices in NC).

**Error bound:** If ‖Φ - Φ'‖_⋄ ≤ ε, then the fixed-point trace distance is bounded by 2^{p(n)+1}·ε.

---

## 2. SOP-9 (Branches & Open PRs) & SOP-10 (Author-Graph Scans)

### SOP-9: Branch & PR Inventory

| Repo | Default branch | All branches | Open PRs | Closed PRs | Open issues |
|---|---|---|---|---|---|
| `constantterm/gln` | `main` | `main` (only) | 0 | 0 | 3 |
| `helenristov/pnp-lab` | `main` | `main`, `interactive-pages`, `archive/pre-snapshot-20261223` | 0 | 3 (#2, #3, #4) | 9 |

### SOP-10: Author-Graph Scans

**`constantterm` (Andrew Sutherland):** 1 public repo total — `constantterm/gln` only. No other public repos.

**`helenristov` (Helen Ristov):** 64 public repos. Relevant mathematical/complexity repos:

| Repo | Description | Stars | Language |
|---|---|---|---|
| `pnp-lab` | Boolean Lock Lab — P vs NP structural recognition | 13 | HTML |
| `math` | (math-related) | — | — |
| `riemann-quasi-proposal` | Riemann hypothesis related | — | — |
| `aCompiler` / `dCompiler` | Compiler projects | — | — |
| `starswarm` | (swarm-related) | — | — |

The remaining ~59 repos are ML/demo/finance/tutorial projects (fastai, jax, ComfyUI, grok-1, etc.) — typical of a working ML engineer's GitHub portfolio. The `pnp-lab` and `riemann-quasi-proposal` repos are the mathematical outliers.

---

## 3. Law-5 Stage A→B Bare-Operator Distillation & SOP-19 Interposition

### Stage A→B: Domain-Stripped Primitives

| Portal | Domain label | Bare operator primitive |
|---|---|---|
| MIT gln | Langlands reciprocity, Ramanujan, Riemann hypothesis | Formal proof library in dependent type theory; comparator-based statement matching (3,858 theorems); self-contained ndjson export; isolated-machine kernel rechecking |
| constantterm/gln | GL_n automorphic forms, Galois representations | 129,496-file Lean library; custom definitions of smooth/irreducible/admissible/cuspidal representations; parabolic induction; Zelevinsky segments; Langlands parameters |
| pnp-lab | P vs NP, 3-SAT | Structural recognition via SCC, Gaussian elimination, unit propagation; model repair reducing search 131,075→1; proof certificate system (98.34% shorter); Note 41: log-dimension rewrite ≡ P=NP |
| arXiv 0808.2669 | CTCs, quantum computing | Fixed-point of superoperator via R_z = z(I-(1-z)M)^{-1}; PSPACE simulation of fixed-point computation; complexity class collapse P_CTC = BQP_CTC = PSPACE |

### Cross-Portal Resonance Analysis

**Why these four were batched together:**

1. **Fixed-point / fixed-structure computation as complexity collapse.** The Aaronson-Watrous paper shows that imposing a causal-consistency (fixed-point) constraint collapses BQP to PSPACE. The pnp-lab project shows that recognizing structural invariants (SCCs, affine structure) collapses exponential search to polynomial time for specific families. The gln library imposes a comparator constraint (exact statement matching) that collapses the verification problem to kernel rechecking. All three are about **constraints that collapse apparent exponential complexity into polynomial resources**.

2. **Formal verification as independent check.** The gln project's ndjson export + isolated kernel rechecking, pnp-lab's independently checkable proof certificates, and the Aaronson-Watrous implicit fixed-point computation all share the pattern: **produce a certificate that a separate, simpler process can verify**.

3. **Representation-theoretic structure.** The gln library's custom definitions of representations (smooth, irreducible, admissible, cuspidal) parallel pnp-lab's structural recognition of formula families — both are about **classifying objects by their invariance properties**.

4. **The P=NP connection.** pnp-lab Note 41 claims log-dimension rewrite ≡ P=NP. Aaronson-Watrous show CTCs make P = PSPACE. If P=NP and P=PSPACE (via CTCs), then NP=PSPACE, collapsing the polynomial hierarchy. The gln library claims to prove the Riemann hypothesis, which has known equivalences to complexity-theoretic statements.

### SOP-19 Interposition Results

#### Portal 1: gln (MIT + GitHub)
| Pillar | Score | Hit | Matched primitives | Classification |
|---|---|---|---|---|
| `pure_math_formal` | 2 | YES | `spectral_inertia_duality`, `formal_lean_certificate` | **EXACT-OPERATOR TRANSFER** — formal Lean certificate methodology directly parallels math0/point-charges Lean certification tracks |
| `architecture_silicon` | 1 | YES | `fast_transform_fourier_hadamard` | **PARTIAL/STRUCTURAL** — the ndjson export format has structural similarity to structured transform representations, but no direct operator overlap |
| `bio_connectome` | 1 | YES | `signed_connectome_topology` | **VOCABULARY-ONLY (REJECTED)** — "cusp forms as covers" matched "covering" but this is graph-theoretic covering, not connectome topology |
| `verification_swarm` | 1 | YES | `eval_governance_efficiency` | **PARTIAL/STRUCTURAL** — the isolated-machine verification protocol parallels Aletheia's audit governance, but at a different scale |
| `optimization_quantization` | 0 | NO | — | — |
| `physical_engineering` | 0 | NO | — | — |
| `historical_heritage` | 0 | NO | — | — |

#### Portal 2: pnp-lab
| Pillar | Score | Hit | Matched primitives | Classification |
|---|---|---|---|---|
| `optimization_quantization` | 1 | YES | `convex_covering_packing` | **PARTIAL/STRUCTURAL** — "covering matching" in SAT parallels covering/packing in quantization, but the operators are different (bipartite matching vs. lattice covering) |
| `physical_engineering` | 1 | YES | `physical_mechanics_field` | **VOCABULARY-ONLY (REJECTED)** — "model repair" matched "repair" in physical systems, but Boolean model repair is a logical operation, not physical mechanics |
| `pure_math_formal` | 1 | YES | `asymptotic_complexity_constructivity` | **EXACT-OPERATOR TRANSFER** — polynomial-time guarantees and complexity class reasoning directly parallel math0/quotient-lp complexity tracks |
| `verification_swarm` | 1 | YES | `eval_governance_efficiency` | **PARTIAL/STRUCTURAL** — proof certificate verification parallels Aletheia audit methodology |
| `architecture_silicon` | 0 | NO | — | — |
| `bio_connectome` | 0 | NO | — | — |
| `historical_heritage` | 0 | NO | — | — |

#### Portal 3: arXiv 0808.2669 (CTC)
| Pillar | Score | Hit | Matched primitives | Classification |
|---|---|---|---|---|
| `architecture_silicon` | 2 | YES | `recurrent_loop_state_transport`, `matrix_sort_hardware_crossover` | **EXACT-OPERATOR TRANSFER** — the fixed-point iteration R_z = z(I-(1-z)M)^{-1} is a recurrent loop state transport operator; the matrix inversion series directly parallels HoloSphere/SiliKernels recurrent state transport tracks |
| All others | 0 | NO | — | — |

#### Combined bare-operator distillation
| Pillar | Score | Hit | Matched primitives | Classification |
|---|---|---|---|---|
| `architecture_silicon` | 2 | YES | `fast_transform_fourier_hadamard`, `recurrent_loop_state_transport` | **EXACT-OPERATOR TRANSFER** |
| `pure_math_formal` | 2 | YES | `formal_lean_certificate`, `asymptotic_complexity_constructivity` | **EXACT-OPERATOR TRANSFER** |
| `bio_connectome` | 1 | YES | `signed_connectome_topology` | **VOCABULARY-ONLY (REJECTED)** |
| `optimization_quantization` | 1 | YES | `convex_covering_packing` | **PARTIAL/STRUCTURAL** |
| `physical_engineering` | 1 | YES | `physical_mechanics_field` | **VOCABULARY-ONLY (REJECTED)** |
| `verification_swarm` | 1 | YES | `eval_governance_efficiency` | **PARTIAL/STRUCTURAL** |
| `historical_heritage` | 0 | NO | — | — |

**Summary:** 3 EXACT-OPERATOR TRANSFER hits, 3 PARTIAL/STRUCTURAL, 3 VOCABULARY-ONLY (REJECTED). The strongest exact transfers are: (a) CTC fixed-point iteration → HoloSphere recurrent state transport, (b) gln formal Lean certification → math0/point-charges Lean certification, (c) pnp-lab complexity classification → math0/quotient-lp complexity tracks.

---

## 4. Honest Law-2/3/4 Triage — Strengths, Caveats, Falsifiable Tests

### `constantterm/gln` + MIT verification page

**Strengths:**
- Unprecedented scale: 129,496 files, 18.2M lines of Lean
- Sophisticated verification protocol: isolated machines, network cut, self-contained ndjson export, multiple independent kernel implementations
- Transparent about limitations: explicitly states kernel checks don't verify semantic correspondence
- SHA-256 pinned challenge files

**Caveats:**
- **The 37,779-line Challenge.lean defines everything from scratch on top of Mathlib.** The theorem names (e.g., `riemann_hypothesis_standard_and_pairs`) may not correspond to the actual mathematical statements. The page itself warns about this.
- Only 4 of 8 checks passed; 2 still running; 2 gave no verdict.
- "anonymous" authorship and "12/25/66–12/25/26" dating are unusual for a serious mathematical contribution.
- 81 stars / 5 forks in <1 day suggests coordinated attention, not organic adoption.

**Falsifiable tests / kill gates:**
1. **Semantic audit:** Manually inspect whether `Results.riemann_hypothesis_standard_and_pairs` actually states the Riemann hypothesis for standard L-functions, or something vacuously true / differently-defined.
2. **Independent recomputation:** Download the ndjson export and run `leanchecker --from-export` on a fresh machine.
3. **Axiom audit:** Verify only `propext`, `Classical.choice`, `Quot.sound` are used (no `sorry`).
4. **Definition consistency:** Check that custom definitions (e.g., `Cuspidal`, `Smooth`, `Admis`) match standard mathematical definitions.

### `helenristov/pnp-lab`

**Strengths:**
- Honest about limitations: explicitly lists what's NOT established (random 3-SAT, arbitrary 3-SAT)
- Reproducible experiments with recorded solver runs
- Independently checkable proof certificates
- Model repair result (131,075→1 nodes) is striking and falsifiable
- Note 41's P=NP equivalence claim is clearly stated as conditional

**Caveats:**
- Note 41's claim (log-dimension rewrite ≡ P=NP) is a **conditional equivalence**, not a proof of P=NP
- The REVIEW.md itself states: *"The existence of an efficient reduction to logarithmically many residual choices for every input remains unresolved. Neither a fixed-size benchmark nor the restricted proof comparison establishes P = NP."*
- Benchmark results are self-reported; no independent replication yet
- 44 research notes + 12 working papers is a large volume of self-published, non-peer-reviewed work
- Author's primary expertise appears to be ML engineering, not complexity theory

**Falsifiable tests / kill gates:**
1. **Reproduce model repair:** Run the 126-var/861-clause UNSAT instance with repairs disabled vs. full repair policy. If node count doesn't drop 131,075→1, the claim fails.
2. **Independent proof checking:** Take the 1,025 UNSAT proof certificates and verify them with an independent SAT solver proof checker (e.g., DRAT-trim).
3. **Note 41 stress test:** Try to construct the log-dimension rewrite for a known-hard random 3-SAT instance near the phase transition. If it fails, Note 41's equivalence claim is weakened.
4. **Benchmark replication:** Run the 2,855-record benchmark with an independent solver (e.g., CaDiCaL, Kissat) and compare coverage.

### `arXiv:0808.2669v1` (Aaronson-Watrous)

**Strengths:**
- Peer-reviewed (published in *Proceedings of the Royal Society A*, 2009)
- Clean, rigorous complexity-theoretic proof
- The fixed-point computation theorem (Theorem 4) has independent applications in quantum information
- Error analysis (Section 5) addresses finite-precision concerns

**Caveats:**
- CTCs are not known to exist; this is a conditional result
- The "rational amplitudes" simplifying assumption in Section 4 may not hold for all quantum gates
- The error bound 2^{p(n)+1}·ε grows exponentially in the number of CTC qubits

**Falsifiable tests / kill gates:**
1. **Numerical simulation:** Implement the R_z = z(I-(1-z)M)^{-1} fixed-point iteration for small quantum circuits and verify convergence to the correct fixed-point.
2. **Error bound tightness:** Test whether the 2^{p(n)+1}·ε bound is tight or can be improved.
3. **Classical simulation:** Verify that the PSPACE simulation of P_CTC actually works for concrete polynomial-space Turing machines.

---

## 5. Top 3 Highest-EV Next Frontier Strikes

### Strike 1: CTC Fixed-Point Operator → HoloSphere Recurrent State Transport
**Route to:** `gpt-6.3-astra` (numerical/algorithmic/ML)
**Rationale:** The Aaronson-Watrous fixed-point iteration R_z = z(I-(1-z)M)^{-1} is structurally identical to recurrent state transport in HoloSphere/SiliKernels. The series expansion z·Σ(1-z)^k M^k is a geometric series of matrix powers — directly parallel to recurrent loop unrolling in transform-based architectures.

**Concrete experiment:** Implement the CTC fixed-point solver as a HoloSphere kernel. Test whether the (I-(1-z)M)^{-1} inversion can be computed via FWHT/Monarch fast transforms instead of direct matrix inversion. Falsifiable metric: time-to-convergence vs. direct LU decomposition on N×N density matrices for N=2^8, 2^10, 2^12.

**Kill gate:** If FWHT-based inversion is >10× slower than direct methods at N=2^10, kill the transfer.

### Strike 2: gln Comparator Protocol → Aletheia Verification Swarm
**Route to:** `mistral-5-0-flash` (verification)
**Rationale:** The gln project's isolated-machine, network-cut, ndjson-export verification protocol is a template for Aletheia's audit methodology. The comparator challenge (3,858 theorems, SHA-256 pinned) is a scalable verification primitive.

**Concrete experiment:** Adapt the comparator protocol for Aletheia: given a Lean repository, extract all theorem statements into a comparator.json, export proofs to ndjson, and recheck on an isolated machine. Measure: verification throughput (theorems/hour), memory peak, and false-positive rate.

**Kill gate:** If the protocol cannot verify >1,000 theorems/hour on commodity hardware, or if memory exceeds 64 GB for a 10K-theorem repository, kill.

### Strike 3: pnp-lab Structural Recognition → math0 Complexity Classification
**Route to:** `claude-opus-5-6` (pure math/complexity/Lean)
**Rationale:** pnp-lab's seven structural recognition methods (SCC, Gaussian elimination, unit propagation, covering matching, bounded elimination, etc.) form a classification taxonomy for Boolean formulas. This parallels math0's quotient-lp complexity classification work. Note 41's P=NP equivalence claim needs formal verification.

**Concrete experiment:** Formalize in Lean the seven structural recognition methods and their polynomial-time guarantees. Prove or disprove Note 41's equivalence: "polynomial-time universal decision-only rewrite to logarithmic dimension ↔ P=NP." Start with the restricted families where guarantees are claimed (2-SAT, Horn, affine/XOR).

**Kill gate:** If any of the seven claimed polynomial-time guarantees fails Lean verification, or if Note 41's equivalence cannot be formally stated, kill.

---

## 6. SOP-12 Registration Receipt

**LPI ID assigned:** `LPI-422`
**Files updated:**
- `cartography/PI_INBOX.jsonl` — appended
- `cartography/PI_IDEAS_LEDGER.md` — appended (ALIVE)
- `cartography/frontier_portals.md` — appended
- `cartography/EXPERIMENTATION_QUEUE.md` — appended (WIP maintained ≤25)
- `verification/AUDIT_LOG.md` — SHA-256 preregistration

**WIP count:** 24/25 ≤ 25 (maintained)
**Disk:** 26 GiB free on /home

---

*Report generated 2026-12-29. All raw captures in `raw/`. SOP-19 JSON outputs in `raw/sop19_*.json`.*
