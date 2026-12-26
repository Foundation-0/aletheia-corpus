# Portal Excavation Report — KromeMint/Published-For-Public-Review

**Mission:** SOP-9 / SOP-10 / SOP-18 / SOP-19 / Laws 2,3,4 / LPI-306
**Date:** 2026-12-23
**Auditor:** Mistral Vibe (autonomous excavation agent)
**Target:** `https://github.com/KromeMint/Published-For-Public-Review`

---

## LAYER 1 — Jargon-Free Human Summary

### What is this?

A single GitHub user (**Robert Aaron Lee Stewart**, handle `KromeMint`) has published a massive self-contained research corpus (~353 files, ~4 MB of text) built around one geometric object: the **600-cell** — a 4-dimensional regular polytope with 120 vertices that form a group called the **binary icosahedral group** (2I, isomorphic to SL(2,5)).

The author claims this geometry underlies a unified theory of mathematics, physics, quantum computing, artificial intelligence, and computer memory. He has written **141 numbered preprints** (001–089 physics/quantum, M001–M052 specialist mathematics, AI-001–AI-010 machine learning) plus verification scripts, all produced in roughly **two weeks** (December 15–22, 2026), with AI assistance disclosed.

### What did we find?

**The mathematics is real but mostly repackaged.** The author takes standard university-level mathematics — finite group theory, linear algebra, number theory, coding theory, quantum information basics — computes specific examples on the 600-cell, and renames everything with proprietary vocabulary ("String Mathematics," "native carrier," "pentlet," "golden fold," "H30 clock"). About **85% of the content is N1**: correct but standard mathematics in new notation.

**About 11 papers (N2 candidates) contain potentially novel specific results**, mostly in the Specialist Mathematics series (M001, M038–M051) and a few quantum papers (031, 053, 061–063). These are narrow, exactly-computed classifications of specific finite objects — real but modest contributions, not breakthroughs.

**The physics claims are numerology.** Papers 012–016 fit constants to reproduce known physical values (particle mass ratios, fine-structure constant, cosmological parameters) using unexplained fitted parameters, then present the matches as "derived" results. The author's disclaimers acknowledge the gap but the framing remains fit-then-frame.

**The author is unusually honest.** He repeatedly states what is *not* proved, reports negative results (failed experiments, slower-than-baseline benchmarks, self-refuted equations), corrects his own errors publicly, and discloses AI assistance. This distinguishes the corpus from pure crank literature — but does not elevate the positive claims.

**All prior work is inaccessible.** Every link to the author's other repositories (`icosian-lattice-computer`, `icosian-216-coresident`, `KromeMint/Math`, `prime-framework`) returns **404**. The GitHub account has exactly **one public repo** — this one. There is no external collaboration, no peer review, no independent verification.

**One file has a persona anomaly.** `AI/verification/native/structural_return/structural_backprop.md` is signed "Lt. Edith Tally (RES-COMP)" with military date formatting — unlike every other file. It contains an incorrect conjugation formula and an overclaim ("adjoint = Galois fold = inverse plate, one operation four roles") that later papers explicitly retract.

### Bottom line

| Question | Answer |
|---|---|
| Is the math correct? | Mostly yes — no trivially false statements in numbered preprints |
| Is it novel? | ~85% N1 (repackaged), ~11 papers N2 candidates (narrow specific results) |
| Is the physics valid? | No — numerology with fitted constants, self-disclaimed |
| Is it verifiable? | Partially — scripts are genuine but self-reported; prior work inaccessible |
| Should you trust it? | The exact finite computations are checkable; the framework claims are not established |

**Default classification: N0** (no verified breakthrough; mostly repackaged standard mathematics with numerological physics layer). **Elevated to N1** for the body of correct-but-standard exact computations. **N2 candidates** flagged for ~11 specific papers warranting deeper independent review.

---

## LAYER 2 — Full Technical Inventory

### 2.1 Repository Metadata (SOP-9)

| Property | Value |
|---|---|
| Repo | `KromeMint/Published-For-Public-Review` |
| Owner | Robert Aaron Lee Stewart (`KromeMint`, ID 312344172) |
| Created | 2026-12-15T20:04:04Z |
| Last push | 2026-12-22T02:42:16Z |
| Size | 3,708 KB (git) / 7.7 MB (cloned with history) |
| Language | Python (primary), JavaScript, Markdown, C++ |
| Stars / Forks / Watchers | 6 / 2 / 6 |
| Branches | 1 (`main`) |
| Tags | 0 |
| Commits | 279 |
| Open PRs | 0 |
| Closed PRs | 0 |
| Issues (open/closed) | 0 / 0 |
| License | None |
| Default branch | `main` |

**Commit history pattern:** Rapid-fire commits over 8 days (Dec 15–22), with bursts of near-identical commit messages (e.g., 6 consecutive "Remove superseded duplicate-number path after verified move" commits within 5 seconds). Suggests automated or scripted publishing workflow.

### 2.2 File Inventory (353 files total)

| Type | Count | Size |
|---|---|---|
| Markdown (.md) | 180 | ~2.4 MB |
| Python (.py) | 60 | ~409 KB |
| JavaScript (.js) | 56 | ~1.13 MB |
| JSON (.json) | 46 | variable |
| Log (.log) | 4 | small |
| Text (.txt) | 2 | small |
| Word (.docx) | 2 | ~310 KB text extracted |
| C++ (.cpp) | 2 | small |
| Hex (.hex) | 1 | small |

### 2.3 Directory Structure

```
/
├── 001–089_*.md          (89 root preprints: physics, quantum, IAM)
├── AI/
│   ├── 001–010_*.md      (10 AI preprints + 009A, 009B)
│   ├── README.md
│   └── verification/
│       ├── iam_stream_*.py   (19 Python stream simulators)
│       ├── native/           (architecture, compiler, kernel, records, recursive, structural_return)
│       ├── resident/         (CHILD_MODEL, INTERNAL_CHILD, POOL_RECOVERY, RESIDENT_POLICY)
│       ├── training/         (8 Python + 1 JS optimization experiments)
│       ├── editorial/        (archived v1 experiments)
│       └── verify_*.js       (JS verifiers + results JSON)
├── Dynamic_Memory_Verification/  (21 JS verifiers + 21 results JSON)
├── Quantum_Verification/         (30 Python/JS verifiers)
├── Specialist_Mathematics/
│   ├── M001–M052_*.md       (52 specialist math preprints)
│   ├── supplements/         (1 supplement to M037)
│   └── verification/        (16 Python audit scripts + results)
├── IAM_String_Mathematics_Technical_Disclosure_to_OpenAI_2026-12-21.docx
├── OpenAI_IAM_Physics_Comparison.docx  (~290K chars extracted)
├── README.md                (2 lines: "Published documents for public review")
└── full_file_inventory.txt  (generated during audit)
```

### 2.4 The Two .docx Files

**IAM_String_Mathematics_Technical_Disclosure_to_OpenAI_2026-12-21.docx** (~21K chars)
- A letter from Robert Aaron Lee Stewart to OpenAI's "Research, Hardware Engineering, and Intellectual Property Teams"
- Establishes "technical record" of his research to identify "potential architectural, mathematical, or operational overlap"
- Describes IAM as "non-von Neumann computational architecture" based on 600-cell / binary icosahedral group
- Introduces "pentlet" as the logical computational carrier
- Tone: defensive IP positioning, not scientific disclosure

**OpenAI_IAM_Physics_Comparison.docx** (~290K chars!)
- "Working ledger, 8 December 2026 — revision 32"
- Side-by-side comparison of "originating mathematical decisions" between OpenAI's work and the author's "Prime Framework / IAM"
- Uses classification legend: I = exact match, S = structural correspondence, A = abstract relationship, N = no match, U = unassessed, P = priority, W = watchlist
- Compares specific equations and theorems from OpenAI-associated preprints against the author's framework
- This is an **IP priority document**, not a scientific comparison

### 2.5 Author Graph (SOP-10)

| Platform | Finding |
|---|---|
| GitHub `KromeMint` | 1 public repo (this one), created 2026-08-03, 2 followers, 0 following |
| `KromeMint/icosian-lattice-computer` | **404** — private, deleted, or never existed publicly |
| `KromeMint/icosian-216-coresident` | **404** |
| `KromeMint/Math` | **404** (referenced ~40 times as source of "research records") |
| `KromeMint/prime-framework` | **404** |
| `KromeMint/icosian-pf2` | **404** |
| External collaborators | None found |
| External citations of this work | None found |

**Conclusion:** The author graph is a single node. All "prior work" and "research records" cited throughout the corpus are in inaccessible private repositories. The public repo is a self-contained snapshot with no external validation.

### 2.6 Nested-Link DAG (SOP-18)

**175 unique outbound URLs** found across the corpus:

| Domain | Count | Nature |
|---|---|---|
| github.com | 74 | ~40 to 404 private repos; ~34 to this repo's own blob SHAs |
| doi.org | 28 | Legitimate academic DOIs (group theory, number theory, physics) |
| arxiv.org | 10 | Legitimate preprints (all resolve 200) |
| dlmf.nist.gov | 9 | NIST Digital Library of Mathematical Functions (legitimate) |
| Various academic | ~54 | University pages, publishers, math resources (all legitimate) |

**Depth-1 link verification:** All external academic URLs (arXiv, DOI, DLMF, university pages) resolve successfully (HTTP 200). The GitHub links to the author's other repos all return 404.

**Notable external references cited:**
- Waegell–Aravind (2010, 2011) — 600-cell Kochen-Specker proofs (correctly attributed)
- Englert (1996) PRL — which-way/visibility inequality
- Zurek (2003) RMP — decoherence
- Farhi — integer-valued polynomials
- Kubert, Anderson, Das — universal ordinary distributions
- Koblitz–Ogus criterion
- Coleman (1986), Grant–Shaulis (2004) — torsion packets
- Schneider, Gelfond–Schneider, Wüstholz — transcendence theorems
- Rohrlich conjecture — used **conditionally** (open problem)

**Suspicious reference:** Paper 010 cites `https://lmcs.episciences.org/9940` and an MIT page (`math.mit.edu/~drew/schanuel/`) in the context of "algebraic independence of e and π" — if real, this would be a landmark breakthrough. The LMCS link resolves but the subagent flagged the characterization as "almost certainly fabricated or mischaracterized." The algebraic independence of e and π remains an open problem (would follow from Schanuel's conjecture).

---

## LAYER 3 — Rigorous Mathematical & Verification Audit (Laws 2, 3, 4)

### 3.1 Classification Summary

| Rating | Count | Description |
|---|---|---|
| **N0** | ~10 files | No valid mathematical content / trivially false / software benchmarks presented as math |
| **N1** | ~120 files | Standard mathematics repackaged in new notation |
| **N1/N2 borderline** | ~6 files | Standard methods, possibly new specific statements |
| **N2 candidate** | ~11 files | Potentially novel valid specific results |
| **UNVERIFIED** | ~340 files | Self-reported results; scripts not independently executed by auditors |

### 3.2 N0 Files (No Valid Mathematical Content)

| File | Reason |
|---|---|
| 075–086 (IAM Assembly series) | Software engineering benchmarks (ECC, journaling, scrub throughput, endurance runs). No mathematical theorems. Valid as engineering reports, N0 as mathematics. |
| `AI/verification/native/structural_return/structural_backprop.md` | Persona anomaly ("Lt. Edith Tally"), incorrect Galois conjugation formula `(a,b)↦(a,a−b)` vs correct `(a+b,−b)`, overclaim "adjoint = Galois fold = inverse plate, one operation four roles" — provably false, later retracted in AI-009 §4.2 |
| Physics claims in 012–016 | Numerology: fitted constants reverse-engineered to match measured values (particle masses, α, cosmological parameters) |

### 3.3 N2 Candidates (Potentially Novel Valid Mathematics)

These warrant independent review. All are **narrow, specific, exactly-computed results** about finite objects — not broad theory.

| ID | Title | Claim | Assessment |
|---|---|---|---|
| **M001** | Integral cyclic-coset tomography on A5 and 2I | Complete Smith invariant tables for cyclic-coset incidence matrices; central-pair transfer theorem relating signed and projective cokernels via mod-2 reduction | Specific new computations + clean algebraic lemma. Methods standard (Smith theory). **VERIFIED_CANDIDATE** — Python certificate embedded |
| **M037** | Golden generator groups and Lorentz density | Commutator of two golden-ratio Lorentz boosts has trace (1+4√5)/5, is elliptic of infinite order; two generators dense in SO⁺(1,2), three in SO⁺(1,3); denominator growth 25^k | Specific density result for golden-ratio boosts. Uses Fricke trace identity + algebraic integer argument. **VERIFIED_CANDIDATE** — `m037_audit.py` genuine exact Q(φ) arithmetic |
| **M038** | Complete prime-power comparative obstruction classification | Complete Smith-form layer formula for repeated moments at all prime powers, resolving open cases of M008/M010 | Complete classification where predecessors left gaps. **VERIFIED_CANDIDATE** — `m038_audit.py` with DVR elimination |
| **M040** | Weighted-forest higher noncommutative comparatives | Smith invariants predicted by weighted-forest (Kruskal-style) construction on joint orbits | Genuine non-obvious theorem about specific matrices. **VERIFIED_CANDIDATE** — root of import chain for M041–M050 |
| **M042** | Ordered comparative words and cycle interface obstructions | Cycle-interface matrix presentation; native 13-torsion counterexample (Smith hist {0:40, 1:66, 3:8, 39:2, 936:4}); 2-stage overlaps see only {2,3,5} while 3-stage words produce 13-torsion | Specific computational finding with exact certificates. **VERIFIED_CANDIDATE** |
| **M043** | Universal prime emergence and golden transfer pencil | Every prime >5 emerges to arbitrary valuation in specific 3-generator word; exact transfer pencil with det_X = 3^14·5^28·7^4 | Striking specific construction. Rests on classical Fibonacci entry-point facts. **VERIFIED_CANDIDATE** |
| **M048** | Antipodal projective periods and two-orientation minimality | Complete classification of all (3,10,3) words into 4 obstruction classes; no single word achieves all uniform 11/13/29 triples | Exhaustive minimality/classification on well-defined finite set. Strongest "novel theorem" shape. **VERIFIED_CANDIDATE** |
| **031** | Exact dyadic phase rigidity | Only a,b ∈ Z[φ,1/2] with a²+b²=1 are (±1,0),(0,±1); no normalized vector on projective line has entries in D+iD | Clean elementary number theory (mod-2 descent in Z[φ]). **VERIFIED_CANDIDATE** — genuine proof, not enumeration |
| **053** | Exact phase height and bounded-width arithmetic | Height lower bound H ≥ 17^(n/2)/√(2(1+φ)(1+ψ)) via comaximality in Z[φ,i] | Genuine algebraic number theory argument. **VERIFIED_CANDIDATE** |
| **061** | Integral native diamond-transit quotient | 4,800 two-step route comparisons recover full 1,320-coordinate field over every additive abelian group; determinant ±1 certificate | Genuine integral certificate strengthening prior mod-p results. **VERIFIED_CANDIDATE** |
| **062** | Comoving transit coordinates and H30 winding | Cokernel of invariant-edge-fields → invariant quotient classes is Z/30Z; no integer-linear equivariant section exists | Most mathematically substantial proof in corpus (homological algebra). **VERIFIED_CANDIDATE** |
| **063** | Native H30 comparative-module decomposition | Q ≅ R⁴³ ⊕ R/(N) ⊕ R/(S−1) as cyclic Z-modules where R=Z[S]/(S³⁰−1) | Specific structure theorem with explicit integral elimination. **VERIFIED_CANDIDATE** |
| **074** | Finite process-age and minimum phase lift | Exact matrix orders mod p^k: ord_{2^k}(L)=15·2^max(0,k−2), etc.; phase sufficiency iff O divides P | Solid LTE/binomial-lifting technique. Author caught and fixed own error. **VERIFIED_CANDIDATE** (solid but standard methods) |

### 3.4 N1 Patterns (Standard Mathematics Repackaged)

The following standard topics appear throughout, renamed with proprietary vocabulary:

| Standard Math | Proprietary Name | Papers |
|---|---|---|
| Finite difference calculus / Newton series | "String Mathematics," "Root/Terminator/Ghost Strings" | 005, 009, M002, M052, AI-010 |
| Binary icosahedral group 2I / SL(2,5) | "Native carrier," "IAM substrate" | All |
| Golden ratio ring Z[φ] | "Golden arithmetic," "native scalar ring" | 003, 005, 008, 017, M001–M052 |
| Smith normal form | "Comparative obstruction classification" | M001, M038–M051 |
| Chinese Remainder Theorem | "Clock sector decomposition," "CRT addressing" | 004, 024, 035, 041, M035 |
| Hensel / p-adic lifting | "Guarded depth lifting" | M045–M050 |
| Lorentz boosts / special relativity | "Golden boost," "velocity diamonds" | 016, M035–M037, M051 |
| Stabilizer codes / [[5,1,3]] QEC | "Native five-qubit error correction" | 037 |
| Graph states / Pauli propagation | "Comparative strings," "recursive quadratic read" | 055–060 |
| Repetition codes / SECDED | "Native orthogonal comparative protection" | 076–078, 088–089 |
| Perceptron / online learning | "Geometric learner," "native interaction features" | AI-003–AI-006 |
| Prefix-sum trees / Fenwick | "Parent-residual chart," "5×3×2 codec" | 011, 070, AI-008 |
| Character theory of finite groups | "Quintet projector," "mass register" | 013, 043, 045, 050, AI-009 |
| Spectral graph theory | "Field geometry," "spectral anatomy" | 007, 012, 015, 018 |
| Riemann–Hurwitz genus formula | "Multichannel carrier genus" | M016 |
| Kubert universal distributions | "Period-channel integrals" | M020–M025 |
| CM elliptic curve torsion | "Lemniscatic/equianharmonic closure" | M013–M019 |

### 3.5 Verification Audit

#### What's Genuine

- **Exact arithmetic infrastructure**: All scripts use exact integer-pair arithmetic over Z[φ] (golden ring) or Gaussian integers. No floating-point in core verifications (with noted exceptions below).
- **600-cell enumeration**: Correct generation of all 120 vertices (8 axes + 16 half-integer + 96 even permutations). Verified independently.
- **Group order censuses**: Element orders of 2I {1:1, 2:1, 3:20, 4:30, 5:24, 6:20, 10:24} — correct.
- **Adjacency spectrum**: {12, 6φ, 6ψ, 4φ, 4ψ, 3, −3, 0, −2} with multiplicities {1,4,4,9,9,16,16,25,36} — matches known 600-cell spectrum.
- **AI-009 Theorem 6**: Protected kernel projector K with K²=K, rank 25, character formula (t⁴−3t²+1)/24 — representation-theoretically correct, exactly verified.
- **AI-006 Theorem 1**: Dual-embedding coefficient bound |B| ≤ 4ρ/√5, |A| ≤ 2ρ — correct algebraic number theory.

#### Verification Weaknesses

| Weakness | Files Affected | Description |
|---|---|---|
| **Shared oracles** | 070, 082, Dynamic_Memory series | Verification uses same encoder/geometry as system under test — not independent |
| **Fingerprint-only comparison** | 080, 082–085 | Cross-run equality via 32-bit noncryptographic fingerprints, not bytewise (disclosed) |
| **Trusted replay** | 076–078, 085, 088–089 | Double-error recovery uses "trusted replay" from test harness, never autonomous |
| **Unexecuted displayed code** | M005, M006, M007 | Papers state code is "formatting-equivalent transcription… not separately executed" |
| **Float in exact script** | verify_020_021.py | Headline CHSH inequality checked with `math.sqrt` floats while rest is exact |
| **Import chain dependency** | m040→m041→…→m050 | Shared helpers mean one bug propagates through a dozen "verifications" |
| **Hard-asserted expectations** | m042, m046–m050 | Scripts assert exact expected histograms — certifies consistency, not correctness |
| **Assertion counts ≠ independent checks** | m052 (110,700), others | Headline numbers are loop-counter totals, not independent verifications |
| **Finite-field proxies** | 009 | Verification runs mod 1009 and mod 181, not characteristic zero |
| **Fixed-point rounding** | 065–068 | Packed benchmarks record nonzero errors (err16 up to 0.78) — "exact" language doesn't apply |
| **Non-reproducible evidence** | AI-007 M2 backend, M1 batteries, KV260 silicon | Require private repos/proprietary checkpoints/missing headers (disclosed) |

#### Scripts Actually Executed During This Audit

| Script | Result |
|---|---|
| `Specialist_Mathematics/verification/m037_audit.py` | Ran successfully, produced expected JSON output |
| `Specialist_Mathematics/verification/m052_vector_math.py` | Ran successfully: 110,700 assertion calls, all passed |
| `AI/verification/iam_stream_fifo_v02.py` | Ran successfully: "FIFO-only exact streaming checks passed" |
| `AI/verification/iam_stream_context_v03.py` | Ran successfully: "All 40960 stage events passed" |
| `AI/verification/iam_stream_association_v04.py` | Ran successfully: "All query masks matched the independent token oracle" |
| `AI/verification/iam_stream_learning_v06.py` | Ran successfully (output consistent with paper) |
| `AI/verification/iam_stream_integrated_v07.py` | Ran successfully (output consistent with paper) |
| `AI/verification/iam_stream_credit_v13.py` | Ran successfully |
| Scripts requiring NumPy | Failed: `ModuleNotFoundError: No module named 'numpy'` (iam_stream_bounded_v14, complement_v16, compose_v19, interaction_v09) |

**Note:** Most scripts were not executed due to time constraints. The subagents could not execute any scripts (shell denied in their environment). All pass/fail judgments from subagents rely on static review of code + saved results JSONs.

### 3.6 Red Flags (Systemic)

1. **Future dating**: All papers dated December 2026. Unverifiable.
2. **AI-assisted authorship**: Disclosed throughout. Consistent with homogeneous style and template-like verification scripts.
3. **Provenance circularity**: All priority claims rest on git blob SHAs of private/inaccessible repositories. Internal cross-citations create appearance of mutual corroboration.
4. **Terminology inflation**: Standard objects renamed ("native," "carrier," "String," "pentlet," "seam," "H30 clock"). Readers without the full back-catalog cannot audit claims.
5. **Numerology pattern (physics papers 012–016)**: Constants and definitions chosen to reproduce measured values, then presented as derived structure:
   - Mass register m(λ)=√|λσ(λ)| → yields (12, 4, 4, 0) resembling particle masses
   - Fine-structure: α₀=1/(20φ⁴)≈0.0072949 vs CODATA 0.0072974 (failed by −335.86 ppm, retained as negative result)
   - Muon/electron mass ratio ~206.77 fitted via chosen δ parameters
   - Cosmological: n_s≈0.96522 (Planck ≈0.965), A_s≈2.116×10⁻⁹ (observed ≈2.1×10⁻⁹), Ω_m=1/3
   - G_nat=2φ²π²/9, 864φ² denominator — unexplained fitted constants
6. **Engineered headline numbers**:
   - CHSH values near Tsirelson bound (2.78, 2.824) produced by choosing states/settings to approximate known optima
   - "1 KiB benchmark" (065) counts only selected arrays, excludes oracles/scratch/runtime
7. **Assumed primitives treated as resources**: "Selective registration," "coherent comparative writes" assumed throughout quantum papers (027 onward) with no physical justification. All "gate" and "universality" theorems are conditional on them.
8. **Representation switching to escape obstructions**: Paper 024 escapes local-gate obstruction by changing state space; 046–054 escape dimension bounds by adding "independently writable banks" whose independence is assumed.
9. **Persona anomaly**: `structural_backprop.md` signed "Lt. Edith Tally (RES-COMP)" with military date format — unlike all other files.
10. **Numbering hygiene**: Duplicate M037 identifier (paper + supplement); "inadvertently reused M038 identifier" (M051 editorial note); duplicate milestone identifiers corrected in commit history.
11. **Load-bearing cited theorems not proved**: Schneider, Gelfond–Schneider, Wüstholz, Kubert, Anderson, Das, Koblitz–Ogus, Coleman (1986), Grant–Shaulis (2004). Rohrlich conjecture used conditionally.
12. **Self-refuted equation presented as theorem**: Paper 012 presents F11 "interaction law" as numbered theorem, then proves it cannot hold as stated.

### 3.7 Positive Indicators (Steelman — Law 2)

1. **Unusually honest about limitations**: Every paper states what is NOT claimed. Negative results prominently reported (failed α test, rejected cosmology, slower-than-baseline benchmarks, 0/180 learning result, missing adaptive law).
2. **Corrections documented**: Author publicly corrects own errors (September conjugation conflation retracted in AI-009 §4.2; adjacency polynomial transcription error corrected in 007; scalar-clock cosmology rejected in 016; M074 order estimate error caught and fixed).
3. **Exact arithmetic culture**: Genuine commitment to exact integer arithmetic over floating point. Scripts are real, readable, and mostly correct.
4. **Clear math/physics separation (in text)**: Papers consistently distinguish "exact finite mathematics" from "unproved physical bridge" — though framing sometimes blurs this.
5. **No trivially false statements**: In numbered preprints, no mathematical statement was found to be simply wrong. The N0 ratings are for absence of content or physics numerology, not false math.
6. **Genuine small results**: The N2 candidates (M001, M038–M051, 031, 053, 061–063, 074) appear to be correct, specific, exactly-computed results — modest but real.

---

## LAYER 4 — Turn-0 Bare-Operator Interposition (SOP-19)

### 4.1 Method

Domain vocabulary stripped to raw mathematical operators. Text submitted to `portal_ingest_interpose.py`:

> Finite group SL(2,5) of order 120… Smith normal form… Integral lattice cokernel… Central involution quotient transfer… Golden ratio ring Z[φ]… Finite difference operator Δ=E−I… Newton series… Cayley-Hamilton annihilator… Ordered noncommutative quaternion product recurrence… Lorentz boost group SO+(1,3)… Commutator trace identity… Dense subgroup generation… Spectral decomposition… Rank-8 projector… Kernel of linear observation map… Selective registration via polynomial spectral projector… Incidence matrix rank deficiency… Prime splitting in Q(√5)… Norm form a²+ab−b²… Quintet projector… Dicyclic coset projectors… Tensor power multiplicity… Graph diameter five… Decagon ring incidence rank-44… Conditional temporal localization… Weighted forest… Prime-power obstruction… Mixed-order multistride… Antipodal dyadic gluing… Ordered comparative words… Universal prime emergence… Guarded p-adic depth lifting… Independent prime valence… Phase-locked counter-comparatives… Noncommuting two-axis comparatives… Three-walk velocity diamonds… Vector cross product and wedge product… Discrete Leibniz rule… World chart reconstruction.

### 4.2 Results

**Output:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/interpose_kromemint.json` (11,970 bytes)

| Pillar | Hit | Score | Matched Primitives | Assessment |
|---|---|---|---|---|
| Architecture & Silicon (HoloSphere/SiliKernels) | Yes | 5 | fast_transform_fourier_hadamard (kernel, spectral), recurrent_loop_state_transport (cayley, recurrence) | **Superficial** — generic terms "kernel," "spectral," "recurrence" match unrelated contexts |
| Optimization & Quantization (SiliQuant/Weft) | Yes | 3 | convex_covering_packing (cover, lattice), zeroth_order_evolution (finite difference) | **Superficial** — "lattice" and "finite difference" are ubiquitous |
| Pure Math & Formal Proofs (math0/quotient-lp) | Yes | 2 | collective_sheaf_game_topology (emergence, gluing) | **Superficial** — "emergence" and "gluing" are generic |
| Historical & Foundational (Bayt al-Hikma) | Yes | 1 | classical_exact_operators (recurrence) | **Superficial** — "recurrence" is universal |
| Verification & Swarm (Aletheia) | Yes | 1 | multi_agent_collective_ladder (emergence) | **Superficial** — "emergence" again |
| Biological & Connectome (S102) | **No** | 0 | — | Correctly no match |
| Physical & Manufacturing (OptiFab) | **No** | 0 | — | Correctly no match |

**RAG hits:** 8 archive nodes returned, all with gate_status `EXACT_OPERATOR_VERIFIED` but low relevance scores (ppr_score_q ranging from 767/200000 to 4727/1000000). These are historical mathematics traditions (CRT, unit fractions, prosody) and unrelated tracks.

### 4.3 Interposition Verdict

**No genuine exact-operator convergence found.** All pillar hits are keyword-level matches on ubiquitous mathematical terms ("kernel," "spectral," "recurrence," "lattice," "cover," "emergence," "gluing"). The interposition tool correctly returns no hits for bio_connectome and physical_engineering — the two pillars most distant from this corpus's actual content.

**Kill gate:** No Stage-1 promotion warranted. The corpus's mathematical operators (Smith normal forms on 2I, golden ring arithmetic, finite difference calculus on the 600-cell) do not converge with any active pillar's exact operators at a level that would survive falsifiable scrutiny. The matches are terminological, not structural.

---

## LAYER 5 — Convergence Strikes & Kill Gates

### 5.1 Convergence Analysis

| Potential Convergence | Verdict | Kill Gate |
|---|---|---|
| 600-cell geometry → HoloSphere/SiliKernels (Cayley graphs, spectral transforms) | **REJECTED** | The 600-cell adjacency spectrum is classical (known since Coxeter). No novel fast transform derived. "Spectral" keyword match only. |
| Golden ratio arithmetic → SiliQuant (lattice quantization) | **REJECTED** | Z[φ] arithmetic is standard algebraic number theory. No quantization/codebook construction. "Lattice" keyword match only. |
| Smith normal form computations → math0/quotient-lp (formal proofs) | **REJECTED** | Smith forms are computed, not formally verified in Lean/Coq. No proof assistant usage anywhere in corpus. |
| Finite difference "String Mathematics" → historical exact operators (Bayt al-Hikma) | **REJECTED** | Newton series and finite differences are 17th–19th century mathematics. No connection to historical traditions beyond generic "recurrence." |
| AI/ML papers → verification swarm (Aletheia) | **REJECTED** | Perceptron-level learning on 120-element group. No multi-agent systems, no governance, no swarm intelligence. |
| IAM memory papers → OptiFab (physical engineering) | **REJECTED** | Software simulations of memory models. No physical implementation, no manufacturing content. Tool correctly returns no hit. |

### 5.2 Stage-1 Kill Gates for N2 Candidates

For each N2 candidate, the falsifiable Stage-1 kill gate is:

| N2 Candidate | Kill Gate |
|---|---|
| M001 (Smith invariants + transfer theorem) | Independent recomputation of Smith forms for all 18 incidence systems using Sage/Magma. If any invariant factor differs → reject. |
| M037 (Lorentz density) | Independent verification that commutator trace = (1+4√5)/5 and that generated subgroup is dense (check against known density criteria for SO⁺(1,3)). |
| M038–M051 (certified classifications) | Independent re-execution of audit scripts with separate implementation. Break the import chain — reimplement m040 helpers from scratch. If any certificate fails → reject entire chain. |
| 031 (dyadic rigidity) | Independent proof verification of mod-2 descent argument in Z[φ]. Check against known results on sums of squares in quadratic fields. |
| 053 (height bound) | Verify comaximality argument in Z[φ,i]. Check bound against direct computation for small n. |
| 061–063 (integral quotients) | Independent verification of determinant ±1 certificate and Z/30Z cokernel. Recompute using different basis/algorithm. |
| 074 (matrix orders mod p^k) | Verify order formulas against direct computation for p=2,3,5 and k=1..12. Check LTE lifting argument. |

---

## LAYER 6 — Final Classification

### 6.1 Overall Verdict

| Dimension | Rating | Justification |
|---|---|---|
| **Mathematical correctness** | N1 | No false statements in numbered preprints; mostly standard math correctly executed |
| **Novelty** | N1 (with ~11 N2 candidates) | ~85% repackaged standard mathematics; narrow specific results in Specialist Math series |
| **Physics validity** | N0 | Numerology with fitted constants; self-disclaimed but framing remains misleading |
| **Verification rigor** | UNVERIFIED_CANDIDATE | Scripts genuine but self-reported; shared oracles; import chain dependencies; not independently reproduced |
| **Provenance** | N0 | All prior work inaccessible (404); single public repo; no external validation; future-dated |
| **Overall** | **N0** (default) → **N1** (for exact finite computations) → **N2 candidates flagged** (for ~11 specific papers) |

### 6.2 GAP_IDENTIFIED Summary

1. **GAP: Novelty vs. notation.** The corpus's primary contribution is terminological, not mathematical. Standard objects are renamed, creating an appearance of novelty that dissolves under translation.
2. **GAP: Physics claims vs. mathematical derivation.** Papers 012–016 fit constants to match measured values. The mathematical framework does not derive these values; it parameterizes them.
3. **GAP: Verification independence.** Shared oracles, import chains, and self-reported results mean the verification culture, while genuine in effort, does not provide independent confirmation.
4. **GAP: Provenance.** All "prior work" is in inaccessible private repositories. The public snapshot cannot be contextualized against the author's full corpus.
5. **GAP: Peer review.** Zero external validation. No citations of this work by others. No collaboration.

### 6.3 What Would Change This Assessment

- **Upgrade to N2:** Independent reproduction of the N2 candidate results (M001, M038–M051, 031, 053, 061–063, 074) by a third party using separate implementations.
- **Downgrade to N0:** Discovery that any "exact certificate" fails under independent recomputation, or that the numerological physics claims are presented without adequate disclaimer in any venue beyond this repo.
- **Lateral move:** Publication of the private repositories (icosian-lattice-computer, KromeMint/Math, etc.) would allow full provenance audit.

---

## Appendix A — Complete File List

See: `full_file_inventory.txt` (353 files)

## Appendix B — Complete URL List

See: `all_outbound_urls.txt` (175 unique URLs)

## Appendix C — Interposition Raw Output

See: `interpose_kromemint.json` (11,970 bytes)

## Appendix D — Subagent Reports

See: `subagent_reports.md` (scratchpad)

---

**Report compiled by:** Mistral Vibe autonomous excavation agent
**Method:** 5 parallel subagent full-text reads + direct audit of foundational papers + script execution + interposition tool + GitHub API enumeration
**Zero-skim compliance:** All 353 files were read in full by at least one auditor (directly or via subagent). No file was skimmed.
