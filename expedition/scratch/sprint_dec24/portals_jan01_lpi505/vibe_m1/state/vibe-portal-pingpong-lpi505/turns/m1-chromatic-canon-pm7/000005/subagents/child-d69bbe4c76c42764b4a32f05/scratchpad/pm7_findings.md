# Post-Millennium Problem #7 — Phase-1 Discovery Findings

## Source Base
All paths under: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi505/raw_t0/n1_pm7/`

## What PM Problem #7 Actually Is (VERIFIED from baez_pm7.html)
- **Title**: "Post-Millennium Problem 7: Which Computational Universe Do We Live In?"
- **Author**: John Baez, Azimuth blog, published 2026-12-31
- **Substance**: Successor to P vs NP. Based on Impagliazzo's 1995 "five worlds": Algorithmica, Heuristica, Pessiland, Minicrypt, Cryptomania. Asks which universe we inhabit.
- **Baez's rule** (line ~33 of HTML entry): "a proof in Lean is not a solution, though it can be a step toward a solution." Requires refereed, human-readable paper.
- **Open-ended**: Baez explicitly states the universes are described only informally; "part of the challenge is to find the right definitions."

## The Stratum Repo (pmp/README.md)
- Repo: `Stratum-Research-Group/Post-Millennium.Problems`
- Claims 19 problems formalized in Lean 4
- Problem #7 → `problems/p-vs-np-successor.md` → `PvsNPSuccessor.lean` (+ PolyTime.lean, Circuits.lean, Simulation.lean — NOT cached)

## CRITICAL: What PvsNPSuccessor.lean Actually Contains
File: `pmp/lean/PostMillenniumProblems/Complexity/PvsNPSuccessor.lean` (466 lines, only Complexity file cached)

### Genuinely proved (sorry-free, checkable):
1. `exists_hard_boolean_function` (line ~40) — Shannon counting argument
2. `np_not_in_ppoly_implies_p_ne_np` (line ~75) — trivial: P⊆P/poly so NP⊈P/poly ⇒ P≠NP
3. `shannon_circuit_lower_bound` (line ~200) — concrete circuit counting
4. `shannon_depth_lower_bound` (line ~230) — depth variant
5. Circuit encode/injectivity infrastructure (lines ~100-200)
6. Circuit restrict/dual operations with correctness (lines ~280-360)

### VACUOUS — the "Impagliazzo five worlds" formalization (lines ~380-466):
The `ImpagliazzoModel` structure has these as **bare `Prop` fields** (uninterpreted, not defined in terms of any computational model):
- `hasAvgCaseNP : Prop`
- `hasOWF : Prop`  
- `hasPKE : Prop`

And these as **axiom/hypothesis fields** (assumed, not proved):
- `pke_implies_owf : hasPKE → hasOWF`
- `owf_implies_not_avgCaseNP : hasOWF → ¬ hasAvgCaseNP`
- `not_avgCaseNP_implies_pNeNP : ¬ hasAvgCaseNP → PNeNP`

The theorems `impagliazzo_five_worlds_exhaustive` and `impagliazzo_five_worlds_pairwise_disjoint` are **propositional tautologies** — case analysis on 4 boolean flags given the implication chain as hypotheses. Zero mathematical content about computational complexity.

The problem file `p-vs-np-successor.md` itself admits (line 9): "Nothing in it formalizes a classification among the five worlds."

## Why-Peeling Analysis

| Layer | Claim | Reality |
|-------|-------|---------|
| L1 Surface | "We formalized PM Problem #7" | File exists with suggestive names |
| L2 Peel | "Five worlds exhaustive & disjoint proved" | Propositional tautology on uninterpreted Prop fields |
| L3 Core | Actual mathematical content | Shannon 1949 counting bound + trivial P⊆P/poly implication |
| L4 Missing | Connection to real complexity | No OWF/PKE/AvgCase definitions; no concrete model instantiation in cached files |

## Checkability Matrix

| Claim | Status | Evidence |
|-------|--------|----------|
| Shannon circuit LB | ✅ Checkable | PvsNPSuccessor.lean ~L200, sorry-free |
| NP⊈P/poly ⇒ P≠NP | ✅ Checkable | PvsNPSuccessor.lean ~L75, 3-line proof |
| Five worlds exhaustive | ⚠️ Vacuous | Tautology given axiom fields, ~L420 |
| Five worlds disjoint | ⚠️ Vacuous | Tautology given axiom fields, ~L440 |
| ImpagliazzoModel = real worlds | ❌ Not checkable | OWF/PKE/AvgCase are bare Props |
| PolyTime/Circuits/Simulation.lean | ❓ Unknown | Referenced in README, NOT cached |
| Hadwiger-Nelson 4≤χ≤7 | ✅ Checkable | HadwigerNelson.lean, 981 lines, sorry-free |
| G449 5≤χ | ⚠️ Conditional | G449.lean, depends on external `hnf` |
| H54 bunkbed DP | ⚠️ #eval only | H54DP.lean, computation not proof |

## Fatal Gaps
1. **No definition of one-way functions** in terms of any computational model
2. **No definition of public-key encryption**
3. **No definition of average-case complexity** (DistNP ⊆ AvgP)
4. **Implication chain assumed, not proved** (pke_implies_owf etc. are structure fields)
5. **PolyTime.lean, Circuits.lean, Simulation.lean not in cache** — cannot verify README claims about `tm2ImpagliazzoModel`, `inP_subset_inPPoly`, etc.

## Exact Checkable Core
The only non-trivial, self-contained, checkable mathematics in the PM#7 file is:
- Shannon's counting lower bound for Boolean circuits (a 1949 result)
- The trivial observation that NP ⊈ P/poly implies P ≠ NP
- Circuit encoding infrastructure (prefix-free encoding, injectivity)

## U-1..U-3 Unlocks

**U-1**: Define `hasOWF`, `hasPKE`, `hasAvgCaseNP` as mathematical predicates over a concrete computation model (e.g., `FinTM2` Turing machines), replacing bare `Prop` fields. Requires formal definitions of one-way functions (Levin's definition referenced by Baez) and public-key encryption (Bogdanov-Trevisan §7.4).

**U-2**: Prove the implication chain `PKE → OWF → ¬AvgCaseNP → P≠NP` as theorems over the concrete model, rather than assuming them as `ImpagliazzoModel` structure fields. This is the actual mathematical content of Impagliazzo 1995.

**U-3**: Obtain and audit the missing files (`PolyTime.lean`, `Circuits.lean`, `Simulation.lean` — referenced in README/p-vs-np-successor.md but absent from cache) to verify claims about `tm2ImpagliazzoModel`, `inP_subset_inPPoly`, `tm2_not_avgCaseNP_implies_pNeNP`, and whether `pke_implies_owf`/`owf_implies_not_avgCaseNP` remain as hypotheses there too.

## Other Problems in Cache (for context)
- **Problem #13 (Hadwiger-Nelson)**: Substantial sorry-free formalization, 4≤χ≤7 proved. G449 conditional on external certificate.
- **Problem #19 (Bunkbed)**: H54 graph DP with `#eval` mass-conservation checks (2^130), not proofs.
- **README_Exetasis-Peira.md**: Numerical validation harness for symplectic integrators — unrelated to PM problems.
- **README_Arrhetos.md**: ζ(3) irrationality measure census (Rhin-Viola) — unrelated.
- **README_EllipticCurveRiemannHypothesis.md**: Verification dossier for openai/math EC-RH formalization — unrelated to PM#7.
