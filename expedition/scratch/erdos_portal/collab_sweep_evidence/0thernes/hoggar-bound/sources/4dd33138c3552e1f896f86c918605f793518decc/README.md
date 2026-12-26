> [!IMPORTANT]
> **Consolidated & Archived (2026-11-24):** This repository has been superseded by and consolidated into **[0thernes/pauli-contextuality-lab](https://github.com/0thernes/pauli-contextuality-lab)** (`v2.0.0`, Apache-2.0 code + CC-BY-4.0 papers, single Lean 4.35.0 + Mathlib `v4.35.0` workspace, 6-kernel comparator, and Lean Blueprint) under Track 1 (`tracks/spectral-bounds/`, `lean/HoggarBound/{Witness,TwoQubit}.lean`, `papers/spectral-bounds/revtex-v1/`).
> All historical commits, tags, papers, and proofs remain preserved here read-only so existing links, `0thernes-research-archive` submodules, and Software Heritage SWHIDs never break.

# hoggar-lab: a third-moment bound on the contextuality degree of Pauli configurations

This repository contains a research note and everything needed to check it:

* a **paper**, `paper/main.pdf` (LaTeX source `paper/main.tex`, arXiv bundle `paper/arxiv_source.tar.gz`);
* a **Lean 4 / Mathlib formalisation** of the core bound and its numerical corollaries (`lean/`);
* an **independent verification suite** in Python and C (`verify/`, `search/`);
* a **Moonlab demonstration** that runs the Hoggar equality case on Tsotchke's Moonlab
  state-vector simulator, compiled to WebAssembly (`demo/`).

Author: Alex Donahue (0thernes), independent researcher. The computations and the Lean proofs were AI-assisted.

## The result in brief

Take a set `S` of non-identity N-qubit Pauli observables (`D = 2^N`). Any ±1 assignment `f` violates some of the
lines of `S`. Put `A = Σ f(v) P_v`. Then `tr A² = D|S|` and `tr A³ = 6Dβ`, where `β` is the number of satisfied
lines minus the number of violated ones. A maximal-skewness inequality then gives

    β ≤ (n − 2) |S|^{3/2} / (6 √(n − 1)),    n = D  (n = D/2 if every P_v commutes with an antiunitary θ, θ² = −1)

so `d(S) ≥ (L − β_max)/2`. On W(5,2) the bound is attained by the Hoggar SIC fiducial. For W(2N−1,2) and both
kinds of quadric, the guaranteed violated fraction is `1/2 − O(D^{-1/2})`.

## Results

Status codes: **L** = the number is a theorem in the Lean development; **T** = an instance of a Lean-proved general
theorem, with the final arithmetic done by computer; **A** = averaging argument, proved on paper, with
incidence counts checked by computer; **E** = exhaustive enumeration; **H** = heuristic search only (upper bound).
Upper bounds for N ≥ 4 are from Muller et al., arXiv:2407.02928. Our tabu search re-found each of them and never
went lower.

| config | pts | lines | previous LB | this work (LB) | UB | degree |
|---|---|---|---|---|---|---|
| W(3,2) doily | 15 | 15 | 3 | 2 (L) | 3 | 3 (E) |
| Q+(3,2) grid | 9 | 6 | 1 | 1 (L, exact with witness) | 1 | 1 |
| W(5,2) | 63 | 315 | 63 | 63 (L, exact with Hoggar witness) | 63 | 63 |
| Q+(5,2) | 35 | 105 | 21 | 14 (T) | 21 | 21 (E) |
| Q-(5,2) | 27 | 45 | 9 | 9 (L, exact with Hoggar witness) | 9 | 9 (E) |
| W(7,2) | 255 | 5355 | 1071 | **1451** (L); **1455** (A) | 1575 (H) | open |
| Q+(7,2) | 135 | 1575 | 315 | 315 (L) | 315 | 315 (Li–Gupta–Ganesh) |
| Q-(7,2) | 119 | 1071 | 215 | **291** (L) | 315 (H) | open |
| W(9,2) | 1023 | 86955 | 17391 | **28786** (L); **28791** (A) | 31479 (H) | open |
| Q+(9,2) | 527 | 23715 | 4743 | **6426** (L); **6444** (A) | 6975 (H) | open |
| Q-(9,2) | 495 | 19635 | 3927 | **6501** (L) | 7087 (H) | open |
| W(11,2) | 4095 | 1396395 | 279279 | **527621** (T) | 553140 (H) | open |
| W(13,2) | 16383 | 22362795 | 4472559 | **9227609** (T) | 9406024 (H) | open |

Since `d(Q+(9,2)) ≥ 6426 > 4743`, questions (2) and (4) of Li–Gupta–Ganesh (arXiv:2610.26465) have negative
answers. **Limitations:** we found no new upper bounds, `d(Q-(7,2))` remains open (291 ≤ d ≤ 315), and the
exact asymptotic rate of `1/2 − d/L` is unknown. See the paper for details and for what is and is not formalised.

## Reproduce

Requirements: `gcc`, `python3` with `numpy` and `scipy`, `node` ≥ 16; for the Lean part, `elan`.

```bash
./run_all.sh                 # all computer checks (about 40 s); exits nonzero on any mismatch
node demo/hoggar_demo.cjs    # Moonlab demo only (about 1.5 s)

cd lean
lake exe cache get           # prebuilt Mathlib
lake build                   # sorry-free; Lean v4.35.0, Mathlib v4.35.0
lake env lean Audit/Axioms.lean   # axiom report: propext, Classical.choice, Quot.sound only
```

To rebuild the paper with pdflatex and bibtex (revtex4-2):

```bash
cd paper && pdflatex main && bibtex main && pdflatex main && pdflatex main
```

## Layout

| path | contents |
|---|---|
| `paper/` | LaTeX source, bibliography, PDF, arXiv source bundle |
| `lean/` | Lean 4 development; `lean/README.md` lists exact theorem statements |
| `verify/` | independent Python checks (table, Hoggar facts, averaging, witnesses, ILP) |
| `search/` | C tools: tabu search, exhaustive enumeration, witness checker |
| `src/hoggar.c` | original engine (table, verify, annealing) |
| `demo/` | Moonlab WASM demo; quantum_rng seeded-stream golden test |
| `data/witness/` | upper-bound witnesses for N = 4, 5 |
| `results/` | verification report and search logs |
| `NOTES.md` | lab notebook (with a corrections log) |

A note on the tooling. **Moonlab** v1.2.1 is a *classical* state-vector simulator; no quantum hardware was used.
**quantum_rng** is a classical pseudo-random mixer, used here only in its deterministic seeded mode to seed
random restarts. **QGTL** is vendored, but none of the reported results depend on it.

## License

The lab's own code and documents are released under the MIT License (`LICENSE`). The vendored components in
`third_party/` (`moonlab`, `qgtl`, `quantum_rng`, all by tsotchke) keep their own `LICENSE` files and terms.

## Citation

See `CITATION.cff`.
