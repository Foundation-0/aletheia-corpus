<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# LIMITATIONS.md — Epistemic Boundaries, Real-vs-Metaphor, and Threats to Validity

This repository enforces strict epistemic hygiene. Every scope limit, unproved frontier edge, numerical approximation, and toolchain constraint is documented explicitly below.

## 1. Epistemic Status & Non-Claims
- **Not peer reviewed:** This work is an independent preprint (`2026-12-03`). No external journal or conference peer review has taken place.
- **AI-assisted under human direction:** Formal proof drafting, polyglot coding, SAT search, figure generation, and manuscript drafting were performed with AI assistance under direct human direction and verification standards (Alexander Stephen Donahue, ORCID `0009-0006-8168-9648`).
- **No external mega-atlas retirement claimed:** Exactly `0 / 1,900` open problems from external single-operation magma mega-atlases are claimed retired; our $144 \times 144$ atlas targets coupled two-operation Set-Theoretic Yang–Baxter Algebras (SYBA).
- **Real vs. metaphor:** Terms such as *BRAID-LATTICE*, *forge*, and *perfect tensor* have strict mathematical meanings defined in `paper/main.tex` and `lean/YBLattice/Basic.lean` (respectively: our SYBA implication poset, the deterministic Rust term-enumerator CLI `yb-forge`, and a 2-unitary permutation gate corresponding to an $\mathrm{AME}(4,d)$ state). No claim of physical quantum hardware execution is made—Moonlab v1.2.1 runs exact classical float64 statevector simulation in WebAssembly.

## 2. Mathematical & Formalization Boundaries
1. **334 open atlas pairs (34 primitive gaps):** Out of $144 \times 143 = 20{,}592$ ordered pairs, $20{,}258$ ($98.38\%$) are kernel-closed ($1{,}845$ universal implications and $18{,}413$ finite witness separations). Exactly `334` ordered pairs remain open (indexed in `data/atlas_manifest.json`), such as whether `CubicBraid` implies `WeakRectRigid` or whether `SwapAbsorbLR` implies `SwapAbsorbRL` universally. Closing them will likely require larger SAT/CP models ($d \ge 6$) or automated equational theorem proving.
2. **Census certificate vs. arbitrary-$q$ theorem:** The formula $N(q) = q(q-1)^4(q+1)$ for block-linear 2-unitary Yang–Baxter gates in $\mathrm{GL}_4(\mathbb{F}_q)$ is exhaustively checked by C++20 for $q \in \{2,3,5,7\}$ (`certificate-checked`), not yet formally proved in Lean for arbitrary prime powers $q$.
3. **Finite-vs-infinite distinction:** Certain implications that hold on all finite SYBAs via pigeonhole surjectivity (e.g., `AssocLNonDegen => LeftProjL`) fail to hold automatically on arbitrary infinite carrier types without explicit surjectivity assumptions and are intentionally excluded from universal arbitrary-type claims.
4. **Axiom footprint transparency:** Out of `26,059` swept Lean theorems, `4,403` use literally **zero** axioms (including all `1,845` universal atlas implications and T04–T11, T18, T20); T12 uses `[propext]`; T13–T17 and T22 use `[propext, Quot.sound]`; finite `FinSYBA` witness theorems use Lean's standard three axioms `[propext, Classical.choice, Quot.sound]`. Zero theorems depend on `sorryAx`, `native_decide`, or custom axioms.

## 3. Toolchain & Verification Caveats
1. **`nanoda_bin` stdlib `sorryAx` declaration:** Lean 4's `Init.Core` exports the constant `sorryAx` into the NDJSON environment even when zero project declarations reference it. Therefore `nanoda_bin 0.4.19` runs with `"unpermitted_axiom_hard_error": false` while `VerifyAxioms.lean` programmatically sweeps all 26,059 project theorems and aborts on any `sorryAx` dependency.
2. **Windows `lean4lean.exe` header incompatibility:** On Windows, the bundled `lean4lean.exe` shipped in Lean 4.35.0 reports an upstream `Std.olean` incompatible-header error unrelated to project code. All six other independent kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, and `nanoda_bin`) pass 100% on Windows, and Linux CI additionally runs Palomar `lake comparator --paranoid`.
3. **Floating-point tier separation:** Eshkol v1.3.6 AD and Moonlab v1.2.1 WASM operate in IEEE-754 float64 arithmetic and are explicitly tagged `numerical_approximation`; all exact mathematical claims are anchored in Lean 4.35.0 or exact integer/rational oracles.
4. **Independent outside replication (`B44: partial`):** All verification scripts have been run deterministically in clean-room temporary directories on the author's workstation, but independent replication by an external human operator on a separate machine has not yet been recorded in `REPLICATION.md`.
