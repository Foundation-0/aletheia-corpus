# Discrete Hodge theory, graph Laplacians and expanders

This study proves exact statements about flows on small complexes, equilibrium in linear networks, and mixing in regular graphs. The proofs are written in Lean 4.37.1 with its built-in `Init` library only. A separate Python program recomputes the numbers with integers and fractions.

`FINDINGS.md` lists the results, the corrected assumptions and the limits.

## What is proved

| Topic | Main statement | Lean module |
| --- | --- | --- |
| Hodge decomposition | Every rational 1-cochain splits uniquely into gradient, co-curl and harmonic parts that are pairwise orthogonal | `Hodge` |
| Betti numbers | Exact values for six small complexes, with a proof that dimension is well defined | `Dimension`, `Examples` |
| Equilibrium | Existence, uniqueness, the Dirichlet principle and Rayleigh monotonicity | `Equilibrium` |
| Bridge circuit | Conductance `(4+3c)/(3+2c)` for every bridge conductance `c ≥ 0` | `Networks` |
| Heat step | Contraction by `(1-ηa)²` when `η(a+b) ≤ 2`, and this condition is sharp | `Contraction` |
| Regular graphs | Expander mixing, Hoffman bound and the easy Cheeger bound | `Regular` |
| Eigenvalue floor | `λ² ≥ d(n-d)/(n-1)` and `λ²(n-d) ≥ n(2d-1) - d³` | `AlonBoppana` |
| Explicit graphs | Petersen graph, cube, joined cliques, complete and bipartite families | `Petersen`, `Cube`, `Bottleneck`, `Families` |
| Averaging time | Exact worst case, bounds by condition ratio, quadratic time on paths | `Consensus` |

## Terms

- A **cochain** assigns a rational number to each vertex, edge or triangle.

- The **gradient** of a vertex function is its difference along each edge. The **curl** of an edge function is its signed sum around each triangle.

- A **harmonic** flow has zero net flux at every vertex and zero curl on every triangle.

- The **Laplacian** of a graph sends `f` to the sum of `f(u) - f(v)` over the neighbours `v` of `u`.

- The **gap** is the largest number `a` with `⟨x, Lx⟩ ≥ a‖x‖²` for every `x` whose coordinates sum to zero. It is usually written `λ₂`.

- `λ²` is the least `q` with `‖Ax‖² ≤ q‖x‖²` for the same vectors `x`, where `A` is the adjacency matrix.

## Reproduction

Run these commands from this directory.

```sh
lake build --wfail
lake env leanchecker --fresh -v DiscreteHodgeExpanders < /dev/null
python3 -I -B audit_axioms.py
python3 -I -B verify_independent.py --write
python3 -I -O -B verify_independent.py | cmp - verifier_receipt.json
python3 -I -B -W error verify_independent.py | cmp - verifier_receipt.json
sha256sum -c SHA256SUMS
```

The package has no external dependency. The axiom audit rewrites `AxiomAudit.lean` and `lean_axioms_receipt.txt`. The build creates `.lake/`, which is not part of the study.

## How the proofs avoid square roots

Eigenvalue bounds are stated as inequalities between quadratic forms, so every constant is rational. If `a ≤ S ≤ b` on the vectors that sum to zero, then `‖Sx‖² ≤ (a+b)⟨x,Sx⟩ - ab‖x‖²` there. The lemma `form_sandwich` proves this from the Cauchy-Schwarz inequality and replaces diagonalisation.

Orthogonal projection comes from a rational Gram-Schmidt induction (`projection_exists`). The same lemma gives the Hodge decomposition and the existence of equilibrium potentials.

Finite tables are checked by the Lean kernel. Dimensions of kernels rest on three matrix identities, and form bounds rest on explicit sums of squares.

## How the Python check differs

- Betti numbers come from integer ranks of boundary matrices.

- Spectra come from integer characteristic polynomials.

- The Petersen graph is built from disjoint pairs in a set of five elements.

- The mixing inequality is tested on every pair of vertex sets of the three cubic graphs.

- Equilibria come from Gaussian elimination, and averaging is iterated directly.

- 43 altered claims are refused, and the receipt records the reason for each refusal.

## Scope

The theorems are classical. The contribution is a self-contained formal proof with exact constants. The study covers finite rational linear algebra and makes no statement about physical devices, network protocols or infinite graph families beyond those named above.
