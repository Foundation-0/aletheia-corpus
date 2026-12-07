## Summary

Introduces **`Caelis` v1** (`studies/caelis-v1/`), a 3-body Cayley triangle hyperspherical relational architecture and Pure-`Init` Lean `4.36.0` formal library building directly on the Stage-1 `Continuum-SiliSphere` proof of concept (`#41`).

Stage 1 demonstrated that coordinate- and radix-free relational lifts eliminate `99.66%` of gauge-orbit drift and reach `1.000` held-out out-of-distribution (OOD) accuracy on geometric (`E2`) and signed-cycle topological (`E3`) invariants, yet stalled at `0.6104` OOD accuracy on `E1` (order-4 magma associativity across unseen radices `{3, 7, 13}`, disjoint symbol bijections, and unseen algebraic families) despite near-zero `0.0036` orbit drift. `Caelis` resolves that 1-WL pairwise expressivity obstruction with three relational triangle stages (`174,999` parameters, zero positional embeddings):

1. **Layer-0 Existential 2-Hop Triangle Lift (`existential_2hop_triangle_lift`):** Task-agnostic, $S_L$-equivariant, $SO(d)$-invariant bilinear edge contractions (outgoing `i -> k -> j`, shared-source `k -> i, k -> j`, shared-target `i -> k, j -> k`) passed through odd saturating `tanh(2 * sum_k ...)` and a SwiGLU conjunction stem so existential witnesses remain density-invariant across unseen algebraic families while preserving signed parity.
2. **Spherical 3-Body Cayley-Menger Blocks (`CayleyTriangleEdgeUpdate` + `CaelisBlock`):** Two layers of directed 2-WL triangle updates coupled with exact factored batched-GEMM contractions over the $3 \times 3$ spherical Gram determinant $\det G_{ijk} = (1 - g_{ij}^2) + 2 g_{ij}(g_{ik} g_{kj}) - g_{ik}^2 - g_{kj}^2 \ge 0$ and cyclic triple product $p_{ijk} = g_{ij} g_{jk} g_{ki}$ (zero 5D tensor materialisation), skew-symmetric rank-4 Woodbury-Cayley orthogonal transport (`CayleyWoodburyR4`), orthonormal Walsh-Hadamard isotropic mixing, and a gated node-plus-edge spherical readout.
3. **Drop-In `transformers` & Cross-Domain Interposition Package (`caelis/`):** Standalone `CaelisConfig` (`AutoConfig`) and `CaelisModel` (`AutoModel`, `safetensors` bit-exact round-trip) supporting both relational `(B, L, 12) / (B, L, L, 9)` inputs and raw vector sets `input_vectors: (B, L, D)` auto-lifted via exact $O(D)$ + positive-scale invariants, plus `caelis/caelis_interpose.py` for $SO(d)$-invariant cross-domain operator isomorphism scoring.

## Verified Phase-A Results (CPU + Pure-`Init` Lean `4.36.0`, `$0.00` Cloud Spend)

| Verification Target | Verified Result | Notes |
| :--- | :---: | :--- |
| **Pure-`Init` Lean `4.36.0` (`CaelisCayleyTriangle.lean`)** | **`177 / 177` literal `[]` axioms** | `0` warnings, `0` external packages, `leanchecker --fresh RC=0` on both `CaelisCayleyTriangle` and `VerifyAxioms` |
| **E1 Algebraic Law Recovery (OOD, 3 seeds)** | **`0.9500` mean (`0.9250` / `0.9500` / `0.9750`)** | Breaks the `0.6104` Stage-1 pairwise wall (`+0.3396`), `0.000000` OOD orbit drift, `r_eff = 6.22–6.92` |
| **E2 Geometric Invariants (OOD)** | **`1.0000`** | Held-out $O(4)$, multi-decade scale, radial power warps, `0.000000` orbit drift |
| **E3 Signed-Cycle Topology (OOD)** | **`1.0000`** | Held-out $S_6$ permutations + monotone warps, `0.000000` orbit drift |
| **Overall Mean OOD (E1–E3)** | **`0.9833`** | Up from `0.8701` pairwise Stage-1 baseline |
| **E4a Shuffled-Label Null Control** | **`0.1083`** | Confirms zero label leakage (`<= 0.35` ceiling) |
| **FP32 $SO(8)$ + Positive-Scale Orbit Drift** | **`8.34e-7`** | Max logit drift over 32 Haar $Q \in SO(8)$ + scale trials (`<= 1e-5`) |
| **Cross-Domain Ablation vs Euclidean Cosine** | **`+0.1774` (`True`) vs `-0.2672` (`False`)** | Under random $Q \in SO(16)$ + scale `7.25`; Caelis drift `<= 5.39e-9` vs cosine `1.1916` |
| **Deterministic Tests & Checksums** | **`10/10` PASS × 3 Python modes** | `-I -B`, `-I -O -B`, `-I -B -W error`, `19/19 SHA256SUMS OK`, `WEIGHTS=0`, `0` `.lake/`/`__pycache__/` |

## Formal Proofs (`studies/caelis-v1/lean/CaelisCayleyTriangle.lean`)

Zero Mathlib, zero external packages, zero `sorry`/`axiom`, literal `[]` axiom sets verified by `#print axioms` (`VerifyAxioms.lean`) and `leanchecker --fresh`:

- Arbitrary-dimension Lagrange identity and Cauchy-Schwarz (`lagrange_identity`, `gramDet2_nonneg`, `cauchy_schwarz_int`).
- Exact $O(d)/SO(d)$, scaled-orthogonal, and positive-rescaling zero-drift invariance (`tripleProd_orth_zero_drift`, `gramDet3_orth_zero_drift`, `gramDet3_positive_rescale_ratio_exact`, `gramDet3_orth_and_rescale_ratio_exact`, `gramDet3_scaled_orth_ratio_exact`).
- Unconditional $3 \times 3$ Gram PSD non-negativity via Schur complement in arbitrary dimension $d$ (`gramDet3_schur_identity`, `gramDet3_nonneg`, `sphereGramDet3_nonneg`).
- Cayley-Menger Heron and origin-tetrahedron identities (`cm3_eq_4_gramDet2_diff`, `cm3_nonneg`, `cm4Origin_eq_8_gramDet3`), full $S_3$ symmetry, coplanar degeneracy zero, and orthogonal triad maximizer.
- Constructive 3-body associativity separation (`z4Magma` vs `nonAssocQuasigroup4`: identical 1-hop degree `4` on all `16 × 9` channels and identical self-match histogram `(1, 3, 3, 3, 6)`, separated `64` vs `32` with gap `32`, plus exact $S_4$ conjugation invariance).

## Scope & Hygiene

- Add-only under `studies/caelis-v1/` and `.github/workflows/verify-caelis.yml` (conflict-free against `main` and `#41`; omits duplicate CodeQL workflow since repository CodeQL default setup is already active).
- `WEIGHTS=0` in git; full multi-seed GPU training, `google/gemma-4-E2B-it` contrast, live NVML telemetry, and trained `model.safetensors` weights are staged separately for Hugging Face (`ahrazzle/caelis-v1`).
