# Co-Design Request: `Caelis` (`Continuum-SiliSphere` v2) 3-Body Cayley Triangle Relational Lift & Pure-`Init` Lean `4.36.0` Theorem Blueprint

You are acting as a mathematical and ML architecture co-design peer (read-only). Do not modify files. Return a concise, concrete technical specification covering Parts 1 and 2 below.

## Context
In Stage 1 (`studies/continuum-silisphere-v1/`), `T2` (`Continuum-SiliSphere`) achieved `1.000` OOD accuracy and `0.0000` orbit drift on `E2` (6 points in R^4 under O(4), scale, radial warp) and `E3` (6-node signed graphs under S_6 + monotone warp), and `-99.66%` overall orbit drift vs `B0`/`B1`. However, on `E1` (order-4 magmas classified into 4 classes: Comm+Assoc, Comm+NonAssoc, NonComm+Assoc, NonComm+NonAssoc; represented as 16 operation triples `a*b=c` with 9-channel pairwise equality edge tensor `E[t,u,9]` and 12-channel node summary `node_rel[t,12]`), Stage 1 `T2` stalled at `0.6104` OOD accuracy despite near-zero `0.0036` orbit drift.

Root cause: 2-layer 1-WL pairwise attention cannot reliably test 3-way associativity `(a*b)*c = a*(b*c)` over unseen algebraic families.

## Part 1: PyTorch Architecture — Exact $SO(d)$-Invariant 3-Body Cayley Triangle Relational Lift (`CaelisBlock`)
Design a clean, task-agnostic, Hugging-Face-compatible `Caelis` architecture (`d_model=64`, `d_edge=32`, `n_layers=2` or `3`, `n_heads=4`, ~100k-180k params) that:
1. Operates on unit-sphere node states $u_i \in \mathbb{S}^{d-1}$ AND unit-sphere edge states $e_{ij} \in \mathbb{S}^{d_e-1}$ (zero positional embeddings -> exact permutation equivariance on nodes/pairs).
2. Computes exact $SO(d)$-invariant and positive-scale-invariant 3-body Cayley-Menger spherical observables from $u_i, u_j, u_k \in \mathbb{S}^{d-1}$:
   - Pairwise Gram $g_{ij} = \langle u_i, u_j \rangle \in [-1, 1]$
   - Cyclic triple product $p_{ijk} = g_{ij} g_{jk} g_{ki}$
   - 3x3 Gram / Cayley-Menger determinant $\det G_{ijk} = 1 + 2 g_{ij} g_{jk} g_{ki} - g_{ij}^2 - g_{jk}^2 - g_{ki}^2 \ge 0$
   - Plus exact $O(L^2 d + L^3)$ or $O(L^3)$ triangle-multiplicative edge update (`e_{ij} <- sphere_update(e_{ij}, mean_k [phi(e_{ik}) * psi(e_{kj}) * gate(g_{ij}, g_{ik}, g_{kj}, det G_{ijk})])` and incoming/outgoing variants), coupled with `CayleyWoodburyR4` orthogonal transport and `Had` isotropic mixing.
3. Explain specifically WHY this task-agnostic 2-layer/3-layer triangle block breaks `E1` associativity from `0.61 -> >= 0.95` (including both outgoing `i->k->j` and incoming/shared-endpoint `k->i, k->j` / `i->k, j->k` contractions so left- and right-associated magma chains `(a*b)*c` and `a*(b*c)` meet cleanly on edges `(i, j)`!) while keeping:
   - Exact FP32 $SO(d)$ + positive-scale invariance (`<= 1e-5` max orbit drift when inputs are raw vectors in $\mathbb{R}^d$ lifted via spherical Gram + Cayley triangle invariants).
   - `E2` and `E3` OOD accuracy `>= 0.99`.
   - `E4a` null control `<= 0.35` and non-collapse isotropy (`r_eff >= 3.0`).
   - Clean `AutoConfig`/`AutoModel` + `safetensors` support AND a mode for encoding sets of vectors / operator graphs (for Law-5 cross-domain operator interposition).

## Part 2: Pure-`Init` Lean `4.36.0` Exact Proofs (`CaelisCayleyTriangle.lean`, literal `[]` zero axioms)
Provide the exact theorem statements and clean algebraic proof strategies (using zero Mathlib, zero `sorry`, zero `propext`/`Classical.choice`/`Quot.sound`, building directly on `Int` vectors `Fin d -> Int` with `dot` and `normSq`) for:
1. Exact $O(d)/SO(d)$ & positive-scale invariance of cleared-denominator Gram $g_{ij}$, cyclic triple product $p_{ijk}$, and $\det G_{ijk} = S^3 + 2 a b c - S(a^2 + b^2 + c^2)$ (zero algebraic residual).
2. Unconditional Gram PSD non-negativity $\det G_{ijk} \ge 0$ in arbitrary dimension $d$ via the exact orthogonal-projection Cauchy-Schwarz identity:
   $S^3 \det G_{ijk} = \|S u_i - a u_j\|^2 \|S u_k - b u_j\|^2 - \langle S u_i - a u_j, S u_k - b u_j \rangle^2 \ge 0$
   (handle $S = 0$ and $S > 0$ cleanly without rational division!).
3. Exact polynomial identity linking spherical Gram determinant $\det G_{ijk}$ to the 4x4 Euclidean Cayley-Menger determinant of chord squared distances $d_{ij}^2 = \|u_i - u_j\|^2 = 2(S - g_{ij})$ (check the exact constant factor!).
4. Concrete constructive separation theorem for **3-body triangle associativity**: exhibit two explicit order-4 magmas (one associative, one non-associative, e.g. from the same commutative class or identical pairwise degree/coincidence statistics) where a 1-hop pairwise degree/coincidence summary fails to distinguish them (or collides), whereas the 3-body triangle composition invariant separates them with exact nonzero gap!
5. Exact triangle symmetry (`S_3` permutation invariance of $\det G_{ijk}$ and $p_{ijk}$), degenerate/coplanar zero witness ($\det G_{ijk} = 0$), and orthogonal-triad maximizer witness ($\det G_{ijk} = S^3$).

Be terse, mathematically exact, and verify every algebraic constant before writing it.
