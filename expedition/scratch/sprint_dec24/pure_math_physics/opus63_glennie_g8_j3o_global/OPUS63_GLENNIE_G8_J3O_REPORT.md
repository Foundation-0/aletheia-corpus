# OPUS63: the global supremum of the Glennie G₈ witness on spin-1 triples of J₃(𝕆) is 4/27

## 1. Verdict

**The N2 conjecture is proved (Branch B).** For all spin-1 A, B, C ∈ J₃(𝕆),

> **|Q_n(A,B,C)| ≤ 4/27, and equality is attained.**

This is the summary; the full proofs are in `MANUSCRIPT.md`. The reason is an exact factorisation. By automorphisms, take C = diag(c₁,c₂,c₃) and A ∈ H₃(ℂ), with B arbitrary. Split J₃(𝕆) = H₃(ℂ) ⊕ M₃(ℂ) and let M_B be the M₃(ℂ)-part of B. Then

> **Q(A,B,C) = Im det[A,C] · Im det M_B**  (constant exactly 1).

The two factors depend on different variables, and each is bounded by the arithmetic–geometric mean inequality.

**Status (Law 4)**

| Item | Status |
|---|---|
| Polynomial identities, ranks, inertias, witness values, executed reductions, stabiliser computations | Exact machine checks, zero floats (102/102, fixed manifest) |
| Assembly into the theorem (§3) | Written proof; complete version in `MANUSCRIPT.md`. *Not* machine-formalised (no Lean) |
| Numerical search (§5) | Exploration only; not used in the proof |
| Novelty | **Not assessed.** No literature search was done. New relative to our parent audit, which left this open. No external review |

## 2. Conventions

- X = (d₁,d₂,d₃ | x₁,x₂,x₃) with x₁ = X₂₃, x₂ = X₃₁, x₃ = X₁₂; ⟨X,Y⟩ = tr(X∘Y).
- Q(A,B,C) = ⅓⟨G₈(A,B,C),C⟩ = ⟨C,(U_BU_A − U_AU_B)U_C(A∘B)⟩. The equality of the two forms is checked symbolically on the slice (`S4`).
- Spin-1 with λ = 1 means tr X = 0, tr X² = 2, det X = 0.
- V(c) = (c₁−c₂)(c₂−c₃)(c₁−c₃). For C = diag(1,0,−1), V = 2.
- ℂ = ⟨1,e₁⟩ ⊂ 𝕆, and ℂ³ = ℂ^⊥ = ⟨e₂,e₄,e₆⟩_ℂ. Row i of M_B is z_i, the ℂ³-part of the i-th off-diagonal entry of B.

## 3. The proof

**Step 1: C can be made diagonal** (`S3`; manuscript Prop. 5).
- For |u| = 1, φ_{u,1} : (x₁,x₂,x₃) ↦ (u x₁, x₂u, ūx₃ū) is an automorphism fixing the diagonal. This is checked symbolically in u on all 378 basis pairs. Its cyclic versions φ_{u,s}, real plane rotations and permutations are also automorphisms.
- Automorphisms preserve the trace form (Tr L_X = 9 tr X), so Aut is compact and orbits are compact. Take an element of the orbit of C with Σd_i² maximal. If some x_s ≠ 0, make it real with φ_{u,s}, u = x̄_s/|x_s|, and rotate it away. This raises Σd_i² by exactly 2|x_s|², a contradiction. Equal diagonal entries cause no difficulty.
- Permutations then order the spectrum as (1,0,−1).

**Step 2: A can be moved into H₃(ℂ) with C fixed** (`S3`; manuscript Prop. 6). Each sub-step is *skipped* when the quantity it treats is zero, so nothing is divided by zero.
- *2a.* If x₁ ≠ 0, φ_{u,1} with u = x̄₁/|x₁| makes x₁ = |x₁|.
- *2b.* If x₂ ≠ 0, let w = x₂/|x₂|, choose an imaginary unit b ⟂ w, and put a = −(bw), again an imaginary unit. Then φ_{a,2}φ_{b,2} fixes every real x₁, including 0, since ā(b̄ x₁ b̄)ā = x₁. It sends x₂ to a(bx₂) = |x₂|. This replaces the earlier cube-root construction and needs no case distinction for real x₂.
- *2c.* If Im x₃ ≠ 0, let p = Im x₃/|Im x₃|. Any basic triple (p,q,r) defines θ ∈ Aut(𝕆) with θ(e₁) = p, and θ⁻¹ applied to all slots gives x₃ = Re x₃ + |Im x₃|e₁. This replaces the earlier open-orbit argument on S⁶.
- Only the subgroup fixing the two *unit slot vectors* is used. It is Aut(𝕆) = G₂, of dimension 14, whether or not entries of A vanish. The larger fixer of vanishing entries is never needed.

**Step 3: master identity** (`S4`). This is a polynomial identity in 39 variables (3 for C, 9 for A, 27 for B); 128Q has 576 monomials:

  Q = −2 V(c) · Im(x₁x₂x₃) · [z₁(z₂z₃)]_{e₁} = Im det[A,C] · Im det M_B,

using det[A,C] = 2i V(c) Im(x₁x₂x₃) and [z₁(z₂z₃)]_{e₁} = −Im det M_B.
No diagonal entry of A or B appears.

**Step 4: bound** (`S1`, `S5`).
- The octonion norm is multiplicative, so |Im(x₁x₂x₃)|² ≤ |x₁|²|x₂|²|x₃|², and likewise for the z_i, with |z_i| ≤ |x_i(B)|.
- tr X² = Σd² + 2Σ|x_i|² = 2 gives Σ|x_i|² ≤ 1. So each product is at most 1/27, with the certificate
  2((p+q+r)³ − 27pqr) = (p+q+r)Σ(p−q)² + 6[p(q−r)² + q(r−p)² + r(p−q)²].
- Hence Q² ≤ 4·V²·(1/27)² = 16/27² = (4/27)². ∎

**Step 5: attainment** (`S6`). Q(A\*,B\*,C\*) = 4/27 exactly over ℚ(√2,√3). On the slice, |Q| = 4/27 at A = (0 | 1,1,e₁)/√3, B = (0 | e₂,e₄,e₇)/√3, C = diag(1,0,−1).

### Corollaries

1. **Universal inequality.** For *all* A, B, C ∈ J₃(𝕆), with X₀ the traceless part:
   |Q(A,B,C)| ≤ (4/27) ∏ (tr X₀²/2)^{3/2}. Step 4 uses only tr X₀ = 0, tr X₀² = 2 and V² = 4 − 27(det C)² ≤ 4.
2. **Total S₃-antisymmetry** holds on all of J₃(𝕆): it is symbolic on the slice and extends by invariance.
3. **Frame bound.** |Q| ≤ |V(A)V(B)V(C)|/54, with V the Vandermonde of the spectrum.
   - Fix three frames, that is A = g₁diag(a), B = g₂diag(b), C = g₃diag(c). Then P(a,b,c) = Q has degree 3 in each of a, b, c. It vanishes when two c_i coincide (Step 3) and, by antisymmetry, when two a_i or two b_i coincide.
   - The nine linear factors are pairwise non-proportional and exhaust the degree, so P = Φ·V(a)V(b)V(c), where Φ depends only on the frames.
   - At a = b = c = (1,0,−1) *in the same frames*, each V = 1·1·2 = 2 and all three elements are spin-1. So 8|Φ| ≤ 4/27, and |Φ| ≤ 4/216 = **1/54**.
   - Repeated eigenvalues give 0 on both sides. In the frames of a maximiser, equality holds for every spectrum (`S5`, `S9`).
4. **Maximisers: exactly two free orbits, one for each sign.** Aut(J₃(𝕆)) = F₄ acts simply transitively on {Q_n = +4/27} and on {Q_n = −4/27}. These are the two connected components, each of dimension 52, of the set of maximisers of |Q_n|. They are *not* joined by an automorphism, since Q is invariant; B ↦ −B and odd argument permutations exchange them (manuscript Thm. D).
   - *Equality.* After Steps 1 and 2, Q = 4x₁x₂β·Im det M_B. Equality forces A = (0|1,1,e₁)/√3 exactly, and B with zero diagonal, no ℂ-components, and N = √3·M_B unitary with det N = iε, where ε is the sign of Q.
   - *Transitivity.* The automorphisms fixing C and A form exactly SU(3), acting by N ↦ NTᵀ. Two unitary matrices of equal determinant differ by a unique such element. No dimension count is used.
   - *Stabiliser.* An automorphism fixing the canonical triple comes from θ ∈ Aut(𝕆) fixing e₁, e₂, e₄, which generate 𝕆, so it is the identity. Independently, the triple generates the whole 27-dimensional algebra. The full stabiliser has order 1, not only a zero Lie algebra (`S8`).
   - *Permutations and signs.* Frame permutations and slot sign changes are absorbed by fixing C = diag(1,0,−1) and the positivity in Step 2. An automorphism with e₁ ↦ −e₁ flips both factors and preserves Q.

Corollaries 1 and 3 were also tested exactly on 40 random integer triples that bypass the reduction, and equality in Corollary 3 on 8 dense triples with non-spin-1 spectra (`S9`).

## 4. Phase 1: exact f₄ and local analysis

| Quantity | Exact result |
|---|---|
| Basis: 24 Peirce [L_{E_i},L_x] + 28 so(8) [L_x,L_y] | rank **52** over ℚ; Leibniz holds on all 378 pairs |
| All 351 inner derivations | lie in the span |
| dim Der J₃(𝕆) ≤ 52 | rank of the derivation equations ≥ 677 of 729 (mod 2⁶¹−1, a valid lower bound over ℚ) |
| Orbit tangent at C₀ = diag(1,0,−1) | dim **24**; stabiliser is so(8), dim **28** |
| Gradient at (A\*,B\*,C\*) on f₄³ | **identically 0** (3 × 52 components) |
| 72×72 Hessian inertia (n₊,n₋,n₀) | **(0, 20, 52)** |
| 48×48 Hessian with C\* fixed | **(0, 20, 28)** |
| Nullspace | exactly the diagonal f₄ action (rank 52); **no extra flat directions** |

**Decision Gate 1 → Branch B.** The arithmetic is done over ℤ[√2] on the rescaled witness (√3A\*, √2B\*, √6C\*).

Full exact Hessian spectrum, relative to the trace metric on T(M³):

| Eigenvalue | −4/3 | −10/9 | −8/9 | −2/3 | −4/9 | 0 |
|---|---|---|---|---|---|---|
| Multiplicity | 1 | 3 | 6 | 7 | 3 | 52 |

So the maximum is Morse–Bott nondegenerate.

## 5. Phase 2B: full-F₄ search (float, non-certifying)

`explore_f4_global.py`, with C = diag(1,0,−1) fixed and (A,B) ranging over the full 48-dimensional manifold:

| Optimiser and starts | Runs | Values reached | Optimiser status |
|---|---|---|---|
| Riemannian CG with f₄ exponentials and basin-hopping kicks: Haar-like chains, Peirce-mixed, perturbed 7-parameter family, quaternionic-boundary escapes (24 each) | 96 | all within 1.62·10⁻¹⁴ of 4/27 (first basins: within 1.70·10⁻¹⁴) | 76 runs met the gradient tolerance 10⁻¹¹; **20 stopped at the iteration limit above it** (largest final gradient norm 4.0·10⁻⁹) |
| L-BFGS-B on the frame functional, random starts, 6 calls each | 400 | all within 1·10⁻⁹ of 4/27 | 2203 of 2400 calls reported success; **197 ended with status ABNORMAL**; the last call succeeded in 344 runs |

The largest value minus 4/27 was 5.5·10⁻¹⁵, which is rounding. These are statements about *values reached from finitely many starts*. Universal optimiser convergence is not claimed. The script records success flags, status messages, stop reasons and recomputed final gradient norms. The search plays no role in the proof.

## 6. Phase 3: why 4/27

- **The mechanism.** On the slice, Q is exactly the product of two *imaginary parts of determinants* in separate variables, Im det[A,C] and Im det M_B. This is a computed polynomial identity (`S4`). We do not offer a separate invariant-theoretic derivation; the heuristic in an earlier version of this report was not a proof and has been removed.
- **What makes Q nonzero.** On the slice, Q ≠ 0 if and only if C has distinct eigenvalues, Im(x₁x₂x₃) ≠ 0 and Im det M_B ≠ 0.
  - Noncommutativity of A and C is necessary but *not sufficient*: for A = (0|1,1,1), C = diag(1,0,−1) the commutator is nonzero with determinant 0, and Q = 0 for every B.
  - Complex independence of the three transverse parts of B is necessary but *not sufficient*: for the spin-1 element B = (0|1+e₂,1+e₄,1+e₆)/√6, M_B is invertible with real determinant, and Q = 0.
  - Q = 0 is not claimed to imply G₈ = 0.
- **Where the number comes from.** 4/27 = 2V · 3⁻³ᐟ² · 3⁻³ᐟ² with V = 2: one Vandermonde and two AM–GM bounds over the three Peirce slots.
- **Geometry.** At (A\*,B\*,C\*) the three spectral frames are pairwise mutually unbiased: all 27 overlaps ⟨p_i,q_j⟩ equal 1/3 (`S6`).
- **Why the 7-parameter family already found it.** The maximisers with Q > 0 form one F₄-orbit, and the family meets it.

## 7. Verification gates

| Gate | Result |
|---|---|
| `verify_glennie_global_j3o.py` | **102/102**; fail-closed fixed manifest; standard library only; no floats, true division, or bare asserts (AST check) |
| `mutate_glennie_global_j3o.py` | **101/101 killed** (73 mathematical, 28 completeness guards), each by its assigned check; 0 survived, 0 misattributed, 0 crashed, 0 invalid; unmutated baseline passes |
| R4 (`-I -B`, `-I -O -B`, `-I -B -W error`), `run_r4.py` | RC = 0, zero stderr bytes, byte-identical stdout and JSON for both scripts |
| Bare asserts in authored Python | 0 |
| Lean or GPU use | none |

Reproduce with `python3 -I -B run_r4.py`, then `sha256sum -c SHA256SUMS.txt`.

Clean-room: only the two permitted parent-audit files and its exploration summary JSON were read. No third-party repository or text was used.

## 8. Limits

- The theorem is about the algebraic functional Q. It makes no physical claim.
- The verifier certifies each identity and rank; the logic joining them in §3 is a written argument and would need formalising for a kernel-checked result.
- Only the statements that the orbits are connected and diffeomorphic to F₄ rely on the standard fact that Aut(J₃(𝕆)) is the compact connected group F₄. Simple transitivity does not.
- The reduction is executed exactly on inputs whose norms are rational. The general real case rests on the written proof and the symbolic identities.
