# SUMMARY: arXiv Portals LPI-162 (2026-12-19)

## Paper 1: arXiv:2612.25674v1 — "A converse theorem for GL(2) with unramified twists"
- **Authors:** Shenghao Li (Maryland), Pengcheng Zhang (IHES). **Date:** 2026-12-16. **Cat:** math.NT. **License:** arXiv perpetual non-exclusive.
- **Main Theorem 1.1:** For number field F ≠ Q, imag. quadratic, π irreducible admissible GL(2)(A_F) with automorphic central character: if ∀ unramified Hecke χ, Λ(s,π×χ) converges absolutely, is entire of finite order, and satisfies FE Λ(s,π×χ)=ε(s,π×χ)Λ(1-s,π~×χ~), then ∃ unique isobaric automorphic Π with Π_v≅π_v at all finite unramified v.
- **Core operator (domain-stripped):** U_ξ(g) = Σ_{a∈F^×} W_ξ(diag(a,1)·g);  V_ξ(g) = U_ξ(αg) where α=[[0,1],[1,0]].  Theorem 3.3: U_ξ = V_ξ on GL_2(F_∞)m(A_F^×)Z(A_F)K_0(n). Stage A→B: FE for L-functions → equality of two Whittaker sums → Hecke eigenform → isobaric rep.
- **Key lemma:** Prop 2.6 — when O_F has infinitely many units (F≠Q, imag. quad.), elementary matrices generate finite-index subgroup of SΓ_1(t,m). This is the ONLY place the field restriction is used (§4.3).
- **Open problems:** F=Q and imaginary quadratic cases remain open (only partial results: Conrey-Farmer, Booker-Krishnamurthy, Zhang 2026). No explicit conjectures stated.
- **Code/Lean/GitHub:** None linked. Authors: github.com/Shenghao-Li (2 repos, unrelated), github.com/pzhang (14 repos, unrelated). No math repos found.
- **SOP-19 interposition:** 0/7 pillars hit. 8 RAG hits, all vocabulary false-positives. **NO_TRANSFER.**

## Paper 2: arXiv:2612.25651v1 — "Lines in pencils of quadrics with rational singular members"
- **Authors:** Brendan Creutz, Jacob Wilkinson (Univ. Canterbury, NZ). **Date:** 2026-12-15. **Cat:** math.NT. **License:** CC BY 4.0.
- **Main Theorem 1/8:** For pencil of quadrics in P^4_k (smooth base locus, char k≠2, k global): if ≥2 singular members are k-rational, then G(A_k)^Br ≠ ∅. Sharp: ∃ pencils over Q with exactly r∈{0,1} rational singular members and G(A_Q)^Br = ∅ (Thm 9, §6 explicit example).
- **Core operator (domain-stripped):** Involution ι: P^1→P^1 swapping two degree-2 subschemes T,U. Prop 3: γ_T(ι(t)) = γ_T(t) + Cor_{k(U)/k}(γ_T(U)). Stage A→B: Brauer class evaluation difference under involution = corestriction term → eliminates splitting type (2,1,1,1) → Brauer set nonempty.
- **Explicit counterexample (§6):** f_T(z)=z^2+z/2-1/4, f_U(z)=z^2+2z+5, ε_T=-3, ε_U=7θ_U, ε_0=5. Q_0, Q_∞ given explicitly. Brauer-Manin obstruction sum = 1/2 ≠ 0.
- **Open problems:** Can one construct a degree-≤2 point on X directly from two rational singular members? (Requires arithmetic input on index of X — Remark 2.) No formal conjecture stated.
- **Code/Lean/GitHub:** None linked. Magma used for experimental data. No author GitHub repos found.
- **SOP-19 interposition:** 5/7 pillars hit — ALL vocabulary false-positives under Law 5 ("kernel"→fourier, "fixed point"→recurrent_loop, "discriminant"→spectral_inertia, etc.). **NO_TRANSFER.**

## Cross-Pollination Verdict (SOP-22b / Law 5)
- **2612.25674 vs abc-lean/Master Theorems:** NO_TRANSFER. Converse theorems (L-func→automorphy) is reverse direction of SelbergZerosFull (automorphic axioms -/-> GRH). Whittaker sums, Hecke algebras, Rankin-Selberg integrals share zero exact operators with radical/abc, HasFullNorm, Strassen duality, Cantor diagonalization, or curvature-rigidity.
- **2612.25651 vs abc-lean/Master Theorems:** NO_TRANSFER. Brauer-Manin obstruction for del Pezzo surfaces uses quaternion algebras, corestriction, resultants — no overlap with abc constants, Witt vectors, Castelnuovo-Severi, or Liouville inequality machinery.
- **Headline unlock:** NEITHER paper unlocks a headline open problem when braided with our abc/Master Theorem arsenal. Both are honest NO_TRANSFER under Law 5 (zero vocabulary smuggling).
