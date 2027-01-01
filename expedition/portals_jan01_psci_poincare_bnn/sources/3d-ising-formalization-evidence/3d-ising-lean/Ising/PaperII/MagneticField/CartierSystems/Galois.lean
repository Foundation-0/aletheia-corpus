import Ising.PaperII.MagneticField.CartierSystems.Digit
import Ising.PaperII.Automata.Frobenius.Main

/-!
# Stage ExAN: the two-variable digit series are algebraic and separable; Galois representation

Paper: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, subsection
"Algebraic digit functions in two variables" (tex l.4091-4096) and the sentence of tex l.880:
"The linear-span argument of lemma `mod:lem-frobenius-algebraic` and the finite solution-space
proof of theorem `mod:galois` apply over `F₂(U, V)` as well [...]. Thus the digit functions are
algebraic and separable, and at each fixed precision the corresponding solution field has a
faithful finite Galois representation."

Setting: `K = F₂(U, V) = exAN_K2` is the fraction field of `F₂[U, V]`, and the digit series
live in `F₂⟦U, V⟧ ⊆ exAN_L2`, the fraction field of `F₂⟦U, V⟧` (a field containing `K`, instance
`exAN_fracAlgebra`). The Frobenius system `field:frobenius` reads `D = M D^{[2]}` with the matrix
`M = ∑_{i,j} U^i V^j T_{ij}` over `K` (`exAN_frobMat`), `T_{ij}` being the transition matrices.
The generic statements of stage AP (`cubAP_frob_isAlgebraic`, `cubAP_frob_isSeparable`,
`cubAP_frob_adjoin`, `cubAP_NM_isGalois`, `cubAP_galRep_injective`, `cubAP_NM_finrank_le`,
`cubAP_embed_mem_SolSet`, `cubAP_embed_mem_NM`), which hold over every field of characteristic
two, are instantiated with `k = exAN_K2`.

Final statement: `exAN_frobenius` (inventory J127, and the generic part of J82).
-/

set_option autoImplicit false

namespace Ising3D

open scoped Matrix

/-- The field `F₂(U, V)` of rational functions in two variables over `F₂`: the fraction field
of `F₂[U, V]` (variable `0 = U`, `1 = V`). -/
abbrev exAN_K2 : Type := FractionRing (MvPolynomial (Fin 2) (ZMod 2))

/-- The fraction field of the ring `F₂⟦U, V⟧` of formal power series in two variables over
`F₂`, the field in which the digit series are considered. -/
abbrev exAN_L2 : Type := FractionRing (MvPowerSeries (Fin 2) (ZMod 2))

/-- The structure map `F₂[U, V] → F₂⟦U, V⟧` is the coercion of polynomials to power series. -/
theorem exAN_fb_algebraMap_coe (P : MvPolynomial (Fin 2) (ZMod 2)) :
    algebraMap (MvPolynomial (Fin 2) (ZMod 2)) (MvPowerSeries (Fin 2) (ZMod 2)) P =
      (P : MvPowerSeries (Fin 2) (ZMod 2)) := by
  rw [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self, MvPowerSeries.map_id]
  rfl

/-- Polynomials act faithfully on the fraction field of the power series ring: the canonical
map `F₂[U, V] → F₂⟦U, V⟧ → Frac F₂⟦U, V⟧` is injective. -/
instance exAN_faithfulSMul :
    FaithfulSMul (MvPolynomial (Fin 2) (ZMod 2))
      (FractionRing (MvPowerSeries (Fin 2) (ZMod 2))) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq
    (MvPolynomial (Fin 2) (ZMod 2)) (MvPowerSeries (Fin 2) (ZMod 2))]
  refine (IsFractionRing.injective (MvPowerSeries (Fin 2) (ZMod 2)) _).comp fun P Q h ↦ ?_
  rw [exAN_fb_algebraMap_coe, exAN_fb_algebraMap_coe] at h
  exact MvPolynomial.coe_injective _ _ h

/-- The fraction field of `F₂⟦U, V⟧` as an algebra over `F₂(U, V)`: the extension of the
inclusion `F₂[U, V] ⊆ F₂⟦U, V⟧` to the fraction fields (Mathlib's `FractionRing.liftAlgebra`,
specialised). -/
noncomputable instance exAN_fracAlgebra :
    Algebra (FractionRing (MvPolynomial (Fin 2) (ZMod 2)))
      (FractionRing (MvPowerSeries (Fin 2) (ZMod 2))) :=
  FractionRing.liftAlgebra (MvPolynomial (Fin 2) (ZMod 2))
    (FractionRing (MvPowerSeries (Fin 2) (ZMod 2)))

/-- The structure map `F₂(U, V) → Frac F₂⟦U, V⟧` restricts to the inclusion of polynomials into
power series. -/
theorem exAN_algebraMap_poly (P : MvPolynomial (Fin 2) (ZMod 2)) :
    algebraMap exAN_K2 exAN_L2 (algebraMap (MvPolynomial (Fin 2) (ZMod 2)) exAN_K2 P) =
      algebraMap (MvPowerSeries (Fin 2) (ZMod 2)) exAN_L2 (P : MvPowerSeries (Fin 2) (ZMod 2)) := by
  rw [← IsScalarTower.algebraMap_apply (MvPolynomial (Fin 2) (ZMod 2)) exAN_K2 exAN_L2,
    IsScalarTower.algebraMap_apply (MvPolynomial (Fin 2) (ZMod 2))
      (MvPowerSeries (Fin 2) (ZMod 2)) exAN_L2, exAN_fb_algebraMap_coe]

/-- The matrix `M = ∑_{i,j ∈ {0,1}} U^i V^j T_{ij}` over `F₂(U, V)` of the Frobenius system
`field:frobenius`: the entry `(s, t)` is the sum of the monomials `U^i V^j` over the digit
vectors `ε = (i, j)` with `δ_ε(s) = t`. -/
noncomputable def exAN_frobMat {S : Type*} [DecidableEq S] (sys : cubAL_StateSys 2 S (ZMod 2)) :
    Matrix S S exAN_K2 :=
  fun s t ↦ ∑ ε : Fin 2 → Fin 2, if sys.trans ε s = t then
    algebraMap (MvPolynomial (Fin 2) (ZMod 2)) exAN_K2
      (MvPolynomial.X 0 ^ (ε 0 : ℕ) * MvPolynomial.X 1 ^ (ε 1 : ℕ)) else 0

/-- The coefficient series `D_s` of a state, as an element of the field `Frac F₂⟦U, V⟧`. -/
noncomputable def exAN_stateFrac {S : Type*} (sys : cubAL_StateSys 2 S (ZMod 2)) (s : S) :
    exAN_L2 :=
  algebraMap (MvPowerSeries (Fin 2) (ZMod 2)) exAN_L2 (exAN_stateSeries sys s)

/-- The series `D_s` are recovered from their images in the fraction field. -/
theorem exAN_stateFrac_injective {S : Type*} (sys : cubAL_StateSys 2 S (ZMod 2)) (s t : S)
    (h : exAN_stateFrac sys s = exAN_stateFrac sys t) :
    exAN_stateSeries sys s = exAN_stateSeries sys t := by
  exact IsFractionRing.injective (MvPowerSeries (Fin 2) (ZMod 2)) exAN_L2 h

/-- The rows of the matrix `M = ∑_{i,j} U^i V^j T_{ij}`: `(M v)_s = ∑_{i,j} U^i V^j v_{δ_{ij}(s)}`
for every vector `v` over `Frac F₂⟦U, V⟧`. -/
theorem exAN_fb_frobMat_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (sys : cubAL_StateSys 2 S (ZMod 2)) (v : S → exAN_L2) (s : S) :
    ((exAN_frobMat sys).map (algebraMap exAN_K2 exAN_L2) *ᵥ v) s =
      ∑ ε : Fin 2 → Fin 2, algebraMap (MvPowerSeries (Fin 2) (ZMod 2)) exAN_L2
        (MvPowerSeries.X 0 ^ (ε 0 : ℕ) * MvPowerSeries.X 1 ^ (ε 1 : ℕ)) * v (sys.trans ε s) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, exAN_frobMat, map_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [Finset.sum_eq_single (sys.trans ε s)]
  · simp only [↓reduceIte, exAN_algebraMap_poly, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
      MvPolynomial.coe_X]
  · intro t _ ht
    simp only [ht.symm, ↓reduceIte, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The system `field:frobenius` in matrix form over `F₂(U, V)`: `D = M D^{[2]}` in
`(Frac F₂⟦U, V⟧)^S`, with componentwise squaring. -/
theorem exAN_stateFrac_frobenius {S : Type*} [Fintype S] [DecidableEq S]
    (sys : cubAL_StateSys 2 S (ZMod 2)) (hpad : cubAL_PadInv sys) :
    exAN_stateFrac sys =
      (exAN_frobMat sys).map (algebraMap exAN_K2 exAN_L2) *ᵥ exAN_stateFrac sys ^ 2 := by
  funext s
  rw [exAN_fb_frobMat_mulVec]
  have h := congrArg (algebraMap (MvPowerSeries (Fin 2) (ZMod 2)) exAN_L2)
    (exAN_frobenius_system sys hpad s)
  rw [map_sum] at h
  simp only [map_mul, map_pow] at h
  simpa only [exAN_stateFrac, Pi.pow_apply, map_mul, map_pow] using h

/-- **The digit functions are algebraic and separable over `F₂(U, V)`** (tex l.4096): every
`D_s` is algebraic and separable, and the field generated by all `D_s` is a finite separable
extension of `F₂(U, V)`. -/
theorem exAN_stateFrac_algebraic {S : Type*} [Fintype S] [DecidableEq S]
    (sys : cubAL_StateSys 2 S (ZMod 2)) (hpad : cubAL_PadInv sys) :
    (∀ s, IsAlgebraic exAN_K2 (exAN_stateFrac sys s)) ∧
    (∀ s, IsSeparable exAN_K2 (exAN_stateFrac sys s)) ∧
    FiniteDimensional exAN_K2
      (IntermediateField.adjoin exAN_K2 (Set.range (exAN_stateFrac sys))) ∧
    Algebra.IsSeparable exAN_K2
      (IntermediateField.adjoin exAN_K2 (Set.range (exAN_stateFrac sys))) := by
  have hf := exAN_stateFrac_frobenius sys hpad
  exact ⟨cubAP_frob_isAlgebraic _ _ hf, cubAP_frob_isSeparable _ _ hf,
    cubAP_frob_adjoin _ _ hf⟩

/-- `F₂(U, V)`-embeddings of the relative algebraic closure of `F₂(U, V)` in
`Frac F₂⟦U, V⟧` into an algebraic closure exist. -/
theorem exAN_nonempty_embedding (Kbar : Type*) [Field Kbar] [Algebra exAN_K2 Kbar]
    [IsAlgClosure exAN_K2 Kbar] :
    Nonempty (algebraicClosure exAN_K2 exAN_L2 →ₐ[exAN_K2] Kbar) := by
  have := IsAlgClosure.isAlgClosed exAN_K2 (K := Kbar)
  have : Module.IsTorsionFree exAN_K2 (algebraicClosure exAN_K2 exAN_L2) :=
    DivisionSemiring.to_moduleIsTorsionFree
  exact ⟨IsAlgClosed.lift⟩

/-- **Inventory J127 (tex l.4091-4096) and the generic part of J82 (tex l.880): the
two-variable Frobenius system of a finite padding-invariant two-input system.** Let `sys` be a
finite transition system reading pairs of binary digits, with output in `F₂` and
`out(δ_{00} s) = out(s)`; let `D_s ∈ F₂⟦U, V⟧` be the coefficient series of the state `s`,
`K = F₂(U, V)`, `M = ∑_{i,j} U^i V^j T_{ij}`, `K̄` an algebraic closure of `K` and `A` the
algebraic closure of `K` in `Frac F₂⟦U, V⟧`.
1. `D_s(U, V) = ∑_{i,j ∈ {0,1}} U^i V^j D_{δ_{ij}(s)}(U, V)²` (equation `field:frobenius`), and
   `D_s(0, 0) = out(s)`.
2. The constant terms select the formal solution: a family `E` with `E_s(0, 0) = out(s)`
   solving the system is `D`.
3. In matrix form `D = M D^{[2]}` over `K`; every `D_s` is algebraic and separable over `K`,
   and `K(D_s : s)` is a finite separable extension of `K`.
4. `K`-embeddings `ι : A → K̄` exist, and for EVERY such `ι` the vector `ι(D)` lies in the
   solution space `S_M = {x ∈ K̄^S : x = M x^{[2]}}` and every `ι(D_s)` lies in the solution
   field `N_M` (generated over `K` by the coordinates of the elements of `S_M`).
5. `S_M` is a finite `F₂`-vector space of dimension `r ≤ |S|`; `N_M / K` is finite Galois;
   `Gal(N_M / K)` acts faithfully and `F₂`-linearly on `S_M` (`cubAP_galRep` is injective), the
   matrices of the action in every `F₂`-basis give an injective homomorphism into `GL_r(F₂)`,
   and `[N_M : K] ≤ ∏_{i<r} (2^r - 2^i)`. -/
theorem exAN_frobenius {S : Type*} [Fintype S] [DecidableEq S]
    (sys : cubAL_StateSys 2 S (ZMod 2)) (hpad : cubAL_PadInv sys) (Kbar : Type*) [Field Kbar]
    [Algebra exAN_K2 Kbar] [IsAlgClosure exAN_K2 Kbar] [Module (ZMod 2) Kbar] :
    ((∀ s, exAN_stateSeries sys s =
        ∑ ε : Fin 2 → Fin 2, MvPowerSeries.X 0 ^ (ε 0 : ℕ) * MvPowerSeries.X 1 ^ (ε 1 : ℕ) *
          exAN_stateSeries sys (sys.trans ε s) ^ 2) ∧
      ∀ s, MvPowerSeries.constantCoeff (exAN_stateSeries sys s) = sys.out s) ∧
    (∀ E : S → MvPowerSeries (Fin 2) (ZMod 2),
      (∀ s, MvPowerSeries.constantCoeff (E s) = sys.out s) →
      (∀ s, E s = ∑ ε : Fin 2 → Fin 2,
        MvPowerSeries.X 0 ^ (ε 0 : ℕ) * MvPowerSeries.X 1 ^ (ε 1 : ℕ) *
          E (sys.trans ε s) ^ 2) →
      E = exAN_stateSeries sys) ∧
    (exAN_stateFrac sys =
        (exAN_frobMat sys).map (algebraMap exAN_K2 exAN_L2) *ᵥ exAN_stateFrac sys ^ 2 ∧
      (∀ s, IsAlgebraic exAN_K2 (exAN_stateFrac sys s)) ∧
      (∀ s, IsSeparable exAN_K2 (exAN_stateFrac sys s)) ∧
      FiniteDimensional exAN_K2
        (IntermediateField.adjoin exAN_K2 (Set.range (exAN_stateFrac sys))) ∧
      Algebra.IsSeparable exAN_K2
        (IntermediateField.adjoin exAN_K2 (Set.range (exAN_stateFrac sys)))) ∧
    (Nonempty (algebraicClosure exAN_K2 exAN_L2 →ₐ[exAN_K2] Kbar) ∧
      ∀ (ι : algebraicClosure exAN_K2 exAN_L2 →ₐ[exAN_K2] Kbar)
        (v : S → algebraicClosure exAN_K2 exAN_L2),
        (∀ s, (v s : exAN_L2) = exAN_stateFrac sys s) →
          (fun s ↦ ι (v s)) ∈ cubAP_SolSet exAN_K2 Kbar (exAN_frobMat sys) ∧
            ∀ s, ι (v s) ∈ cubAP_NM exAN_K2 Kbar (exAN_frobMat sys)) ∧
    (Finite (cubAP_SolSet exAN_K2 Kbar (exAN_frobMat sys)) ∧
      Nat.card (cubAP_SolSet exAN_K2 Kbar (exAN_frobMat sys)) =
        2 ^ cubAP_solDim exAN_K2 Kbar (exAN_frobMat sys) ∧
      cubAP_solDim exAN_K2 Kbar (exAN_frobMat sys) ≤ Fintype.card S ∧
      FiniteDimensional exAN_K2 (cubAP_NM exAN_K2 Kbar (exAN_frobMat sys)) ∧
      IsGalois exAN_K2 (cubAP_NM exAN_K2 Kbar (exAN_frobMat sys)) ∧
      Function.Injective (cubAP_galRep exAN_K2 Kbar (exAN_frobMat sys)) ∧
      (∀ b : Module.Basis (Fin (cubAP_solDim exAN_K2 Kbar (exAN_frobMat sys))) (ZMod 2)
          (cubAP_SolSet exAN_K2 Kbar (exAN_frobMat sys)),
        Function.Injective (cubAP_galMatrix exAN_K2 Kbar (exAN_frobMat sys) b)) ∧
      Module.finrank exAN_K2 (cubAP_NM exAN_K2 Kbar (exAN_frobMat sys)) ≤
        ∏ i ∈ Finset.range (cubAP_solDim exAN_K2 Kbar (exAN_frobMat sys)),
          (2 ^ cubAP_solDim exAN_K2 Kbar (exAN_frobMat sys) - 2 ^ i)) := by
  have hf := exAN_stateFrac_frobenius sys hpad
  have hD : ∀ s, exAN_stateFrac sys s ∈ algebraicClosure exAN_K2 exAN_L2 := fun s ↦
    mem_algebraicClosure_iff.mpr ((exAN_stateFrac_algebraic sys hpad).1 s)
  obtain ⟨hfin, -, hcard, hdim⟩ := cubAP_SolSet_dim exAN_K2 Kbar (exAN_frobMat sys)
  refine ⟨⟨fun s ↦ exAN_frobenius_system sys hpad s,
      fun s ↦ exAN_constantCoeff_stateSeries sys s⟩,
    fun E h0 hE ↦ exAN_frobenius_unique sys hpad E h0 hE,
    ⟨hf, exAN_stateFrac_algebraic sys hpad⟩,
    ⟨exAN_nonempty_embedding Kbar, fun ι v hv ↦ ?_⟩,
    hfin, hcard, hdim, (cubAP_NM_finite_separable _ _ _).1, cubAP_NM_isGalois _ _ _,
    cubAP_galRep_injective _ _ _, fun b ↦ cubAP_galMatrix_injective _ _ _ b,
    (cubAP_NM_finrank_le _ _ _).1⟩
  have hvD : v = fun s ↦ ⟨exAN_stateFrac sys s, hD s⟩ := by
    funext s
    exact Subtype.ext (hv s)
  rw [hvD]
  exact ⟨cubAP_embed_mem_SolSet exAN_K2 Kbar _ ι (exAN_frobMat sys) (exAN_stateFrac sys) hD hf,
    fun s ↦ cubAP_embed_mem_NM exAN_K2 Kbar _ ι (exAN_frobMat sys) (exAN_stateFrac sys) hD hf s⟩

end Ising3D
