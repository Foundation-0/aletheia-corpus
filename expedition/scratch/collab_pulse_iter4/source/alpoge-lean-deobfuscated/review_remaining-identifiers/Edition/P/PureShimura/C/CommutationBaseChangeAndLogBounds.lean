/- Reading edition
Transfers vanishing of adjoint actions between rational, ℓ-adic and complex coefficients
through base change, and records elementary logarithmic bounds by powers of a parameter at
least two.
-/

import P.PureShimura.S.SemiconjugacyAndSpectrumBounds
import P.PureShimura.G.GaloisFixingSubgroupsAndLevels

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence B Filter Topology
open Transfer4 (RulePiece queryKey Lower2 logT ForwardStep)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix IsConjugateAtLevel DiscriminantBoundOfDefinition PolynomialBoundOfLogDescent)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open GeometricPointStabilizers.R (supported_on_mono integralSize_mono2 forwardStep_mono span_le_of_real_mem conj_mem_degreeBlock bracket_mem_complexSpan mem_degreeBlock2 complexMatrix_mulVec_ratToComplex map_mulVec2 complexMatrix_map_ringEquiv)
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open PureShimura2.LT (hLowBound3 ad_ratToComplex ratToComplex_ad_mulVec)
open SubdataAndModularForms (hMem8)
open scoped IntermediateField
section
variable {n m : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime]
theorem pow_mulVec_of_fixed {R : Type} [CommRing R] {g : SquareMatrix n R} {b} (e : g *ᵥ b = b) (j : ℕ) : g ^ j *ᵥ b = b := by
  induction j with
  | zero => rw [pow_zero, one_mulVec]
  | succ j h => rw [pow_succ, ← mulVec_mulVec, e, h]
theorem ad_mulVec_eq_zero_of_fixed {g : SquareMatrix n ℚ_[l]} {a b} (h : BoxInputIndex L g a) (e : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := h.elim fun _ t =>
  tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp t.2) (tendsto_const_nhds.congr fun j => by
    simp [smul_mulVec, sub_mulVec, pow_mulVec_of_fixed e])
theorem embed_comp_ratVec (κ : ℚ_[l] →+* ℂ) (a : Vec2 n ℚ) : κ ∘ indexMap2 a = hLowBound3 n a := funext fun _ => map_ratCast κ _
theorem ad_embed_eq_zero_iff (κ : ℚ_[l] →+* ℂ) {a b : Vec2 n ℚ_[l]} : ad L ℂ (κ ∘ a) *ᵥ (κ ∘ b) = 0 ↔ ad L ℚ_[l] a *ᵥ b = 0 := by
  rw [← ad_map_ringHom, ← PadicLevelBounds.AdelicCongruence.comp_mulVec_eq_map_mulVec2]
  exact ⟨fun h => funext fun i => (map_eq_zero κ).1 (congrFun h i), fun h => h ▸ funext fun _ => map_zero κ⟩
theorem mem_baseChange_of_ad_zero {t : Vec2 n ℚ} {b} (h : ad L ℂ (hLowBound3 n t) *ᵥ b = 0) : b ∈ degreeBlock (LinearMap.ker (ad L ℚ t).mulVecLin) :=
  mem_rationalSpan_iff_forall_functional.2 fun φ => funext fun i => by
    simpa [ad_ratToComplex, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem ad_baseChange_eq_zero {V W : RationalSubspace n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b = 0) : ∀ a ∈ degreeBlock V, ∀ b ∈ degreeBlock W, ad L ℂ a *ᵥ b = 0 := fun a u b v =>
  (span_le_of_real_mem (S := ⊥)).2 (fun _ u => (congrArg _ u).trans (map_zero _)) (bracket_mem_complexSpan (W' := ⊥) h a u b v)
end
theorem log_mul_le {X : ℝ} {a b e f : ℕ} (x : 2 ≤ X) (a0 : 0 < a) (exists_injective_family_of_distinct_fibers : 0 < b) (p : Real.log a ≤ X ^ e) (q : Real.log b ≤ X ^ f) :
    Real.log (a * b : ℕ) ≤ X ^ (e + f + 1) := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  exact add_le_pow_succ_add x p q
theorem log_le_pow_self {X : ℝ} (x : 2 ≤ X) (c : ℕ) : Real.log c ≤ X ^ c := (Real.log_le_self c.cast_nonneg).trans (natCast_le_pow_self3 x c)
theorem weight_polynomial_matrix_bound {a X : ℝ} (h : a ≤ X) : a ≤ X ^ 1 := h.trans_eq (pow_one X).symm
variable {D : Datum2} {S : Scheme2}
theorem reg2 (hBaseInput15 : StripCentralizerStructure) (main_statement_of_component_inputs : BoundedDiagonalTorsion) {y U t B} (g : FrameworkConditions D y U t B) (m : IsConjugateAtLevel D (toFamily2 D U)) {A a b : Vec2 D.n ℂ} (r : ModularFunctionAlgebra D (toFamily2 D U) A)
    (p : ad D.L ℂ A *ᵥ a = 0) (q : ad D.L ℂ A *ᵥ b = 0) (p' : ad D.L ℂ (hLowBound3 _ (matrixCentralizer t)) *ᵥ a = 0)
    (q' : ad D.L ℂ (hLowBound3 _ (matrixCentralizer t)) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  obtain ⟨s1, s2, -⟩ := main_statement_of_component_inputs D U y g.map9.1.1
  obtain ⟨hMem, hSup⟩ := hBaseInput15 D U y A s1 m r
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (hSup a (hMem a p))
  rw [mulVec_add, ad_mul_vec_antisymm, ad_baseChange_eq_zero (fun a u b v => mem_centralizer_iff2.1 v a u) s hs.1 _ (mem_degreeBlock2 (s2.ge g.fix_advice.1.1)), neg_zero, zero_add] at p'
  rw [ad_add, add_mulVec, hMem b q s hs, zero_add]
  exact ad_baseChange_eq_zero g.fix_advice.2.2 c (complexSpan_inf.ge ⟨s2 ▸ hc, mem_baseChange_of_ad_zero p'⟩) b (mem_baseChange_of_ad_zero q')
theorem of_rational_approx {U : RationalSubspace D.n} {N N' : ℕ} (o : 0 < N') (q : ℚ) (e : q * N = N') (h : ∀ a, ∃ b b', matrixCentralizer b' = q • matrixCentralizer b ∧ matrixCentralizer b ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • matrixCentralizer a - matrixCentralizer b) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0) : D.PrimePowerOrbitLocalSpec U N' := ⟨o, fun a => by
  obtain ⟨b, b', f, u, k⟩ := h a
  exact ⟨b', f ▸ U.smul_mem q u, fun x v => by rw [f, ← e, mul_smul, ← smul_sub, smul_dotProduct, k x v, smul_zero]⟩⟩
theorem main_theorem8 (gen : PrimeToPTorsionGeneration) (hBaseInput15 : StripCentralizerStructure) (hFlatRep : FixedVectorCommutation) (log : LogarithmExistence) (hIndex2 : NumberFieldGaloisIndex) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (projectiveNumerator : PadicLevelBounds.BoundedSplitPrimeForPairs) : ExtImpliesLocalDataBounds S := fun x ty D U₀ s cr => by
  obtain ⟨r₀, _, r2, hRSpec⟩ := x.hIgnore.1 D U₀ s
  obtain ⟨_, _, _, _, _, _, _, _, d⟩ := cr
  obtain ⟨c, c', -, hIgnore⟩ := x.hIgnore.2.2.1 x.ar.1 D (unit_square_roots_finite_field s) ⟨by_contra fun e => d.cut.chartData2.1.1 (funext fun i => absurd i.pos e),
    d.cut.chartData2.1.2⟩ r₀ r2
  obtain ⟨b, hGen⟩ := gen D
  obtain ⟨w⟩ := (projectiveNumerator r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, r₀, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.map9.1).1
  obtain ⟨g1, ⟨N, n1, hNSpec⟩, -⟩ := hGen y U t B g m
  have n0 := hNSpec.1
  obtain ⟨r, k₁, _, hRelZero, localSubring, reducedPoly, chainDim, h⟩ := hIgnore y k η _ t ((B + 1) * N) (hRSpec y i.1 hy) i o g1 (of_rational_approx (by positivity) (B + 1) (by simp) fun a =>
    (hNSpec.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [matrixCentralizer], h⟩) fun j => (g.fix_advice.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have hOFirst := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have hBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
  have hTwoLeXAdd : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    pow_le_pow_mul5 (le_of_eq_of_le (by push_cast; ring) (add_le_pow_succ_add (hTwoLeXAdd p q) (weight_polynomial_matrix_bound (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (mul_le_pow_add7 (hTwoLeXAdd p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (pow_le_pow_mul5 (weight_polynomial_matrix_bound (a := B + 2) (by simp only [X]; linarith)) b))
        (weight_polynomial_matrix_bound (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := hTwoLeXAdd 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, log_mul_le x0 hRelZero (by omega) (localSubring.trans h0) (log_le_pow_self x0 _), inferInstance,
    reducedPoly.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (hIndex2 k₁).2 q O σ p fun e => n ((chainDim q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn hCond => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (haAux7 R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ mem_fixing_subgroup_iff2.1 σ.2 a (l j)) (e ▸ hγ)
    ((mem_kernel_iff_sameValueAt (by omega) hγ).1 cn) (hFlatRep D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (ad_embed_eq_zero_iff w.κ).1 (reg2 hBaseInput15 main_statement_of_component_inputs g m ((hCond.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.map9.1)
        ((ad_embed_eq_zero_iff _).2 (ad_mulVec_eq_zero_of_fixed hA p)) ((ad_embed_eq_zero_iff _).2 (ad_mulVec_eq_zero_of_fixed hA q)) (embed_comp_ratVec w.κ (matrixCentralizer t) ▸ (ad_embed_eq_zero_iff _).2 p') (embed_comp_ratVec w.κ (matrixCentralizer t) ▸ (ad_embed_eq_zero_iff _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨lt_prime_of_factorial_dvd v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (hTwoLeXAdd p p.cast_nonneg)) (by omega))⟩
end PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem
