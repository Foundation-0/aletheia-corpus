/- Reading edition
Bounds factorial-scaled traces against a power basis and shows that bounded polynomial
relations suffice to extend generator assignments to ring homomorphisms.
-/

import P.SpecialPoints.A.AckermannIterateAndEquivalence
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly
import P.SpecialPoints.E.EtaleCriterionViaDifferentials
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.E.EffectiveZilberPinkFormulations

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds2.baseError
open MvPolynomial Setup6 K K.EqualityExpansion
open AlgebraicHeight (alg_bound_mono bounded_sum4 bounded_prod3 bounded_mul6)
open scoped Classical
variable {R : ℕ} (b : ScaleAtLeast65536 R)
include b
theorem exists_bounded_scaled_trace {E : Type} [Field E] [NumberField E] (p : PowerBasis ℚ E) (d : Module.finrank ℚ E ≤ R) (g : flagWeightsSatisfy R p.gen) {a : E} (h : flagWeightsSatisfy R a) (i) :
    ∃ y : ℤ, |y| ≤ A 5 R ∧ (y : ℂ) = (A 3 R).factorial * Algebra.trace ℚ E (a * p.basis i) := by
  have hFourIterLe : ∀ j, AlgebraicHeight.scale2^[4] (A j R) ≤ A (j + 1) R := fun j => (AlgebraicHeight.iterate_le_A_one_of_large (hundred_le_lam b)).trans_eq A_succ_eq.symm
  have a1 := bounded_prod3 (s := .range i) (f := fun _ => p.gen) ((Finset.card_range _).trans_le (i.2.le.trans (p.finrank.ge.trans d))) fun _ _ => g
  rw [Finset.prod_const, Finset.card_range, ← p.basis_eq_pow] at a1
  have a2 : flagWeightsSatisfy (A 2 R) (a * p.basis i) := alg_bound_mono (bounded_mul6 (alg_bound_mono h (standardProductBasis le_rfl)) (alg_bound_mono a1 (hFourIterLe 0)) (constantLift b (by norm_num))) (hFourIterLe 1)
  have a3 : flagWeightsSatisfy (A 3 R) (∑ ι : E →ₐ[ℚ] ℂ, ι (a * p.basis i)) :=
    alg_bound_mono (bounded_sum4 (standardProductBasis ((AlgHom.card ℚ E ℂ).trans_le d)) fun (ι : E →ₐ[ℚ] ℂ) _ => height_bound_map ι.toRingHom a2) (hFourIterLe 2)
  obtain ⟨u, v⟩ := (algebraic_height_properties _ _ a3).2.2.2.2.2.2 (Algebra.trace ℚ E (a * p.basis i)) (trace_eq_sum_embeddings (K := ℚ) ℂ (x := a * p.basis i)).symm
  generalize Algebra.trace ℚ E (a * p.basis i) = x at u v
  obtain ⟨w, r⟩ := Nat.dvd_factorial x.pos u
  refine ⟨w * x.num, ?_, by rw [r, Int.cast_mul, ← Rat.cast_intCast x.num, ← Rat.den_mul_eq_num]; push_cast; ring⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left v w.cast_nonneg).trans ((Nat.cast_mul _ _).ge.trans (Int.ofNat_le.2
    (segmentProfile b ((Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ r.symm)).trans (toPoint2 b le_rfl)) (up le_rfl))))
theorem gen (id : LatticeIndexBound) (fl : boundedPrimitiveElementStatement) {σ B L : Type} [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] {ρ : σ → B} (n : Fintype.card σ ≤ R)
    (s : Subring.closure (Set.range ρ) = ⊤) (d : coeffBound2 R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ) [CommRing L] [Algebra ℂ L] (ξ : σ → L)
    (h : ∀ P ∈ {P : MvPolynomial σ ℤ | SizeAtMost2 (A 15 R) P ∧ aeval ρ P = 0}, aeval ξ P = 0) :
    ∃ x : B →+* L, ∀ P : MvPolynomial σ ℤ, x (aeval ρ P) = aeval ξ P := by
  have e := ((id Unit σ R (fun a => ∃ x : B →+* ℂ, a.2 = x ∘ ρ) () b (Nat.zero_le R) n fun _ _ _ _ q => d _ _ _ _ (AlgebraicHeight.eqv_snd q)).2 _
    (.inl rfl)).2 fun j => j.elim
  refine (point2 s).2 ξ fun P z => (aeval_map_algebraMap ℂ ξ P).symm.trans ((e.le.trans ((Ideal.span_le (I := RingHom.ker (aeval (R := ℂ) ξ))).2 ?_))
    (show map (algebraMap ℤ ℂ) P ∈ _ by rintro _ ⟨x, rfl⟩; rw [aeval_map_algebraMap, aeval_comp_ring_hom4, z, map_zero]))
  rintro g ⟨g1, g2⟩
  obtain ⟨-, -, ζ, hZetaMem, hZetaBound, hZetaRel, -, hZetaSpec⟩ := fl _ {z | flagWeightsSatisfy (A 9 R) z} (hundred_le_lam b) fun _ h => h
  have m : ∀ a, g.coeff a ∈ IntermediateField.adjoin ℚ {ζ} := fun a => hZetaRel.ge (IntermediateField.subset_adjoin ℚ _ (g2.2 a))
  rw [← hZetaRel] at hZetaSpec
  let p := IntermediateField.adjoin.powerBasis (hZetaBound.tower_top (A := ℚ))
  haveI := p.finite
  haveI : NumberField (IntermediateField.adjoin ℚ {ζ}) := {}
  choose y one_le_y y2 using fun i a => exists_bounded_scaled_trace (hundred_le_lam (hundred_le_lam b)) p hZetaSpec.1 (bound_of_injective_map (algebraMap _ ℂ) hZetaMem) (a := ⟨_, m a⟩)
    (bound_of_injective_map (algebraMap _ ℂ) (alg_bound_mono (g2.2 a) (standardProductBasis le_rfl))) i
  have hSumCoeff : ∀ i a, (∑ a ∈ g.support, monomial a (y i a)).coeff a = y i a := fun i a => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with c
    exacts [rfl, Int.cast_injective (α := ℂ) (by
      rw [y2, show (⟨_, m a⟩ : IntermediateField.adjoin ℚ {ζ}) = 0 from Subtype.ext (notMem_support_iff.1 c)]; simp)]
  obtain ⟨t1, t2⟩ := trace_descent_and_dual_basis_expansion s p.basis m (fun x => g1 _ ⟨x, rfl⟩) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun i a =>
    (congrArg _ (hSumCoeff i a)).trans (y2 i a)
  refine Set.mem_of_eq_of_mem t2 (sum_mem fun i _ => (map_smul _ _ _).trans (smul_eq_zero_of_right _ ((aeval_map_algebraMap ℂ ξ _).trans
    (h _ ⟨⟨totalDegree_finsetSum_le fun a c => (totalDegree_monomial_le _ _).trans ((le_totalDegree c).trans (up g2.1)), fun a => ?_⟩, t1 i⟩))))
  rw [hSumCoeff, show A 15 R = A 5 (A 1 (A 9 R)) by rw [A_comp_eq_add, A_comp_eq_add]]
  exact one_le_y i a

end PureShimuraBounds2.baseError
