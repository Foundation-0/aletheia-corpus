/- Reading edition
Proves cone closure definability. Algebraic numbers with bounded polynomials are
substituted into bounded integral polynomials, and vanishing of bounded polynomials is
preserved under coordinate equivalence.
-/

import P.SpecialSubvarieties.F.FinitenessStatementInterfaces
import P.SpecialPoints.B.BoundedPolynomialEquationModels
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.V.VanishingIdealGeneratorBounds
import P.SpecialPoints.B.BoundedAlgebraicInterface

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Q.ConeDefinabilityProof
open MvPolynomial PureShimuraBounds2 PureShimuraBounds2.termModel
variable {κ : Type} [Fintype κ] {R : ℕ} {η : ℂ}
attribute [local irreducible] PureShimuraBounds2.A

theorem flagWeightsSatisfy_of_algebraic (h : HasBoundedAnnihilatingPolynomial R η) : flagWeightsSatisfy R η := by
  obtain ⟨P, p0, ⟨d, s⟩, e⟩ := h
  have u : ∀ m : Unit →₀ ℕ, Finsupp.single () (m ()) = m := fun m => Finsupp.ext fun _ => Finsupp.single_eq_same
  have c : ∀ i, (∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m)).coeff i = P.coeff (Finsupp.single () i) := fun i => by
    refine (map_sum (Polynomial.lcoeff ℤ i) _ _).trans ((Finset.sum_eq_single (Finsupp.single () i) (fun m _ n => ?_) fun n => ?_).trans ?_)
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, if_neg]
      rintro rfl
      exact n (u m).symm
    · rw [notMem_support_iff.1 n, map_zero, map_zero]
    · simp
  refine ⟨∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m), fun z => p0 (MvPolynomial.ext _ _ fun m => ?_),
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (c i).trans (by_contra fun n => ?_), fun i => (c i).symm ▸ s _, ?_⟩
  · have := c (m ())
    rw [z, u] at this
    simpa using this.symm
  · have := AlgebraicHeight.exponent_le_of_mem_support2 d (mem_support_iff.2 n) ()
    rw [Finsupp.single_eq_same] at this
    omega
  · rw [aeval_def, eval₂_eq'] at e
    simpa using e
theorem eval_eq_zero_iff_of_eqv {x x' : κ → ℂ} {P : MvPolynomial κ ℂ} (l : 1 ≤ R) (e : Eqv complexEquality R () x () x') (h : productCoeff R P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : κ → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (κ × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (productCoeff_rename2 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => AlgebraicHeight.bounded_zero3 l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem exists_boundedComplexPoly_eval_eq (b : ScaleAtLeast65536 R) (c : Fintype.card κ ≤ R) (a : flagWeightsSatisfy R η) {P : MvPolynomial (Option κ) ℤ} (h : SizeAtMost2 R P) :
    ∃ Q, productCoeff (A 2 R) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P := by
  refine ⟨bind₁ (fun o => o.elim (C η) X) (map (algebraMap ℤ ℂ) P), polynomial_bound_mono2 (AlgebraicHeight.boundedPoly_bind (R := A (0 + 1) R) (Setup6.standardProductBasis c)
    (Fintype.card_option.trans_le (Setup6.ad b (Setup6.standardProductBasis c) (Setup6.constantLift b (by decide)))) (Setup6.constantLift b (by decide)) (fun o => ?_)
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans (Setup6.standardProductBasis h.1), fun m => ?_⟩) ((AlgebraicHeight.iterate_le_A_one_of_large (Setup6.hundred_le_lam b)).trans Setup6.A_comp_eq_add.le), fun x => ?_⟩
  · cases o
    exacts [AlgebraicHeight.boundedPoly_C (weight_mono3 a (Setup6.standardProductBasis le_rfl)), poly_bound_X (Setup6.constantLift b (by decide)) _]
  · rw [coeff_map]
    exact weight_mono3 (AlgebraicHeight.of_int_cast_abs_le (h.2 m) (le_trans (by decide) b)) (Setup6.standardProductBasis le_rfl)
  · exact (aeval_bind₁ x _ _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp)))
theorem snd {S : (κ → ℂ) → Prop} (l : 1 ≤ R) (d : coeffBound2 R S) : coeffBound2 R fun w : Unit × (κ → ℂ) => S w.2 :=
  fun _ w _ w' u => d () _ () _ fun P Q a b => by
    let e : κ × Unit → Empty ⊕ κ × Unit := .inr
    have v : ∀ (w : Unit × (κ → ℂ)) P, ev (K := ℂ) w (rename e P) = ev (K := ℂ) w.2 P := fun w P => eval_rename e _ P
    rw [← v, ← v, ← v, ← v]
    exact u _ _ (productCoeff_rename2 l Sum.inr_injective a) (productCoeff_rename2 l Sum.inr_injective b)

theorem matrixCentralizer : ConeClosureDefinability := fun κ _ R b c => ⟨fun η 𝓔 a h _ x _ x' e u P p s s0 => by
  obtain ⟨Q, hQCondition, hQRelation⟩ := exists_boundedComplexPoly_eval_eq b c (flagWeightsSatisfy_of_algebraic a) (h P p)
  have l : 1 ≤ A 9 R := Setup6.constantLift b (by decide)
  replace hQCondition : productCoeff (A 9 R) Q := polynomial_bound_mono2 hQCondition (Setup6.ack_iterate_mono_index (by decide))
  refine (hQRelation _).symm.trans ((joinedRays Q x').2 (fun n k => (eval_eq_zero_iff_of_eqv l e ⟨(homogeneousComponent_isHomogeneous n Q).totalDegree_le.trans
    (k.trans hQCondition.1), fun m => ?_⟩).1 ((joinedRays Q x).1 (fun s s0 => (hQRelation _).trans (u P p s s0)) n k)) s s0)
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [hQCondition.2 m, AlgebraicHeight.bounded_zero3 l], fun S d => by
  have id := ((K.everyAtom.defectIdeal Unit κ R _ () b (Nat.zero_le _) c (snd (le_trans (by decide) b) d)).2 _ (Or.inl rfl)).2 (·.elim)
  obtain ⟨-, -, ζ, a1, -, -, a3, -⟩ := K.everyAtom.kerFixedField (A 9 R) {z | flagWeightsSatisfy (A 9 R) z} (Setup6.hundred_le_lam b) fun _ h => h
  have e : A 1 (A 9 R) ≤ A 10 R := Setup6.A_comp_eq_add.le
  choose H h1 h2 using fun g : {f ∈ vanishingIdeal ℂ {x | S x} | productCoeff (A 9 R) f} => exists_int_polynomial_same_zeros K.everyAtom.algebraic_height_properties a3 (R := A 20 R)
    (Setup6.up (Setup6.ad b e (Setup6.ack_iterate_mono_index (by decide)))) (Setup6.up (Setup6.segmentProfile b (Setup6.toPoint2 b e) (Setup6.up e))) g.2.2
  refine ⟨ζ, hSizeBound10 (weight_mono3 a1 (Setup6.up e)), Set.range H, Set.forall_mem_range.2 h1, fun x => ?_⟩
  simp only [Set.forall_mem_range, h2]
  exact ⟨fun h f z => (id.le.trans (Ideal.span_le.2 fun g m => h ⟨g, m⟩) : _ ≤ RingHom.ker (eval x)) z, fun h g => h g g.2.1⟩⟩
end ShimuraComponentBounds.Q.ConeDefinabilityProof
