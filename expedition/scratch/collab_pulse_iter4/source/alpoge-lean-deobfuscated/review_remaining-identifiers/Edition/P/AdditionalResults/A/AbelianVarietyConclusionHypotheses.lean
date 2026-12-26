/- Reading edition
Defines the combined hypotheses and uses numerical estimates and finite set bounds to
derive two conclusions and the imported two variety statement.
-/

import P.AdditionalResults.A.AnalyticFrameRealizationStatements
import P.AdditionalResults.U.UniformRepresentationBoundsAssembly

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2
open NumberFieldHeights4 Module Matrix CategoryTheory MonObj
open Siegel2.ThetaAndLieBounds (ComplexSubfield)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure CombinedHypotheses : Prop where
  localShiftPoint : MainPairBoundStatement
  num : NumericalBounds
  left_independent_input_proof : SaturatedSubringAndLieDataCountBound
  bas : PeriodMatrixChangeOfBasis
  bounded_common_field_with_conjugation : BoundedCommonFieldWithConjugation
  left_supplement_of_base : RealizedLevelStructureExists
  right_base_of_compatible_forms : CommonCharacterForRealizedForms
  left_combined_of_linear_input : TorsionCompatibilityOfRealizations
  right_combined_supplement_proof : TorsionHomDuality
  up : BaseChangeEquivalenceExists
  supplementary_consequence_of_linear : UniformizationHomDuality
  final_consequence_of_base : SiegelModelFieldBound
  res : CompatibleGaloisRestrictionExists
  remaining_condition : EmbeddingAndPeriodMatrixExistence
  first_supplement_of_conjugation : EndOrderFromDual
  kernel_finiteness_proof : SmallKernelIsogenyFromScaledInverse
  third_supplement_proof : HomAndGaloisLiftReduction
  tsub : SubgroupProjectorReduction
  torsionCountReduction : TorsionCountReduction
  fixed_torsion_bound_of_cm_properties : FixedTorsionBound

theorem up_preserves_torsion_conditions {K : Ground2} {A : AbelianVariety2 K} {g} (Φ : LevelStructure3 A g) (u) : IsTorsionParametrization (Φ.up u) := fun n =>
  ⟨u.injective.comp (Φ.tEmbedding n).1, fun P => by
    obtain ⟨Q, rfl⟩ := u.surjective P
    rw [← map_pow, u.map_eq_one_iff, ← (Φ.tEmbedding n).2]
    exact exists_congr fun _ => u.injective.eq_iff⟩

namespace CombinedHypotheses
variable (o : CombinedHypotheses) {g d R : ℕ} (s : Sc (32 * (g + 1) ^ 2) R)
include o s

omit o in
theorem le : 4 * g ≤ R := (s.2 g (by nlinarith)).2.2

theorem exists_bounded_two_variety_data {K : Ground2} [NumberField K] (A B : AbelianVariety2 K) (e : Algebraic2 →+* ℂ) (l : finrank ℚ K ≤ d)
    (a : A.dim2 ≤ g) (b : B.dim2 ≤ g) {Φ : LevelStructure3 A A.dim2} {Φ' : LevelStructure3 B B.dim2} (p : Real e Φ)
    (p' : Real e Φ') : ∃ (k : ComplexSubfield) (r : FixingAutomorphisms k →* absoluteGaloisGroup K) (c : _), IsEmbeddingCompatible e r ∧ IsComplexConjugation c ∧ PairBoundConclusions Φ.L Φ'.L r c (scale2 61 R d) := by
  have q := le s
  obtain ⟨k₁, f₁, d₁, m₁, h₁⟩ := o.final_consequence_of_base K A A e _ Φ R p s.1 (by omega)
  obtain ⟨k₂, f₂, d₂, -, h₂⟩ := o.final_consequence_of_base K B B e _ Φ' R p' s.1 (by omega)
  obtain ⟨k, l₁, l₂, f, hfSpec, c, hc⟩ := o.bounded_common_field_with_conjugation k₁ k₂ f₁ f₂
  obtain ⟨r, hr⟩ := o.res K e k fun x => l₁ (m₁ x)
  obtain ⟨χ, hχ⟩ := o.right_base_of_compatible_forms K
  refine ⟨k, r, c, hr, hc, (o.localShiftPoint _ _ _ Φ.L Φ'.L g R k r c χ (by simp; omega) (by simp; omega) s f hc
    ⟨hχ A e _ Φ p, o.left_combined_of_linear_input K A A e _ _ Φ Φ p p, h₁ k l₁ r hr⟩ ⟨hχ B e _ Φ' p', o.left_combined_of_linear_input K B B e _ _ Φ' Φ' p' p', h₂ k l₂ r hr⟩
    (o.left_combined_of_linear_input K A B e _ _ Φ Φ' p p') (o.left_combined_of_linear_input K B A e _ _ Φ' Φ p' p)).mono
    (o.num.1 60 2 61 R _ _ s.1 (by omega) (by omega) (hfSpec.trans (le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul
      (d₁.trans (Nat.mul_le_mul_left _ l)) (d₂.trans (Nat.mul_le_mul_left _ l))) 2)
      ((o.num.2.1 0 R d s.1).2.2 0 (Nat.zero_le _)).2.2)))⟩

theorem intermediate_bounds_of_final_bound (h : scale2 99 R d ≤ bound g d) : scale2 61 R d ≤ bound g d ∧ scale2 1 R (scale2 61 R d) ≤ bound g d :=
  ⟨(o.num.1 61 0 99 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1).trans h,
    (o.num.1 1 61 99 R _ _ s.1 (by omega) (by omega) le_rfl).trans h⟩
end CombinedHypotheses

theorem exists_finset_of_encard_le {α : Type} {S T : Set α} {a b : ℕ} (h : T.encard ≤ a) (l : a ≤ b) (s : S ⊆ T) :
    ∃ F : Finset α, F.card ≤ b ∧ ∀ x, x ∈ F ↔ x ∈ S := by
  have f := (Set.finite_of_encard_le_coe h).subset s
  refine ⟨f.toFinset, le_trans (ENat.natCast_le_natCast.1 ?_) l, fun _ => f.mem_toFinset⟩
  rw [← f.encard_eq_coe_toFinset_card]
  exact (Set.encard_le_encard s).trans h

theorem first_conclusion_of_hypotheses (o : CombinedHypotheses) : EndomorphismOrderFiniteness := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.intermediate_bounds_of_final_bound s (h d d₀)
  have q := CombinedHypotheses.le s
  obtain ⟨S, c, m⟩ := exists_finset_of_encard_le (S := {O | Order (scale2 61 R d) O ∧ IsSaturated2 O.toAddSubgroup})
    (o.left_independent_input_proof (Fin g ⊕ Fin g) R (scale2 61 R d) s.1 (by simp; omega)).1 z.2 fun _ b => ⟨b.1.1, b.2⟩
  refine ⟨S, c, fun O b => ((m O).1 b).1.mono z.1, ?_⟩
  rintro K _ A l rfl
  obtain ⟨e, -⟩ := (o.remaining_condition K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.left_supplement_of_base K A A e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨k, r, c, -, -, P⟩ := o.exists_bounded_two_variety_data s A A e l le_rfl le_rfl p p
  obtain ⟨v, O, a₁, a₂, a₃⟩ := P.ord ⊥
  obtain ⟨v', O', b₁, b₂, b₃⟩ := P.ord ⊤
  exact ⟨⟨O, (m O).2 ⟨a₁, a₂⟩, o.first_supplement_of_conjugation _ _ _ _ _ _ v O (up_preserves_torsion_conditions Φ u) (o.supplementary_consequence_of_linear K A A e _ _ Φ Φ u u p p hu hu) a₃⟩,
    O', (m O').2 ⟨b₁, b₂⟩, o.first_supplement_of_conjugation _ _ _ A.toGrp _ _ v' O' Φ.tEmbedding (o.right_combined_supplement_proof K A A e _ _ Φ Φ p p) b₃⟩

theorem second_conclusion_of_hypotheses (o : CombinedHypotheses) : PeriodLatticeFiniteness := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.intermediate_bounds_of_final_bound s (h d d₀)
  have q := CombinedHypotheses.le s
  obtain ⟨S, c, m⟩ := exists_finset_of_encard_le (o.left_independent_input_proof (Fin g ⊕ Fin g) R (scale2 61 R d) s.1 (by simp; omega)).2 z.2 subset_rfl
  refine ⟨S, c, fun x b => BoundedLieData.mono z.1 ((m x).1 b), ?_⟩
  rintro K _ A l rfl σ
  obtain ⟨⟨e, rfl⟩, a, b⟩ := o.remaining_condition K A A σ
  refine ⟨a, fun Λ hΛ => ?_⟩
  obtain ⟨Φ, p⟩ := o.left_supplement_of_base K A A e
  obtain ⟨k, r, c, -, -, P⟩ := o.exists_bounded_two_variety_data s A A e l le_rfl le_rfl p p
  obtain ⟨v, j, E, a₁, a₂, a₃⟩ := P.third_joint_of_generation_and_bounds
  obtain ⟨Q, hQ⟩ := b e _ Φ Λ p hΛ
  exact ⟨_, j, E, o.bas _ _ Λ Q _ j v hQ a₁, a₂, (m _).2 a₃⟩

theorem two_variety_result_of_hypotheses (o : CombinedHypotheses) : importedTwoVarietyStatement := fun g d K _ A B l a b => by
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.intermediate_bounds_of_final_bound s (h d (finrank_pos.trans_le l))
  have q := CombinedHypotheses.le s
  obtain ⟨e, -⟩ := (o.remaining_condition K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.left_supplement_of_base K A A e
  obtain ⟨Φ', p'⟩ := o.left_supplement_of_base K B B e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨u', hu'⟩ := o.up K B B
  obtain ⟨k, r, c, hr, hc, P⟩ := o.exists_bounded_two_variety_data s A B e l a b p p'
  have w : scale2 61 R d ^ card (PeriodLatticeRealization.symplecticIndex A.dim2) ≤ bound g d :=
    ((o.num.2.1 0 R _ s.1).2.2 _ (by simp; omega)).2.1.trans z.2
  have P' := P.mono z.1
  have D := o.right_combined_supplement_proof K A B e _ _ Φ Φ' p p'
  have D₀ := o.right_combined_supplement_proof K A A e _ _ Φ Φ p p
  have T := o.torsionCountReduction K A A e _ Φ k r c _ _ hr hc w P.tor
  exact ⟨⟨o.kernel_finiteness_proof _ _ _ _ A.toGrp B.toGrp _ _ _ _ _ Φ.tEmbedding Φ'.tEmbedding D w (P.iso ⊤),
    o.kernel_finiteness_proof _ _ _ _ _ _ _ _ _ _ _ (up_preserves_torsion_conditions Φ u) (up_preserves_torsion_conditions Φ' u') (o.supplementary_consequence_of_linear K A B e _ _ Φ Φ' u u' p p' hu hu') w (P.iso ⊥)⟩,
    (o.third_supplement_proof K A B _ _ Φ Φ' _).1 D P'.polynomial_map_height_bound, o.tsub K A A _ Φ _ D₀ P'.sub P'.paired_common_condition_proof, (o.third_supplement_proof K A B _ _ Φ Φ' _).2 D₀ P'.commutant_bound_of_pow_sub,
    T, o.fixed_torsion_bound_of_cm_properties K A A Φ _ T⟩

end TorsionPoints2
