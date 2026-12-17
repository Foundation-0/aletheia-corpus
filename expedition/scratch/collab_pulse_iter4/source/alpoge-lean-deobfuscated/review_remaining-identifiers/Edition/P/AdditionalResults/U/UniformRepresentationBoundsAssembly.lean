/- Reading edition
Bundles the preliminary hypotheses, proves monotonicity of the bounded properties, and
combines them to obtain all uniform bounds for pairs of compatible Galois representations.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2
open Matrix Module
open Siegel2.ThetaAndLieBounds (ComplexSubfield)
open Fintype (card)

structure PreliminaryHeightHypotheses : Prop where
  base_consequence_proof : HomSaturationAndIsometricMatchLaws
  stability_properties_of_base : EndomorphismStability
  avg : ProjectionIndexBound
  key : RigidityFromProjectionBound
  homLiftingFromSum : HomLiftingFromSum
  paired_common_condition_proof : StableProjectionFromSumRigidity
  tor : ConditionalRationalTorsionBound
  sub : StableSubgroupBoundFromBasisChanges
  commutant_bound_of_pow_sub : CommutantBoundFromPowerSubgroups
  iso : BasisChangeBoundFromSumProjections
  ord : EndomorphismOrdersFromProjectionBound
  num : NumericalBounds
  consequence_of_shared_condition : kernelBoundTransfer
  relation_consequence_of_bounds : MinimalSubspaceSpanBound
  consequence_of_common_and_shared : SiegelProjectionStatement
  third_joint_of_generation_and_bounds : FormBoundFromCore
  left_auxiliary_condition_proof : CompatibleSumClosed
  right_auxiliary_of_conjugation : CompatibleConjugateClosed
  additional_base_consequence_of_base : CompatiblePowerAndIsogenyClosed
  base_witness_of_siegel_input : PeriodSetupExists

variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ}
  {X Y R h : ℕ} {k : ComplexSubfield} {r : FixingAutomorphisms k →* Γ} {χ : Γ → ProfiniteIntegers} {Δ : Subgroup Γ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem Small2.mono {S : Set (Matrix κ ι ℤ)} (l : X ≤ Y) (s : Small2 X S) : Small2 Y S := fun _ m =>
  AddSubgroup.closure_mono (fun _ b => by exact ⟨b.1, fun i j => (b.2 i j).trans (Nat.cast_le.2 l)⟩) (s m)
theorem Order.mono {O : Subring (Matrix ι ι ℤ)} (l : X ≤ Y) (s : Order X O) : Order Y O :=
  ⟨s.1.mono l, s.2.imp fun _ => Exists.imp fun _ b => ⟨b.1, b.2.trans (Nat.cast_le.2 l)⟩⟩
theorem BoundedLieData.mono {x} (l : X ≤ Y) (s : BoundedLieData (ι := ι) X x) : BoundedLieData Y x :=
  ⟨s.1.mono l, fun i j => (s.2.1 i j).trans (Nat.cast_le.2 l), s.2.2.trans (Nat.cast_le.2 l)⟩
theorem IsometricProjectionBound.mono (l : X ≤ Y) (s : IsometricProjectionBound L Δ X) : IsometricProjectionBound L Δ Y := fun L₁ i =>
  (s L₁ i).imp fun _ b => ⟨b.1.trans l, b.2⟩
theorem EndomorphismOrders.mono (l : X ≤ Y) : EndomorphismOrders L Δ X → EndomorphismOrders L Δ Y := fun ⟨γ, O, a, b⟩ => ⟨γ, O, a.mono l, b⟩
theorem BoundedGeneratorsAndForms.mono {j : Matrix ι ι ℝ} (l : X ≤ Y) : BoundedGeneratorsAndForms j X → BoundedGeneratorsAndForms j Y := fun ⟨γ, j₁, E, a, b, c⟩ => ⟨γ, j₁, E, a, b, c.mono l⟩
theorem EquivariantBasisChanges.mono (l : X ≤ Y) (s : EquivariantBasisChanges L L' Δ X) : EquivariantBasisChanges L L' Δ Y := fun a =>
  let ⟨b, m, δ, c, d⟩ := s a; ⟨b, m, δ, c.trans l, d⟩
theorem PairBoundConclusions.mono {c} (l : X ≤ Y) (p : PairBoundConclusions L L' r c X) : PairBoundConclusions L L' r c Y :=
  ⟨fun Δ => (p.ord Δ).mono l, p.third_joint_of_generation_and_bounds.mono l, fun Δ => (p.iso Δ).mono l, p.polynomial_map_height_bound.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n H s => let ⟨N, u, m, a, b, d⟩ := p.sub n H s; ⟨N, u, m, a, b.trans l, d⟩,
    fun n H s a b => p.paired_common_condition_proof n H s a (l.trans_lt b), fun n => (p.commutant_bound_of_pow_sub n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n => (p.tor n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩⟩
theorem hom_bot_eq_trivial_hom : Hom L L' ⊥ = Hom (.ofComplexStructure L.j) (.ofComplexStructure L'.j) ⊥ := by
  ext a
  refine and_congr Iff.rfl (iff_of_true ?_ ?_) <;> intro s m <;> rw [Subgroup.mem_bot.1 m, map_one, map_one] <;> simp
theorem IsometricMatch.comap2 (i : IsometricMatch L L') : IsometricMatch (L.comap2 r) (L'.comap2 r) :=
  let ⟨a, T, m, b⟩ := i; ⟨a, T, ⟨m.1, fun s _ => m.2 (r s) trivial⟩, b⟩
theorem Sc.mono {h'} (s : Sc h R) (l : h' ≤ h) : Sc h' R := ⟨s.1, fun _ a => s.2 _ (a.trans l)⟩

namespace PreliminaryHeightHypotheses
variable (o : PreliminaryHeightHypotheses) (s : Sc h R) (f : FiniteDimensional ℚ k)
include o s f

theorem projection_and_generator_bounds {L : LatticeRepresentationData (FixingAutomorphisms k) ι} (l : 4 * card ι ≤ h) (m : HasSiegelModel k L) :
    (∃ N ≤ scale2 18 R (finrank ℚ k), Proj (Hom (.ofComplexStructure L.j) (.ofComplexStructure L.j) ⊥) N) ∧ BoundedGeneratorsAndForms L.j (scale2 25 R (finrank ℚ k)) := by
  obtain ⟨τ, a, b⟩ := o.base_witness_of_siegel_input k ι L m
  obtain ⟨γ, 𝔥, c, d, e⟩ := o.consequence_of_shared_condition _ R k τ (s.mono l) f a
  have q := (s.2 _ l).2.2
  have b' := (o.consequence_of_common_and_shared ι _ R 0 τ _ s.1 q b a.1).1 γ
  have x : Core _ _ := ⟨c, o.relation_consequence_of_bounds _ R _ _ 𝔥 s.1 q d e⟩
  have y := o.num.1 9 16 17 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  obtain ⟨N, n₁, n₂, -⟩ := (o.consequence_of_common_and_shared ι _ R _ _ _ s.1 q b' c.1).2 x
  exact ⟨⟨N, n₁.trans (o.num.1 4 17 18 R _ _ s.1 (by omega) (by omega) y), n₂⟩,
    (o.third_joint_of_generation_and_bounds ι _ R _ _ _ (s.mono l) b' x).mono (o.num.1 24 17 25 R _ _ s.1 (by omega) (by omega) y)⟩

theorem isometric_projection_bound (l : 4 * card ι ≤ h) (g : Good k r χ L) (Δ) : IsometricProjectionBound L Δ (scale2 19 R (finrank ℚ k)) := fun L₁ i => by
  obtain ⟨N, a, b⟩ := (o.projection_and_generator_bounds s f l ((o.additional_base_consequence_of_base k ι ι _).1 _ i.comap2 g.final_consequence_of_base)).1
  obtain ⟨m, c, d⟩ := o.avg _ _ L₁ χ N Δ (((o.base_consequence_proof _ _ _ L₁ L).2.2.1 i).2.2 χ g.right_base_of_compatible_forms) ((o.stability_properties_of_base _ _ _ L₁ L).1 i g.left_combined_of_linear_input)
    (hom_bot_eq_trivial_hom (L := L₁) (L' := L₁) ▸ b)
  have q := (s.2 _ l).2.2
  exact ⟨_, ((Nat.mul_le_mul_right N c).trans ((o.num.2.1 0 R N s.1).2.2 _ (by omega)).1).trans
    (o.num.1 1 18 19 R _ _ s.1 (by omega) (by omega) a), d⟩

omit s f in
theorem sum2 (g : Good k r χ L) (g' : Good k r χ L') (n : TorsionMatrixCompatibility L L') (n' : TorsionMatrixCompatibility L' L) : Good k r χ (L.sum2 L') :=
  let ⟨E, e⟩ := g.right_base_of_compatible_forms; let ⟨E', e'⟩ := g'.right_base_of_compatible_forms
  ⟨⟨_, (o.base_consequence_proof _ _ _ L L').2.2.2.2 χ E E' e e'⟩, (o.stability_properties_of_base _ _ _ L L').2.1 g.left_combined_of_linear_input n n' g'.left_combined_of_linear_input, o.left_auxiliary_condition_proof k ι κ _ _ g.final_consequence_of_base g'.final_consequence_of_base⟩

theorem sub_bound (l : 8 * card ι ≤ h) (g : Good k r χ L) : Sub L (scale2 20 R (finrank ℚ k)) := o.sub _ _ L _ fun L₁ i => by
  have q := (s.2 _ l).2.2
  have a := o.isometric_projection_bound s f (by rw [Fintype.card_sum]; omega) (o.sum2 g g g.left_combined_of_linear_input g.left_combined_of_linear_input) ⊤
  have b := (o.base_consequence_proof _ _ _ L L).2.2.2.1 L L₁ (o.base_consequence_proof _ _ _ L L).2.1 i
  exact (o.iso _ _ _ L L₁ R _ χ ⊤ s.1 (by omega) g.right_base_of_compatible_forms (((o.base_consequence_proof _ _ _ L₁ L).2.2.1 i).2.2 χ g.right_base_of_compatible_forms)
    fun L₂ c => a L₂ (((o.base_consequence_proof _ _ _ _ _).2.2.1 b).2.1 L₂ c)).mono (o.num.1 16 19 20 R _ _ s.1 (by omega) (by omega) le_rfl)

end PreliminaryHeightHypotheses

theorem uniform_bounds_of_preliminary (o : PreliminaryHeightHypotheses) : MainPairBoundStatement := by
  intro Γ ι κ _ _ _ _ _ L L' g R k r c χ l l' s f hc G G' n n'
  have q := (s.2 _ le_rfl).2.2
  have up : ∀ a < 59, scale2 a R (finrank ℚ k) ≤ scale2 60 R (finrank ℚ k) := fun a b =>
    o.num.1 a 0 60 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1
  have u := o.num.1 16 19 60 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  have e : 16 * g ≤ 32 * (g + 1) ^ 2 ∧ 8 * (card ι * card ι) ≤ 32 * (g + 1) ^ 2 := by
    have := Nat.mul_le_mul l l
    constructor <;> nlinarith
  have two := o.isometric_projection_bound s f (by rw [Fintype.card_sum]; omega) (o.sum2 G G' n n')
  have hSubBound : ∀ {μ : Type} [Fintype μ] [DecidableEq μ] {M : LatticeRepresentationData Γ μ}, Sub M (scale2 20 R (finrank ℚ k)) →
      Sub M (scale2 60 R (finrank ℚ k)) := fun p n H s =>
    let ⟨N, u, m, a, b, d⟩ := p n H s; ⟨N, u, m, a, b.trans (up _ (by omega)), d⟩
  have hOrd := (o.stability_properties_of_base _ _ _ L L).2.2 ι
  refine ⟨fun Δ => (o.ord _ _ L R _ χ Δ s.1 (by omega) G.right_base_of_compatible_forms (o.isometric_projection_bound s f (by omega) G Δ)).mono u,
    (o.projection_and_generator_bounds s f (by omega) G.final_consequence_of_base).2.mono (up _ (by omega)),
    fun Δ => (o.iso _ _ _ L L' R _ χ Δ s.1 (by omega) G.right_base_of_compatible_forms G'.right_base_of_compatible_forms (two Δ)).mono u,
    o.homLiftingFromSum _ _ _ L L' χ _ G.right_base_of_compatible_forms G'.right_base_of_compatible_forms (o.key _ _ _ _ _ ((two ⊤).mono (up _ (by omega)))),
    hSubBound (o.sub_bound s f (by omega) G), o.paired_common_condition_proof _ _ L χ _ G.right_base_of_compatible_forms (o.key _ _ _ _ _ ((o.isometric_projection_bound s f
      (by rw [Fintype.card_sum]; omega) (o.sum2 G G G.left_combined_of_linear_input G.left_combined_of_linear_input) ⊤).mono (up _ (by omega)))),
    o.commutant_bound_of_pow_sub _ _ L _ (hSubBound (o.sub_bound s f (by rw [Fintype.card_prod]; exact e.2)
      ⟨hOrd.2 χ G.right_base_of_compatible_forms, hOrd.1 G.left_combined_of_linear_input, (o.additional_base_consequence_of_base k ι ι _).2 G.final_consequence_of_base⟩)),
    o.tor _ _ _ c _ G.right_base_of_compatible_forms.choose_spec.1 (o.key _ _ _ _ _ fun L₁ i => ?_)⟩
  obtain ⟨N, a, b⟩ := (o.projection_and_generator_bounds s f (by rw [Fintype.card_sum]; omega)
    ((o.additional_base_consequence_of_base k _ _ _).1 L₁ i (o.left_auxiliary_condition_proof k ι ι _ _ G.final_consequence_of_base (o.right_auxiliary_of_conjugation k ι _ c hc G.final_consequence_of_base)))).1
  exact ⟨N, a.trans (up _ (by omega)), hom_bot_eq_trivial_hom (L := L₁) (L' := L₁) ▸ b⟩

end TorsionPoints2
