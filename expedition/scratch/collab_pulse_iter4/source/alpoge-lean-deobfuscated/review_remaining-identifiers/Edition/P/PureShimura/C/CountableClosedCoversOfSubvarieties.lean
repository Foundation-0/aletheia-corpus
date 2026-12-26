/- Reading edition
Shows under the model hypotheses that a subvariety covered by countably many closed sets
lies in one member and applies this to Lie domain geometry.
-/

import P.PureShimura.Z.ZilberPinkStructuralHypotheses
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2
open Matrix Complex MvPolynomial
open Siegel2 (NonzeroScalarProportional EventuallyOnPositiveMultiples HasTranscendenceDegreeAtMost partitionEntropy ex)
namespace PrimeFiltrationFamily
open Siegel2.F

theorem subset_member_of_countable_cover (p2 : BinaryPolynomial2) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (normExponent : ImportedModel X θ 𝒯)
    {𝒞 : Set (Set A)} (w : Siegel2.F.Subvariety2 X (coordForm θ) W) (c : 𝒞.Countable) (cl : ∀ Z ∈ 𝒞, Siegel2.F.Closed2 X (coordForm θ) Z)
    (s : W ⊆ ⋃₀ 𝒞) : ∃ Z ∈ 𝒞, W ⊆ Z := by
  by_contra ne
  have hWSubset5 : W ⊆ X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have : ∀ Z : 𝒞, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ z ∈ Z.1, eval (θ z) P = 0) ∧
      ∃ v ∈ W, eval (θ v) P ≠ 0 := fun Z => by
    obtain ⟨v, a, b⟩ := Set.not_subset.1 fun h => ne ⟨Z, Z.2, h⟩
    obtain ⟨T, hT, e⟩ := cl Z Z.2
    by_contra z
    refine b (e.symm.subset ⟨hWSubset5 a, fun f hf => by_contra fun h => ?_⟩)
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => (e.subset hu).2 _ hf, v, a, h⟩
  choose k P hP z v hWitness nz using this
  have := c.to_subtype
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 normExponent).1 W _ w (Set.countable_range fun q : 𝒞 × (κ →₀ ℕ) => (P q.1).coeff q.2)
  obtain ⟨Z, a, b⟩ := s hp
  exact nz ⟨Z, a⟩ ((l (hWitness ⟨Z, a⟩)).2 _ ⟨_, _, hP ⟨Z, a⟩, fun m => ⟨(_, m), rfl⟩, rfl⟩ (z _ p b))

theorem lie_domain_cover_of_algebraicity (p2 : BinaryPolynomial2) (lv : F.CanonicalHeights2) (energyBounds : F.SubvarietyBasicProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (alg : ThetaAlgebraicityFromTorsion) : G.SpecialClosureCountableCover := by
  classical
  intro D M κ _ θ 𝒯 m0 hAlgBound b
  have hAlgCondition := fun U y o => (alg D M κ θ 𝒯 m0 hAlgBound b U y o).1
  refine ⟨⟨by rintro _ ⟨U, y, o, rfl⟩; exact hAlgCondition U y o, fun W w => ?_⟩, fun W 𝒞 w => subset_member_of_countable_cover p2 b.model w⟩
  have hWSubset5 : W ⊆ D.X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨y₁, h₁⟩ := w.2.1
  have ex : ∃ m, ∃ U y, D.TorsionMatrixCompatibility U y ∧ W ⊆ orbitSet (D.level2 M) (D.subspaceSlice U y) ∧ D.hFinMod U y = m :=
    ⟨_, ⊤, y₁, ⟨hWSubset5 h₁, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩, fun v h => subset_arithmetic_saturation _ _ ⟨hWSubset5 h, L.mem_realSpan_top⟩, rfl⟩
  obtain ⟨U, y, o, s, e⟩ := Nat.find_spec ex
  refine ⟨_, ⟨⟨U, y, o, rfl⟩, s⟩, ?_⟩
  rintro _ ⟨⟨U', y', o', rfl⟩, s'⟩
  have : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (IntGL D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ D.level2 M, ∀ x ∈ D.subspaceSlice U y ∩ act2 γ '' D.subspaceSlice U' y', ∃ V ≤ U, D.TorsionMatrixCompatibility V x ∧
      D.subspaceSlice U y ∩ act2 γ '' D.subspaceSlice U' y' = D.subspaceSlice V x := fun γ h x hx => by
    obtain ⟨t1, t2, -⟩ := translateWitt lv map_arithmeticAction2 (((lv D M).1 γ).1 h).1 o'
    rw [t2] at hx ⊢
    refine ⟨_, inf_le_left, L.compatible_inf ((energyBounds D U y o).1 x hx.1).1 ((energyBounds D _ _ t1).1 x hx.2).1, ?_⟩
    rw [← lie_domain_eq_of_admissible hx.1.2, ← lie_domain_eq_of_admissible hx.2.2]
    exact Set.ext fun v => ⟨fun a => ⟨a.1.1, L.realSpan_inf.ge ⟨a.1.2, a.2.2⟩⟩,
      fun a => ⟨⟨a.1, (L.realSpan_inf.le a.2).1⟩, a.1, (L.realSpan_inf.le a.2).2⟩⟩
  obtain ⟨_, ⟨γ, ⟨h, x, hx⟩, rfl⟩, c⟩ := subset_member_of_countable_cover p2 b.model w ((Set.to_countable
    {γ ∈ D.level2 M | (D.subspaceSlice U y ∩ act2 γ '' D.subspaceSlice U' y').Nonempty}).image
      fun γ => orbitSet (D.level2 M) (D.subspaceSlice U y ∩ act2 γ '' D.subspaceSlice U' y')) (by
    rintro _ ⟨γ, ⟨h, x, hx⟩, rfl⟩
    obtain ⟨V, -, a, d⟩ := k γ h x hx
    simp only [d]; exact (hAlgCondition V x a).1) fun v hWitness => by
    obtain ⟨δ, a, x, hx, rfl⟩ := s hWitness
    obtain ⟨δ', a', x', hx', f⟩ := s' hWitness
    have m : x ∈ D.subspaceSlice U y ∩ act2 (δ⁻¹ * δ') '' D.subspaceSlice U' y' :=
      ⟨hx, x', hx', by rw [arithmeticAction_mul_apply, ← f, ← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply]⟩
    exact ⟨_, ⟨δ⁻¹ * δ', ⟨mul_mem (inv_mem a) a', x, m⟩, rfl⟩, δ, a, x, m, rfl⟩
  obtain ⟨V, le, a, d⟩ := k γ h x hx
  obtain ⟨hXCondition, em⟩ := (energyBounds D U y o).1 x hx.1
  simp only [d] at c
  have q := ((energyBounds D V x a).2.1 U hXCondition fun v h => ⟨h.1, lie_image_span_mono le h.2⟩).2
    (by rw [em, e]; exact Nat.find_min' ex ⟨V, x, a, c, rfl⟩)
  rw [lie_domain_eq_of_admissible hx.1.2, ← d] at q
  rintro _ ⟨δ, a, v, hWitness, rfl⟩
  obtain ⟨u, hu, rfl⟩ := (q.symm.subset hWitness).2
  exact ⟨δ * γ, mul_mem a h, u, hu, (arithmeticAction_mul_apply _ _ _).symm⟩
end PrimeFiltrationFamily

end PureShimura2
