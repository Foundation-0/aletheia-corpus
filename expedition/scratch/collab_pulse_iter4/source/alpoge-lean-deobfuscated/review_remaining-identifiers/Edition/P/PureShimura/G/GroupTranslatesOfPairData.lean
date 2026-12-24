/- Reading edition
Extends the core structure with automorphism inputs and shows that conjugating pair data
by a group element yields new pair data whose base is the conjugated base.
-/

import P.PureShimura.G.GroupMembershipUnderFrobeniusTwists
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.F.FrameMatrixTranslationStability
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits IsLocalRing MvPowerSeries
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over)
open Transfer4 (queryKey)
open FiniteGrowthAlgebra.ChevalleyLocal (G_map)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L M N N' d : ℕ} {r : IsRegularCoweight e.toLoc} {𝔞 : firstCoordsSubmodule r N}
  {P P' Q Q' : CoordinateFamily e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : SquareMatrix e.s.N A}
theorem structure_with_automorphisms (k : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) KeyAssumptions) (aut : FiniteGrowthAlgebra.automorphismDecompStatement) : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) IntegralDescent := PureShimura2.LatticeModel.X.LevelledUniform.up ( (k.conj2 ((lift_from_index_family aut).conj2 (lift_from_index_family FiniteGrowthAlgebra.chevalley_relations_holds))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := withinBounds_of_map (e := e) κ.output l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.hRelation3 κ.hasFrobenius).eq_zero_of_zsmul_eq_zero
  have w := u _ o
  have w' := u ℂ (withinBounds_of_map κ.output l j fun _ => trivial)
  rw [(v _ ⊤ (withinBounds_of_map κ.output l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (withinBounds_of_map κ.output l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (isLatticeAutomorphism_one (Λ := ⊤)).1
  have q : ∀ {δ : SquareMatrix e.s.N ℤ} {k k₀ : SquareMatrix e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (map_ringHom2 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, G_map j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (G_map j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact smul_left_cancel_of_isRegular (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀)
namespace KeyAssumptions
variable (κ : KeyAssumptions e)
include κ
variable (congruent_to_one_in_group : CongruentToOneInGroup e)
include congruent_to_one_in_group
end KeyAssumptions
theorem exists_conjugate_pair_data (κ : KeyAssumptions e) (formRelation_main_properties : holdsAt (rfl : FormalNeighborRelationAxioms = LevelledUniform (degree18 := _) (Sₜ := _) _) e) (s : 𝔞.HasLocalProductExpansion P Q) {g} (u : g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) :
    ∃ 𝔟 : firstCoordsSubmodule r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.HasLocalProductExpansion (P.survives g) (Q.survives g) := by
  have w : ∀ h G, e.LocalCompatibility2 ⊤ 𝔞.b h G → e.LocalCompatibility2 ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (twistedPower_conj κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, Frame2 P h 𝔞.b → Frame2 (P.survives g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (formRelation_main_properties.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (twistedPower_conj κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, hPComp, hQComp, z, k, z', k', hZSpec, hOtherZSpec, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', survives3 t g, survives3 t' g, g1, g2, hPComp, hQComp, z, k, z', k', hZSpec, hOtherZSpec, ⟨T.1, thetaData_act T.2 g⟩,
    ⟨T'.1, (twistedPower_conj κ u N).symm ▸ thetaData_act T'.2 g⟩, l⟩
end PureShimura2.LatticeModel.X
