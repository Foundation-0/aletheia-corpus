/- Reading edition
Shows closed sets are invariant under the lattice, builds descent data for a normal
finite-index subgroup, and transfers component bounds between commensurable lattices.
-/

import P.SpecialPoints.C.CoreStatementInterfaces
import P.SpecialPoints.O.OptimalityUnderFiniteIndexDescent
import P.PureShimura.A.ArithmeticSaturationUnderSubgroups
import P.AdditionalResults.I.IteratedExponentialTowerCalculus
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.LayeredIndex
open PureShimura2 Set GrowthBounds

@[reducible] def arithmeticMulAction (n : ℕ) : MulAction (IntGL n) (Vec2 n ℝ) where
  smul := act2
  one_smul := HasLocalProductExpansion.arithmeticAction_one_apply
  mul_smul := HasLocalProductExpansion.arithmeticAction_mul_apply
attribute [local instance] arithmeticMulAction
variable {D : Datum2} {Γ N : Subgroup (IntGL D.n)} {i R : ℕ}
theorem admissible_of_index (h : Index2 D.L D.y₀ Γ i) : IsArithmeticSubgroup D.L D.y₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (lv : F.CanonicalHeights2) (coordForm : HasLocalProductExpansion.AnalyticFrameCoordinates) (exists_bezout_on_zero_locus : HasBoundedEqualityExpansion)
include lv coordForm
theorem valClosure (h : Index2 D.L D.y₀ Γ i) : Closed2 D.L D.y₀ Γ = Siegel2.F.Closed2 D.X (HasLocalProductExpansion.adjugateTracePairing D Γ) :=
  funext fun W => propext (coordForm D Γ (fun γ g => HasLocalProductExpansion.mem_level_one_of_isAut lv (h.1 γ g)) W)
theorem inv2 (h : Index2 D.L D.y₀ Γ i) {V} (c : Closed2 D.L D.y₀ Γ V) : orbitSet Γ V ⊆ V := by
  rw [valClosure lv coordForm h] at c
  obtain ⟨T, t, rfl⟩ := c
  rintro _ ⟨γ, g, y, ⟨a, b⟩, rfl⟩
  exact ⟨(h.1 γ g).2.subset ⟨y, a, rfl⟩, fun f m => (t m).elim fun k z => (z.2.1 γ g y a).trans (mul_eq_zero_of_right _ (b f m))⟩
include exists_bezout_on_zero_locus
theorem height_bound_of_offdiag (h : Index2 D.L D.y₀ Γ i) : MonotoneClosedSetBounds (Closed2 D.L D.y₀ Γ) (CutOutInWeight2 D.L D.y₀ Γ) := by
  have hWeaken : ∀ {δ V}, CutOutInWeight2 D.L D.y₀ Γ δ V → Closed2 D.L D.y₀ Γ V := fun ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ => And.right, e⟩
  refine ⟨hWeaken, ?_, fun l ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ z => ⟨z.1.trans l, z.2⟩, e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := (exists_bezout_on_zero_locus D Γ (admissible_of_index h)).1.wf (range fun δ : ℕ => {J ∈ hermitianDomain2 D.L D.y₀ | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, IsForm2 D.L D.y₀ Γ k f},
    ∀ B, IsAdaptedFrame2 D.L D.y₀ J B → f B = 0}) (range_nonempty _) (by
      rintro _ ⟨δ, rfl⟩
      rw [← valClosure lv coordForm h]
      exact hWeaken (δ := δ) ⟨_, fun _ => And.right, rfl⟩)
  refine ⟨δ, _, fun _ => And.right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := t f b
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, b.2.imp fun _ z => ⟨z.1.trans (le_max_left _ _), z.2⟩⟩⟩) a).2 f
    ⟨b, k, le_max_right _ _, z⟩
theorem exists_descent_data_of_normal_subgroup (hProd5 : CutOutOrbitTransfer) (h : Index2 D.L D.y₀ N i) (h' : Index2 D.L D.y₀ Γ R) (l : N ≤ Γ) (n : ∀ γ ∈ D.level2 1, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) :
    ∃ T : Finset (IntGL D.n), T.card ≤ i ∧ DescentData Γ T (i ^ 2) (Closed2 D.L D.y₀ N) (Closed2 D.L D.y₀ Γ) (IsSpecialSet D.L D.y₀ N) (IsSpecialSet D.L D.y₀ Γ)
      (CutOutInWeight2 D.L D.y₀ N) (CutOutInWeight2 D.L D.y₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have le : Γ ≤ D.level2 1 := fun γ g => HasLocalProductExpansion.mem_level_one_of_isAut lv (h'.1 γ g)
  obtain ⟨⟨a, b, c, -⟩, s⟩ := exists_bezout_on_zero_locus D N (admissible_of_index h)
  rw [← valClosure lv coordForm h] at a b c
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, height_bound_of_offdiag lv coordForm exists_bezout_on_zero_locus h, height_bound_of_offdiag lv coordForm exists_bezout_on_zero_locus h', a, b, c, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun f m => (z f m).imp fun _ z => ⟨z.1, z.2.holo, z.2.wt, fun γ g => z.2.inv γ (l g), z.2.bdd⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => ?_, fun k => hProd5 D N Γ i _ _ h l le (fun γ g => n γ (le g)) k, inv2 lv coordForm h', HasLocalProductExpansion.special_iff_saturation_of_subgroup l, fun z => ⟨(s.2.1 _ z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => smul_eq_of_inv_mul_mem (inv2 lv coordForm h y) u⟩
  · choose! S s1 s2 using k
    refine ⟨⋃ V ∈ 𝒱, S V, fun f m => ?_, Set.ext fun J => ⟨fun a => ⟨((s2 V v).subset (a V v)).1, fun f m => ?_⟩,
      fun a W w => (s2 W w).superset ⟨a.1, fun f m => a.2 f (mem_biUnion w m)⟩⟩⟩ <;> obtain ⟨W, w, m⟩ := mem_iUnion₂.1 m
    exacts [s1 W w f m, ((s2 W w).subset (a W w)).2 f m]
  · obtain ⟨U, u1, hUProperty, rfl⟩ := z
    intro γ g
    obtain ⟨U', v1, v2⟩ := HasLocalProductExpansion.exists_sub_image_domain lv (le g) u1
    exact ⟨U', v1, v2 ▸ hUProperty.image _, (HasLocalProductExpansion.action_image_saturation_of_normal n (le g) _).trans (congrArg _ v2)⟩
end PureShimuraBounds2.B.LayeredIndex
namespace PureShimuraBounds2.B
open PureShimura2 GrowthBounds LayeredIndex

theorem transfer_from_equality_expansion (lv : F.CanonicalHeights2) (coordForm : HasLocalProductExpansion.AnalyticFrameCoordinates) : TransferFromEqualityExpansion := fun exists_bezout_on_zero_locus hProd5 D Λ Γ R C hHundredLeLam a b weightedMonomial h => by
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', hTSpec, hUpper⟩ := a.2
  obtain ⟨N, U, n1, hSupEqMax, sampleDegrees, hPeriod, hPeriodN⟩ := exists_subgroup_normalized_le_inf_coset_reps (H := D.level2 1) (fun γ g => t2 γ (HasLocalProductExpansion.isAut_unipotent_real lv g)) fun γ g => hUpper γ (HasLocalProductExpansion.isAut_unipotent_real lv g)
  have i : Index2 D.L D.y₀ N (R * R).factorial :=
    ⟨fun γ g => b.1 γ (n1 g), U, hPeriod.trans (Nat.factorial_le (Nat.mul_le_mul t1 hTSpec)), fun γ g => hPeriodN γ (HasLocalProductExpansion.mem_level_one_of_isAut lv g)⟩
  obtain ⟨P, -, p⟩ := exists_descent_data_of_normal_subgroup lv coordForm exists_bezout_on_zero_locus hProd5 i b n1 sampleDegrees
  obtain ⟨Q, hQSpec, q⟩ := exists_descent_data_of_normal_subgroup lv coordForm exists_bezout_on_zero_locus hProd5 i a hSupEqMax sampleDegrees
  let := arithmeticMulAction D.n
  refine (p.up (pow_pos (Nat.factorial_pos _) 2) (q.dropUnit h)).mono p.c' fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.pairSub (Nat.le_add_left _ _)).mul (Le.pairSub (Nat.le_add_left _ _))).factorial3
  exact le_E_one_of_Le (hHundredLeLam.mono (Nat.le_add_left _ _)) ((f.pow Le.discriminant_estimates_le_bound).mul ((Le.pow Le.discriminant_estimates_le_bound (Le.of_le2 hQSpec f)).mul ((Le.of_le2 hQSpec f).mul (Le.pairSub ((weightedMonomial
    (le_E_one_of_Le (hHundredLeLam.mono (Nat.le_add_left _ _)) ((f.pow Le.discriminant_estimates_le_bound).mul (Le.pairSub (Nat.le_add_right _ _))))).trans (Nat.le_add_right _ _))))))
end PureShimuraBounds2.B
