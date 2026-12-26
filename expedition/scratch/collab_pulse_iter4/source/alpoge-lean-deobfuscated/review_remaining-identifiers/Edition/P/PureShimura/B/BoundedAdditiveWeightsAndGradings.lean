/- Reading edition
Shows finite sets of complex numbers admit bounded integer weights preserving all additive
relations, and torus projections arise from effectively bounded spectral gradings.
-/

import P.PureShimura.G.GradingFromTorusProjection
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.S.SmallIntegerModelsOfAdditiveRelations
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.A
open Matrix Finset Polynomial PureShimura2.L Module NumberField H IntermediateField
variable {D : Datum2} {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ}
theorem exists_small_additive_weights (k : ℕ) : PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition k) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (K : ℕ) => ∀ S : Finset ℂ, S.card ≤ k → ∃ w : ℂ → ℤ, (∀ b, w b ∈ I K) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = c ↔ w a + w b = w c :=
  ⟨8 ^ 4 ^ k, PureShimuraBounds2.Params.exists_small_additive_encoding k⟩
theorem exists_bounded_grading_of_projection (wr : TorusFixesAndRegularElement) (D : Datum2) : PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition D) (PureShimuraBounds2.Y.affineLineGrading 2) PureShimuraBounds2.Y.Condition fun c => ∀ 𝔱 x π, isAdmissibleTorusPoint D 𝔱 x → HasIntegralGrading 𝔱 π → ∃ h E, RankOneEigenDecomposition D.L c h E ∧ E 0 = matrixCastHom ℂ π := by
  classical
  refine (exists_small_additive_weights (D.n + 1)).imp_of_const fun c hc 𝔱 x π mt ⟨p1, p2, hPiSpec⟩ => ?_
  obtain ⟨t, m, l⟩ := (wr D 𝔱 x mt).2
  have hAdVanishesOnT : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a u b v => (mt.2 b).1 v a u
  have s := ad_minpoly_separable_of_period (connectedComponentIn_subset _ _ mt.1.1) (commute_of_mem_realSpan mt.1.2.2 fun a u => hAdVanishesOnT a u _ m)
  have pc := congrArg (matrixCastHom ℂ) (hPiSpec _ m)
  have hAdAux := cast_ad_eq_ad_cast (L := D.L) ℂ (matrixCentralizer t)
  have hU := hAdVanishesOnT _ m
  generalize ad D.L ℚ (matrixCentralizer t) = A at s l pc hAdAux hU
  have h := (annihilates_of_separable s).mono (insert_erase_subset 0 _)
  have hExistsEigenvector : ∀ b ∈ (exists_finite_fiber_values A).erase 0, ∃ v ≠ 0, matrixCastHom ℂ A *ᵥ v = b • v := fun b u => exists_eigenvector_of_mem_roots (mem_of_mem_erase u)
  have c1 := pred_card_le_card_erase (s := exists_finite_fiber_values A) (a := 0)
  have c0 := (card_erase_le (a := 0)).trans (minpolyRoots_card_le (A := A))
  have n0 := notMem_erase 0 (exists_finite_fiber_values A)
  rw [← minpolyRoots_card_eq_of_separable s] at l
  generalize (exists_finite_fiber_values A).erase 0 = T at h hExistsEigenvector c1 c0 n0
  obtain ⟨w, hWSpec, hw⟩ := hc (insert 0 T) ((card_insert_le _ _).trans (by omega))
  have z0 := mem_insert_self 0 T
  have hWZero : w 0 = 0 := by simpa using (hw 0 z0 0 z0 0 z0).1 (add_zero _)
  have wi : ∀ a ∈ insert 0 T, ∀ b ∈ insert 0 T, w a = w b → a = b := fun a u b v e => by
    simpa using (hw a u 0 z0 b v).2 (by rw [hWZero, add_zero, e])
  have le : ∀ b, matrixCastHom ℂ A * prob (insert 0 T) A b = b • prob _ A b := fun b => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, h.norm_charpoly_root_le, smul_mulVec])
  have R : upperThreshold (matrixCastHom ℂ A) (insert 0 T) id (prob (insert 0 T) A) := ⟨fun _ _ => id, h.one2, le, fun b => by
    have := ((commute_X (Lagrange.basis (insert 0 T) id b)).map (aeval (matrixCastHom ℂ A))).eq
    rw [aeval_X] at this
    exact this.symm.trans (le b)⟩
  let V : M D.n ℚ → ℂ → Submodule ℂ (Fin D.n → ℂ) := fun g b => LinearMap.eqLocus (toLin' (matrixCastHom ℂ g)) (b • LinearMap.id)
  have hMemIffEigenvector : ∀ g b v, v ∈ V g b ↔ matrixCastHom ℂ g *ᵥ v = b • v := fun _ _ _ => Iff.rfl
  have tt : ∑ b ∈ insert 0 T, finrank ℂ (V A b) = D.n := Nat.cast_injective (R := ℂ) (by
    have := congrArg trace h.one2
    rw [trace_sum, trace_one, Fintype.card_fin] at this
    rw [← this, Nat.cast_sum]
    exact sum_congr rfl fun b m => (LinearMap.IsProj.trace ⟨h.norm_charpoly_root_le b, fun v => projector_mulVec_eigenvector m⟩).symm.trans (trace_toLin'_eq _))
  have r1 : ∀ b ∈ T, 1 ≤ finrank ℂ (V A b) := fun b m =>
    let ⟨v, v0, e⟩ := hExistsEigenvector b m; finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, e⟩, fun z => v0 (congrArg Subtype.val z)⟩
  have s1 := sum_le_sum r1
  have u1 : finrank ℚ 𝔱 ≤ finrank ℂ ↥(V A 0 ⊓ V π 1) := finrank_le_of_map fun a m => ⟨(hMemIffEigenvector _ _ _).2 (by
    rw [cast_mulVec_cast2, hU a m, zero_smul]; exact funext fun _ => map_zero _), (hMemIffEigenvector _ _ _).2 (by rw [cast_mulVec_cast2, p2 a m, one_smul])⟩
  have hFinrankInfLeLeft := Submodule.finrank_mono (inf_le_left (a := V A 0) (b := V π 1))
  have c2 := card_eq_sum_ones T
  rw [sum_insert n0] at tt
  have e0 : prob (insert 0 T) A 0 = matrixCastHom ℂ π := by
    have := Submodule.eq_of_le_of_finrank_le (inf_le_left (a := V A 0) (b := V π 1)) (by omega)
    rw [map_mul, map_mul] at pc
    refine Eq.trans (mulVec_injective (funext fun v => ?_)) ((R.mul_eq_smul_one_of_reverse pc 0).trans (mulVec_injective (funext fun v => ?_)))
    · rw [← mulVec_mulVec, (hMemIffEigenvector _ _ _).1 (this.ge (h.norm_charpoly_root_le 0 v)).2, one_smul]
    · rw [← mulVec_mulVec, projector_mulVec_eigenvector z0 (by rw [mulVec_mulVec, ← map_mul, show A * π = 0 from mulVec_injective (funext fun z => by
        rw [← mulVec_mulVec, hU _ (p1 z),  zero_mulVec]), map_zero, zero_mulVec, zero_smul])]
  obtain ⟨δ, d1⟩ : ∃ δ, ∀ b ∈ insert 0 T, δ * prob (insert 0 T) A b = (w b : ℂ) • prob (insert 0 T) A b :=
    ⟨∑ b ∈ insert 0 T, (w b : ℂ) • prob _ A b, fun b u => by
      rw [sum_mul, sum_eq_single_of_mem b u fun a _ z => by rw [smul_mul_assoc, R.proj_mul_eq_zero_of_ne z, smul_zero], smul_mul_assoc, R.mul_self]⟩
  have d2 := R.mul_eq_smul_one_of_reverse (κ := δ) (R.ext fun b u => by rw [mul_assoc, mul_assoc, le, d1 b u, mul_smul_comm, mul_smul_comm, le, d1 b u, smul_comm])
  have d3 : ∀ b ∈ insert 0 T, ∀ v, matrixCastHom ℂ A *ᵥ v = b • v → δ *ᵥ v = (w b : ℂ) • v := fun b u v e => by
    rw [← projector_mulVec_eigenvector u e, mulVec_mulVec, d1 b u, smul_mulVec]
  obtain ⟨y, rfl⟩ := exists_ad_of_derivation D.mem (δ := δ) (h.ext (f := adLinear D.L ℂ ∘ₗ toLin' δ)
    (f' := (LinearMap.mulLeft ℂ δ - LinearMap.mulRight ℂ δ) ∘ₗ adLinear D.L ℂ) fun a ha u hUMem => mulVec_injective (funext (h.ext
      (f := toLin' (ad D.L ℂ (δ *ᵥ u))) (f' := toLin' (δ * ad D.L ℂ u - ad D.L ℂ u * δ)) fun b hb v ev => by
        have e : matrixCastHom ℂ A *ᵥ ad D.L ℂ u *ᵥ v = (a + b) • ad D.L ℂ u *ᵥ v := by
          rw [hAdAux] at hUMem ev ⊢
          rw [base_scale_input, hUMem, ev, ad_smul, smul_mulVec, mulVec_smul, add_smul]
        rw [toLin'_apply, toLin'_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, d3 a ha u hUMem, d3 b hb v ev, ad_smul, smul_mulVec,
          mulVec_smul]
        by_cases z : ad D.L ℂ u *ᵥ v = 0
        · simp [z]
        · rw [d3 _ (h.mem_hom_iff_intertwines e z) _ e, ← (hw a ha b hb _ (h.mem_hom_iff_intertwines e z)).1 rfl, Int.cast_add, add_smul, add_sub_cancel_right])))
  have fb : ∀ b ∈ insert 0 T, ∑ a ∈ insert 0 T with w a = w b, prob (insert 0 T) A a = prob _ A b := fun b u =>
    sum_eq_single_of_mem b (mem_filter.2 ⟨u, rfl⟩) fun a v z => absurd (wi a (mem_filter.1 v).1 b u (mem_filter.1 v).2) z
  have hAtZeroEq := (fb 0 z0).trans e0
  rw [hWZero] at hAtZeroEq
  refine ⟨y, fun i => ∑ a ∈ insert 0 T with w a = i, prob (insert 0 T) A a, ⟨⟨Int.cast_injective,
    (sum_fiberwise_of_maps_to (fun b _ => hWSpec b) _).trans h.one2, fun i => ?_, fun i => ?_⟩, fun i z => ?_, fun a => ?_⟩, hAtZeroEq⟩
  · rw [mul_sum, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ d1 a (mem_filter.1 v).1
  · rw [sum_mul, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ (d2 a).symm.trans (d1 a (mem_filter.1 v).1)
  · by_cases o : ∃ b ∈ insert 0 T, w b = i
    swap
    · rw [filter_false_of_mem fun b u e => o ⟨b, u, e⟩]
      simp
    obtain ⟨b, u, rfl⟩ := o
    have m := (mem_insert.1 u).resolve_left fun e => z (e ▸ hWZero)
    obtain ⟨v, -, k⟩ := finrank_eq_one_iff'.1 ((sum_eq_sum_iff_of_le r1).1 (by omega) b m).symm
    choose r hr using fun a => k ⟨_, h.norm_charpoly_root_le b (Pi.single a 1)⟩
    have : ∀ a a', prob (insert 0 T) A b a a' = r a' * v.1 a := fun a a' => by simpa using (congrFun (congrArg Subtype.val (hr a')) a).symm
    intro a a' b b'
    rw [fb _ u, this, this, this, this]
    ring
  · rw [hAtZeroEq, show (matrixCastHom ℂ π)ᵀ a = algebraMap ℚ ℂ ∘ (π *ᵥ Pi.single a 1) by rw [mulVec_single_one]; rfl, ← cast_ad_eq_ad_cast, ← map_mul,
      show _ * π = 0 from mulVec_injective (funext fun z => by rw [← mulVec_mulVec, hAdVanishesOnT _ (p1 _) _ (p1 z), zero_mulVec]), map_zero]
end PureShimura2.LatticeModel.A
