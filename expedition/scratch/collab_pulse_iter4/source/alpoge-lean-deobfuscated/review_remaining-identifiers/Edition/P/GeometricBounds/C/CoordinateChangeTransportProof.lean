/- Reading edition
Proves that rescaling curve coefficients scales roots and preserves separability, and
transports presentations along basis-changing algebra equivalences, establishing the
coordinate change transport step.
-/

import P.GeometricBounds.P.PresentationStepStatements

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
open Genus2 (SaturatedFiltration IsMonicPole)
open LaurentBasics (IsPlaneModel2 shift)

private theorem value_smul (p : ℕ → ℂ) (c : ℂ) (y : ℂ⸨X⸩) : nonpositiveCoeffPairing p (c • y) = c * nonpositiveCoeffPairing p y := by
  simp only [nonpositiveCoeffPairing, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc, mul_finsum]

private theorem nat_degree_family {k d : ℕ} (hk : 0 < k) (v : WeightedPlaneAndMonicCoefficients k d) (T : ℂ) : (v.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : BelowDiagonalPairs k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree < k := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.2)
  have hF : v.F T = X ^ k + (-C (T ^ (k + 1)) + ∑ p : BelowDiagonalPairs k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    simp only [WeightedPlaneAndMonicCoefficients.F]
    ring
  rw [hF, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

private theorem scaled_family_eq_scale_roots2 {k d : ℕ} (κ : ℂ) (v : WeightedPlaneAndMonicCoefficients k d) (T : ℂ) (hk : 0 < k) :
    (v.scale_transfer_props κ).F (κ ^ k * T) = (v.F T).scaleRoots (κ ^ (k + 1)) := by
  ext n
  rw [coeff_scaleRoots, nat_degree_family hk]
  simp only [WeightedPlaneAndMonicCoefficients.F, WeightedPlaneAndMonicCoefficients.scale_transfer_props, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, coeff_C,
    add_mul, sub_mul, Finset.sum_mul]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Finset.sum_congr rfl fun p _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, Nat.sub_zero]
    ring
  · simp
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.2.le
    obtain ⟨e', hEAdd⟩ := Nat.exists_eq_add_of_le p.1.2.2.le
    have hsub : k - p.1.2 = e' := by omega
    have hMulEq : (k + 1) * e' = e + k * p.1.1 := by nlinarith
    rw [h, hsub, Nat.sub_eq_of_eq_add' he, ← pow_mul, hMulEq]
    ring
  · simp

private theorem scale_roots_separable_iff {p : ℂ[X]} {c : ℂ} (hc : c ≠ 0) :
    (p.scaleRoots c).Separable ↔ p.Separable := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_scaleRoots]
  · rw [← nodup_roots_iff_of_splits hp (IsAlgClosed.splits p),
      ← nodup_roots_iff_of_splits (scaleRoots_ne_zero hp c) (IsAlgClosed.splits _), roots_scaleRoots p hc.isUnit,
      Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hc)]

private theorem scaled_pair_mem_curve_iff {k d : ℕ} {κ : ℂ} (hκ : κ ≠ 0) (hk : 0 < k) (v : WeightedPlaneAndMonicCoefficients k d) (z : ℂ × ℂ) :
    (κ ^ k * z.1, κ ^ (k + 1) * z.2) ∈ (v.scale_transfer_props κ).separableRootLocus univ ↔ z ∈ v.separableRootLocus univ := by
  have hk₂ := pow_ne_zero (k + 1) hκ
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [mem_univ, true_and]
  rw [scaled_family_eq_scale_roots2 κ v _ hk, scale_roots_separable_iff hk₂, IsRoot.def, IsRoot.def, scaleRoots_eval_mul,
    mul_eq_zero_iff_left (pow_ne_zero _ hk₂)]

private theorem coe_smul_subalgebra {A : Subalgebra ℂ ℂ⸨X⸩} (c : ℂ) (y : A) : ((c • y : A) : ℂ⸨X⸩) = c • (y : ℂ⸨X⸩) := by
  have h : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, h, HahnSeries.C_mul_eq_smul]

private def ringEquivOfBasisChange {g : ℕ} {C C' : SaturatedFiltration ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.EquivariantBasisChanges C' μ Φ) :
    C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

private theorem ringEquivOfBasisChange_coe {g : ℕ} {C C' : SaturatedFiltration ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.EquivariantBasisChanges C' μ Φ)
    (y : C.ring) : (ringEquivOfBasisChange h y : ℂ⸨X⸩) = Φ y := rfl

theorem scaling_compatibility_of_field_inputs : WittFrameStatement := by
  intro e k d n κ u hk
  have hκ : (κ : ℂ) ≠ 0 := κ.ne_zero
  have hScaleRel := e.selection5 k d κ u.1 hκ hk
  have hScaleInj : Function.Injective fun x : ℂ => (κ : ℂ) ^ k * x := mul_right_injective₀ (pow_ne_zero k hκ)
  have hScaleSuccInj : Function.Injective fun x : ℂ => (κ : ℂ) ^ (k + 1) * x :=
    mul_right_injective₀ (pow_ne_zero (k + 1) hκ)
  have hScaledSnd : (u.scale_transfer_props κ).2 = Prod.map (fun x : ℂ => (κ : ℂ) ^ k * x) (fun x : ℂ => (κ : ℂ) ^ (k + 1) * x) ∘ u.2 :=
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change (u.1.scale_transfer_props κ).MatchedGenerated ∧ _ ↔ u.1.MatchedGenerated ∧ _
    rw [hScaleRel.2.1, hScaledSnd, (Function.Injective.prodMap hScaleInj hScaleSuccInj).of_comp_iff]
  · change (u.1.scale_transfer_props κ).Good ∧ _ ↔ u.1.Good ∧ _
    exact and_congr (and_congr hScaleRel.2.1 hScaleRel.1)
      (and_congr (forall_congr' fun i => scaled_pair_mem_curve_iff hκ hk u.1 (u.2 i)) (hScaleInj.of_comp_iff fun i => (u.2 i).1))
  · intro g M M' Φ a a' b b' hg hM hM' hiso
    have hg' : 2 * g ≤ k + 1 := hg.trans k.le_succ
    have hCoords2 := e.coordinateData3 g ℂ M.toSaturatedFiltration hM.1
    have hCoordsPrime := e.coordinateData3 g ℂ M'.toSaturatedFiltration hM'.1
    have hPointIso := fun i => ((e.points ℂ g M.toSaturatedFiltration hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 M'.toSaturatedFiltration _ Φ hM'.1 hiso.1
    have huniq : ∀ i p', IsPoint2 M'.toSaturatedFiltration p' → (∀ j, M.val i j = nonpositiveCoeffPairing p' (Φ (M.f j))) → p' = M'.val i :=
      fun i p' hp' h => (hPointIso i).1.unique ⟨hp', h⟩ ⟨hM'.2 i, hiso.2 i⟩
    have hValPreserved : ∀ i, ∀ y ∈ M.ring, nonpositiveCoeffPairing (M.val i) y = nonpositiveCoeffPairing (M'.val i) (Φ y) :=
      fun i => (hPointIso i).2 _ (hM'.2 i) (hiso.2 i)
    have E := (ringEquivOfBasisChange hiso.1).toRingEquiv
    refine ⟨⟨fun h => ⟨?_, fun i j hij => h.2 (funext fun l => by rw [hiso.2 i l, hiso.2 j l, hij])⟩,
      fun h => ⟨?_, fun i j hij => h.2 (huniq i (M'.val j) (hM'.2 j) fun l => by rw [hij]; exact hiso.2 j l).symm⟩⟩,
      fun elem direction2 hu => ⟨fun φ f hφ hf => ?_, fun i => ?_⟩⟩
    · have := h.1
      exact .of_equiv E
    · have := h.1
      exact .of_equiv E.symm
    · have hPhiProp : IsMonicPole k φ.1 := ((hCoords2.2.2.2.1 k hg φ.1).2 ⟨a, hφ⟩).2
      have hfm : IsMonicPole (k + 1) f.1 := ((hCoords2.2.2.2.1 (k + 1) hg' f.1).2 ⟨a', hf⟩).2
      have hb := ((hCoordsPrime.2.2.2.1 k hg _).2 ⟨b, rfl⟩).1
      have hb' := ((hCoordsPrime.2.2.2.1 (k + 1) hg' _).2 ⟨b', rfl⟩).1
      refine hScaleRel.2.2 _ _ (ringEquivOfBasisChange hiso.1) φ f ⟨_, hb⟩ ⟨_, hb'⟩ hPhiProp hfm (Subtype.ext ?_) (Subtype.ext ?_)
        (hu.1 _ _ rfl rfl)
      · rw [ringEquivOfBasisChange_coe, hφ, elem, coe_smul_subalgebra]
      · rw [ringEquivOfBasisChange_coe, hf, direction2, coe_smul_subalgebra]
    · have ha := ((hCoords2.2.2.2.1 k hg _).2 ⟨a, rfl⟩).1
      have ha' := ((hCoords2.2.2.2.1 (k + 1) hg' _).2 ⟨a', rfl⟩).1
      change ((κ : ℂ) ^ k * (u.2 i).1, (κ : ℂ) ^ (k + 1) * (u.2 i).2) = _
      rw [hValPreserved i _ ha, hValPreserved i _ ha', elem, direction2, value_smul, value_smul, hu.2 i]

end ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
