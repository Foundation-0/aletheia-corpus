/- Reading edition
Combines the extension criterion, controlled residue estimates, lifting results, and
auxiliary valuation hypotheses to establish the stated uniform points condition.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.A.AdaptedBasesAndValuationBounds
set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ValuationBoundAssembly.C
open IntermediateField Set
open UniformBounds2 (TranscendenceBasisWithDualDerivations HasLogJacobianValuationBound AdaptedHeightBound IsDiscreteValuationRingOver IsValuationUniformizer ht one_le_height7 valuation_le_inv_height height_pos)
open UniformPoints2.C (weightedSections GenericMultiplicityOne residueImage2 hMeasB)
open DerivationHeights.Frame2.J (map_log_jacobian_det)
open Fintype (card)
open scoped Classical

theorem uniform_condition_of_residue_bounds (hZeroWeightWitness : UniformPoints2.C.ZeroWeightValuationWitness) (controlled_residue_of_log_bounds : UniformPoints2.C.ResidueSectionRestriction) (ext : UniformPoints2.C.ResiduePowerLifting) (hResidueBasisDegree : UniformPoints2.C.BoundedResidueBasisDegree) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hJacobianOrBasis2 : UniformBounds2.jacobianBoundOrAdaptedBasis) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hLocalJacobianBound2 : UniformBounds2.localJacobianBoundProperties) : UniformPoints2.C.ScaledBasisOfLowerDimensionBound := by
  intro d B hp k K _ _ _ _ fg σ _ _ z D hCoordForm _ Θ b w hBaseSpec hWeightSpec cs hCoeffNe kl tb
  obtain ⟨μ, hMuBounds, μ1, μ2, hMuSpec⟩ : ∃ μ : ValuationSubring K → ℕ, (∀ O, (∀ o, b o ∈ O) → 0 < μ O ∧ μ O ≤ w) ∧ (∀ O, ¬ (∀ o, b o ∈ O) → μ O = 0) ∧
      (∀ O, (∀ o, b o ∈ O) → HasLogJacobianValuationBound D O 1 Θ 1 → μ O = 1) ∧ ∀ O, (∀ o, b o ∈ O) → ¬ HasLogJacobianValuationBound D O 1 Θ 1 → μ O = w :=
    ⟨fun O => if ∀ o, b o ∈ O then if HasLogJacobianValuationBound D O 1 Θ 1 then 1 else w else 0, fun O q => by simp only [if_pos q]; split_ifs <;> omega, fun O q => if_neg q,
      fun O q q' => (if_pos q).trans (if_pos q'), fun O q q' => (if_pos q).trans (if_neg q')⟩
  have hMuSupport : GenericMultiplicityOne k μ := ⟨insert Θ (Finset.univ.image b ∪ Finset.univ.image z), fun O _ h => μ2 O (fun o => h _ (by simp)) ⟨z, fun i => h _ (by simp), by
    rw [jacobian_eq_one_of_dual hCoordForm, map_one, one_pow, one_mul]
    exact (O.valuation_le_one_iff _).2 (h _ (by simp))⟩⟩
  have gb : ∀ o, b o * Θ ^ w ∈ weightedSections D μ w := fun o => (((weighted_section_properties k K fg σ z D hCoordForm).1 μ w).1 _).2 fun O hPlace12 π un => by
    by_cases q : ∀ o, b o ∈ O
    · by_cases q' : HasLogJacobianValuationBound D O 1 Θ 1
      · have := (q'.pow w).smul (g' := b o) (γ' := 1) (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (q o))
        rw [mul_one] at this
        exact bound_of_le_uniformizer_exponent un (r := 0) (by rwa [pow_zero, mul_one]) (Nat.zero_le _)
      · rw [hMuSpec O q q']
        exact kl o O hPlace12 π un
    · rw [μ1 O q, ceilDiv_zero]
      exact bound_of_le_uniformizer_exponent un (kl o O hPlace12 π un) (Nat.sub_le _ _)
  obtain ⟨i₀⟩ : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have hDenomNe : b none ≠ 0 := (div_ne_zero_iff.1 (tb.1.ne_zero i₀)).2
  choose T T1 hPlaceData3 using exists_finite_residue_generators σ hAdaptedBasisProps fg
  obtain ⟨O, u, i, A, m, t₀, m0, hmBound, nb, hSelectionBound, hμ, hMatrixSpec, hSelectionSpec⟩ := hZeroWeightWitness k K fg σ z D hCoordForm (Option σ) b μ w w (card σ + 1) T hMuSupport (fun O => by
      by_cases q : ∀ o, b o ∈ O
      · rw [if_pos q]; exact hMuBounds O q
      · rw [if_neg q]; exact μ1 O q) ⟨hBaseSpec, _, b none * Θ ^ w, tb, mul_ne_zero hDenomNe (pow_ne_zero _ hCoeffNe), by
      rintro _ (rfl | ⟨i, rfl⟩)
      · rw [mul_one]; exact gb none
      · rw [mul_right_comm, mul_div_cancel₀ _ hDenomNe]; exact gb (some i)⟩ (by_contra fun q => tb.1.transcendental i₀ (mem_algebraicClosure_iff.1 (div_mem
        (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨some i₀, x⟩)) (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨none, x⟩))))) T1
  have ⟨hAdapted23, un, ⟨hMemA12, E, hDualBasisE, _⟩, hGenerated14, _⟩ := nb
  obtain ⟨hBaseAux, ch⟩ := height_conductor_bound_change_of_basis hDualDerivations hCoordForm hDualBasisE
  obtain ⟨hPlace12, huMem, -, -, -, q⟩ := hAdaptedBasisProps k K fg σ O u i hAdapted23
  obtain ⟨S, _, _, φ, sj, lo, hPhiSpec, top⟩ := hPlaceData3 O u i hAdapted23
  obtain ⟨residueData, hResidueSpec⟩ := q S φ (fun j => φ ⟨u j, huMem j⟩) sj lo hPhiSpec fun j => ⟨huMem j, rfl⟩
  obtain ⟨Δ, hDeltaSupport, -⟩ := (hDualDerivations k S residueData _ _ hResidueSpec).1
  obtain ⟨t, gt, v1⟩ : ∃ t, AdaptedHeightBound E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ (card σ + 1)) t ∧ O.valuation (u i ^ m * t) = 1 :=
    ⟨t₀ / map_log_jacobian_det D u ^ m, fun U d π p => by rw [div_mul_eq_mul_div]; exact (ch U _ _ _).1 (hMatrixSpec U d π p), by
      rw [← mul_div_assoc, mul_comm, map_div₀, hSelectionSpec, map_pow, div_self (pow_pos (valuation_pos_of_ne_zero hBaseAux) m).ne']⟩
  have hInvHeightLeOne : ∀ U, (ht (Subtype.val : A → K) U)⁻¹ ≤ 1 := fun U => inv_le_one_of_one_le₀ (one_le_height7 _ U)
  have ga : ∀ o : Option A, AdaptedHeightBound E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    rw [mul_assoc]
    refine (gt U d π p).smul ((mul_le_mul' (show _ ≤ ht (Subtype.val : A → K) U from ?_) (pow_le_pow_right_of_le_one' (hInvHeightLeOne U) (show 2 ≤ card σ + 1 by omega))).trans_eq ?_)
    · cases o with
      | none => exact (map_one U.valuation).trans_le (one_le_height7 _ U)
      | some a => exact valuation_le_inv_height (Subtype.val : A → K) U a
    · rw [pow_two, mul_inv_cancel_left₀ (height_pos _ U).ne']
  choose r1 r2 hDegBound48 using fun o => controlled_residue_of_log_bounds k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo hPhiSpec hDualBasisE hAdapted23 un (fun j => ⟨huMem j, rfl⟩) hDeltaSupport A μ _ m m0 nb hMuSupport hμ (ga o)
  obtain ⟨ν, hNuZero, hNuOne, hNuSucc⟩ : ∃ ν : ValuationSubring K → ℕ, ν O = 0 ∧ (∀ U, μ U = 1 → ν U = 1) ∧ ∀ U ≠ O, μ U ≠ 1 → ν U = m + 1 :=
    ⟨fun U => if μ U = 1 then 1 else if U = O then 0 else m + 1, (if_neg (by omega)).trans (if_pos rfl), fun U q => if_pos q, fun U q q' => (if_neg q').trans (if_neg q)⟩
  have hNuPos3 : ∀ U ≠ O, 0 < ν U := fun U q => (em (μ U = 1)).elim (fun x => (hNuOne U x).ge) fun x => (hNuSucc U q x).symm ▸ m.succ_pos
  have rr := fun m g => (((weighted_section_properties k K fg σ u E hDualBasisE).1 ν m).1 g)
  obtain ⟨c1, c2, hMSpec, -⟩ := ceil_div_identities_and_sub_lt m0
  obtain ⟨succWitness, -, hSuccSpec, -⟩ := ceil_div_identities_and_sub_lt m.succ_pos
  have hControl : ∀ o : Option A, AdaptedHeightBound E ν m (fun _ => 1) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    have := (ga o U d π p).mono (hInvHeightLeOne U)
    by_cases x : μ U = 1
    · rwa [hNuOne U x, ← x]
    · rcases eq_or_ne U O with rfl | y
      · rwa [hNuZero, ← hmBound]
      · rw [hNuSucc U y x, c2, ← hMSpec]
        exact (r1 o U y d).1 π p
  have g1 : AdaptedHeightBound E ν (m + 1) (fun _ => 1) (t * (u i)⁻¹) := fun U d π p => by
    rcases eq_or_ne U O with rfl | y
    · refine ⟨u, huMem, ?_⟩
      rw [hNuZero, ceilDiv_zero, Nat.sub_zero, jacobian_eq_one_of_dual hDualBasisE, map_one, one_pow, mul_one, map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (un.2.2 π p.2.1) _)).trans_eq (Eq.trans ?_ v1)
      rw [← map_pow, ← map_mul, pow_succ', mul_assoc, inv_mul_cancel_left₀ un.1, mul_comm]
    have l : m - m ⌈/⌉ μ U ≤ m + 1 - (m + 1) ⌈/⌉ ν U ∧ m - m ⌈/⌉ ν U ≤ m + 1 - (m + 1) ⌈/⌉ ν U := by
      by_cases x : μ U = 1
      · rw [hNuOne U x, x, c1, Nat.sub_self]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · rw [hNuSucc U y x, hSuccSpec]
        exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
    by_cases x : ∀ a ∈ A, a ∈ U
    · have := (hControl none U d π p).mul ((r1 none U y d).2 x)
      rw [mul_one, mul_right_comm, Option.elim_none, one_mul] at this
      exact bound_of_le_uniformizer_exponent p this l.2
    · exact bound_of_le_uniformizer_exponent p (height_conductor_bound_succ_mul_inv hDualDerivations hJacobianOrBasis2 hAdaptedBasisProps hDualBasisE hMemA12 i d p x (gt U d π p)) l.1
  obtain ⟨β, eβ⟩ : ∃ β : Option A → S, ∀ o, β o = φ ⟨_, r2 o⟩ := ⟨_, fun _ => rfl⟩
  have hBetaNoneNe : β none ≠ 0 := (eβ none).trans_ne ((map_ne_zero_iff_valuation_eq_one lo _).2 ((congrArg (fun x => O.valuation (u i ^ m * x)) (one_mul t)).trans v1))
  have hBetaMem : ∀ o, β o ∈ residueImage2 φ (u i) E ν m := fun o => ⟨_, ⟨_, (rr _ _).2 (hControl o), rfl⟩, (eβ o).symm⟩
  have hBetaNoneMemSucc : β none ∈ residueImage2 φ (u i) E ν (m + 1) := ⟨_, ⟨_, (rr _ _).2 g1, by
    have := un.1
    change u i ^ (m + 1) * (t * (u i)⁻¹) = u i ^ m * (1 * t)
    field_simp
    ring⟩, (eβ none).symm⟩
  have hBetaSpec : ∀ o, UniformBounds2.UniformLevelControl Δ m (β o) := fun o => (eβ o).symm ▸ hDegBound48 o
  have gen : ∀ X : Set S, range β ⊆ X → adjoin k {a | ∃ g ∈ X, ∃ g' ∈ X, a = g / g'} = ⊤ := fun X h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨_, h ⟨some ⟨a, hSelectionBound ha⟩, rfl⟩, _, h ⟨none, rfl⟩, eq_div_of_mul_eq hBetaNoneNe ?_⟩
    rw [eβ, eβ, ← map_mul]
    exact congrArg φ (Subtype.ext (show a.1 * (u i ^ m * (1 * t)) = u i ^ m * (a.1 * t) by ring)))))
  obtain ⟨hDeltaLeft, hDeltaRight, -⟩ := weighted_section_properties k S residueData _ _ Δ hDeltaSupport
  obtain ⟨f1, f2⟩ := hDeltaRight _ β m m0
  obtain ⟨n, hnBound, n0, y, g, ty, hySpec, hg⟩ := hp k S residueData _ _ Δ hDeltaSupport (hMeasB Δ m β) m hWeightSpec False.elim (card_compl_singleton_of_card_succ cs i) (fun U => Nat.one_pos.trans_le (le_max_left 1 _)) f1
    ((hDeltaLeft _ m).2.2.2 m0 ((Submodule.ne_bot_iff _).2 ⟨_, f2 hBetaSpec none, hBetaNoneNe⟩)
      ⟨fun a => isAlgebraic_algebraMap (⟨a, (gen (weightedSections Δ (hMeasB Δ m β) m) (range_subset_iff.2 (f2 hBetaSpec))).ge mem_top⟩ : adjoin k _)⟩)
  obtain ⟨c, c0, a, hc⟩ := ext k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo hPhiSpec hDualBasisE hAdapted23 un (fun j => ⟨huMem j, rfl⟩) hDeltaSupport ν _ _ β (fun o : Option {j // j ≠ i} => g * o.elim 1 y) m m0 n n0 hWeightSpec hNuZero
    (fun e => hBetaNoneNe (congrFun e none)) (fun o => ⟨hBetaMem o, hBetaSpec o⟩) (gen _ subset_rfl) ⟨_, hBetaNoneNe, hBetaNoneMemSucc⟩ fun o => hg _ (by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨j, rfl⟩)
  obtain ⟨h, h0, hh⟩ := hResidueBasisDegree k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo hPhiSpec hDualBasisE hAdapted23 un (fun j => ⟨huMem j, rfl⟩) hDeltaSupport ν y g c a m n n0 hWeightSpec hNuZero hNuPos3 ty hySpec c0
    (fun j l => ⟨_, hBetaNoneNe, (Nat.le_one_iff_eq_zero_or_eq_one.1 l).elim (fun e => e ▸ hBetaMem none) fun e => e ▸ hBetaNoneMemSucc⟩) fun J p q => hc J _ (mul_pow_mem_scaled_span_pow g y J p q)
  rw [card_compl_singleton_of_card_succ cs i] at hh
  obtain ⟨N, hNEq⟩ : ∃ N, (d + 3) * n + 1 = N := ⟨_, rfl⟩
  rw [hNEq] at hh
  have hNPos : 0 < N := hNEq ▸ Nat.succ_pos _
  have : ∀ j, ∃ (G : K) (x : O), AdaptedHeightBound E ν N (fun _ => 1) G ∧ u i ^ N * G = x ∧ φ x = h * if q : j = i then 1 else y ⟨j, q⟩ := fun j => by
    obtain ⟨x, ⟨G, a1, a2⟩, a3⟩ := hh (if q : j = i then 1 else y ⟨j, q⟩) (by
      split_ifs with q
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    exact ⟨G, x, (rr _ _).1 a1, a2, a3⟩
  choose G x hOneLe11 G2 hxDef5 using this
  have x1 : φ (x i) = h := by rw [hxDef5, dif_pos rfl, mul_one]
  have hValEqOne := (map_ne_zero_iff_valuation_eq_one lo _).1 (x1.trans_ne h0)
  have hPowNe : (u i * (Θ / map_log_jacobian_det D u)) ^ N ≠ 0 := pow_ne_zero _ (mul_ne_zero un.1 (div_ne_zero hCoeffNe hBaseAux))
  have fa : ∀ j U, IsDiscreteValuationRingOver k U → ∀ π, IsValuationUniformizer U π → HasLogJacobianValuationBound D U N (x j / (u i * (Θ / map_log_jacobian_det D u)) ^ N * Θ ^ N * π ^ (N - N ⌈/⌉ ν U)) 1 := fun j U d π p => (ch U _ _ _).2 (by
    convert hOneLe11 j U d π p using 1
    have := un.1
    rw [← G2, mul_pow, div_pow]
    field_simp)
  refine ⟨N, hNPos, by rw [← hNEq]; nlinarith, fun j => x j / (u i * (Θ / map_log_jacobian_det D u)) ^ N, transcendence_basis_of_residue_ratios hCoordForm.tb lo hPhiSpec (i := i) ?_ ty.1 fun j => ?_, fun U d j l => ⟨fun π p => ?_, fun q => ?_⟩⟩
  · obtain ⟨o, q⟩ := not_forall.1 fun q => (hMuBounds O q).1.ne' hmBound
    have := ((hLocalJacobianBound2 k K fg σ u E hDualBasisE O hPlace12).2.1 u i _ _ _ hAdapted23 un).1 ((ch O _ _ _).1 (height_conductor_bound_of_pow un ((ceil_div_identities_and_sub_lt hBaseSpec).2.2.2 w hBaseSpec) (kl o O hPlace12 _ un) (not_le.1 ((O.valuation_le_one_iff _).not.2 q)).le))
    rw [jacobian_eq_one_of_dual hDualBasisE, map_one, pow_one, pow_one, mul_one] at this
    rw [map_div₀, hValEqOne, one_lt_div₀ (valuation_pos_of_ne_zero hPowNe), map_pow, map_mul]
    exact pow_lt_one₀ zero_le ((mul_le_of_le_one_right' this).trans_lt un.2.1) hNPos.ne'
  · have n1 : (x i : K) ≠ 0 := fun e => by simp [e] at hValEqOne
    have e : x j / (u i * (Θ / map_log_jacobian_det D u)) ^ N / (x i / (u i * (Θ / map_log_jacobian_det D u)) ^ N) = x j / x i := div_div_div_cancel_right₀ hPowNe _ _
    have q : (x j / x i : K) ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_div₀, hValEqOne, div_one]; exact O.valuation_le_one _)
    refine ⟨e.symm ▸ q, mul_left_cancel₀ h0 ?_⟩
    have := hxDef5 j
    rw [dif_neg j.2] at this
    rw [← this, ← x1, ← map_mul]
    exact congrArg φ (Subtype.ext ((congrArg (x i * · : K → K) e).trans (mul_div_cancel₀ _ n1)))
  · exact bound_of_le_uniformizer_exponent p (fa j U d π p) (by rw [Pi.zero_apply, ceilDiv_zero]; exact Nat.sub_le _ _)
  · obtain ⟨π, p⟩ := exists_uniformizer d.1
    have := fa j U d π p
    rwa [hNuOne U (μ2 U q (height_conductor_bound_of_pow p ((ceil_div_identities_and_sub_lt hNPos).2.2.2 _ (hNuPos3 U fun e => (hMuBounds U q).1.ne' (e ▸ hmBound))) this l)), (ceil_div_identities_and_sub_lt hNPos).1, Nat.sub_self, pow_zero, mul_one] at this
end UniformPoints2.ValuationBoundAssembly.C
