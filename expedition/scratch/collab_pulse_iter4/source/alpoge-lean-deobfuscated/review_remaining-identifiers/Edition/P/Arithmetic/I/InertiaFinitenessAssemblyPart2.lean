/- Reading edition
Shows lifted polynomials keep unit weight, indicator weights grow with stage, earlier lead
expressions have smaller levels, and assembles the individual stage lemmas into the
inertia finiteness statement.
-/

import P.Arithmetic.I.InertiaArgumentStepStatementsPart2
import P.Arithmetic.W.WeightedProductsAndExpressionImagesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
open CoverStage

variable [Size2]

section ModularReduction
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem copy_index_mem_weight_at_most_iff {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n} {x : ℝ} :
    copyIndex (κ := κ) (φ := φ) (s := s) p n Q ∈ weightAtMost p (coordinateDepth ι κ φ n s) _ 1 x ↔ Q ∈ weightAtMost p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = coordinateDepth ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => mem_weightAtMost_iff.2 fun a ha => ?_, fun hQ => SevenSlotEmbedding.rename_mem_weightedSubmodule h (ω := 1) hQ⟩
  have inj : Function.Injective (includeWittCoord (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : AuxiliaryBounds ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (includeWittCoord (κ := κ) (φ := φ) (s := s) n v).1.2 = (includeWittCoord (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := mem_weightAtMost_iff.1 hQ (Finsupp.mapDomain (includeWittCoord n) a) (by
    rw [copyIndex, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (SevenSlotEmbedding.indexWeight_mapDomain_reindex h 1 a).symm.trans_le this

theorem indicator_weight_cover_mono {i j : Fin s} (h : j ≤ i) (l : AuxiliaryBounds ι κ φ s) : indicatorWeight2 (stageSlots2 κ j) l ≤ indicatorWeight2 (stageSlots2 κ i) l := by
  have sub : l ∈ stageSlots2 (ι := ι) (φ := φ) κ j → l ∈ stageSlots2 (ι := ι) (φ := φ) κ i := by
    simp only [stageSlots2, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold indicatorWeight2
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

theorem stage_image_le_later_prefix_image {N : ℝ} {y : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ} (x : RuleParameters ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : LevelVector p (coordinateDepth ι κ φ n s) N y (leftConstraintExpr κ n x j) ≤ LevelVector p (coordinateDepth ι κ φ n s) N y (stageExpression2 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [stageExpression2, dif_pos j.2, expression_image_inf_eq_sup]
    exact le_sup_right
  | succ i _ ih =>
    rw [stageExpression2]
    split_ifs
    · rw [expression_image_inf_eq_sup]
      exact le_sup_of_le_left ih
    · exact ih
end ModularReduction

theorem CoverStage.map_mem_of_monomials_mem3 {K σ A : Type} [Field K] [CommRing A] [Algebra K A] (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)

theorem final_assembly_holds : StageMembershipFromComponentBounds := by
  intro h1f hGeneralEstimate hRhoSpec hYEstimate hPiEstimate hCopyEstimate ι κ φ _ _ _ n s k c1 c2 finitenessBranch slotLabels widthFactor hLocalBound z ρ u g τ γ x p _ N y' hA hρ hu _ hN _ hy
  have hLocalLe := hLocalBound.le
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := epsilon_pos2 (s := s) hk
  have hThreeLeThetaMulN : 3 ≤ errorThreshold2 k s * N := hLocalBound.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have hNPos : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : quadraticFactor k = k * k + k := by rw [quadraticFactor]; ring
  have hkLeSq : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨hRhoFirst, hRhoSecond⟩ := hRhoSpec ι κ φ n s k ρ u p slotLabels hρ hu
  obtain ⟨r, hr⟩ : ∃ r : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n),
    r = fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n,
    U = fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := hYEstimate h1f ι κ φ n s k c1 c2 finitenessBranch slotLabels widthFactor hLocalLe z ρ u p N y' hρ hy
  have hπ := hPiEstimate h1f ι κ φ n s k c1 c2 finitenessBranch slotLabels widthFactor hLocalLe z ρ u p N y' hu hy
  have hcp := hCopyEstimate h1f ι κ φ n s k c1 c2 finitenessBranch slotLabels widthFactor hLocalLe z ρ u p N y' hy
  have hEstimate := hGeneralEstimate ι κ φ n s k c1 c2 finitenessBranch slotLabels widthFactor hLocalLe g τ γ x p N hA hN
  rw [← hr] at hRhoSecond hY ⊢
  rw [← hU]
  have hm : ∀ j, (hInCone k s (j + 1) N : ℝ) ≤ growthScale k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (auxiliary_offset_succ_pos hk j) hNPos).le
  have hScaledFamily : ∀ (j : ℕ) (P : Fin (hInCone k s (j + 1) N) → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n),
      (∀ a, P a ∈ stageSubmodule p n k r τ γ U j) →
      ∏ a, copyIndex (κ := κ) (φ := φ) (s := s) p n (P a) ∈ weightAtMost p (coordinateDepth ι κ φ n s) _ 1 (N / 4) := fun j P hP => by
    rw [← map_prod, copy_index_mem_weight_at_most_iff]
    refine weightAtMost_mono5 ?_ (pow_le_weightAtMost_mul (stageSpace_le_weightAtMost j) _ (prod_fin_mem_submodule_pow hP))
    have h1 := mul_le_mul_of_nonneg_right (scale_mul_offset_le_quarter (s := s) hk (j + 1)) hNPos.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ quadraticFactor k by linarith) (by linarith) (mul_pos (auxiliary_offset_succ_pos hk j) hNPos).le
    linarith
  have hI : relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k r ≤ weightAtMost p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine CoverStage.map_mem_of_monomials_mem3 (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) r) fun a ha => weightAtMost_mono5 ?_ (copy_index_mem_weight_at_most_iff.1 (hRhoSecond a))
    exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (hInCone k s (i + 1) N) → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n, (∀ a, P a ∈ stageSubmodule p n k r τ γ U i) →
      ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s), R ∈ weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i)) (stageError k s (i + 1) * N) →
        R ∈ weightAtMost p _ _ 1 (tailOffsetBound k s (i + 1) * N) →
        (∏ a, copyIndex (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ LevelVector p (coordinateDepth ι κ φ n s) N y' (leftConstraintExpr κ n x i) from
    fun i P hP R h1 h2 => mem_expression_image_iff.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hR2
  subst hij
  have hs : 0 < s := i.pos
  have hNextWeightedMulLe := mul_le_mul_of_nonneg_right (tail_offset_bound_le_two_thirds hk hs (show (i : ℕ) + 1 ≤ s from i.2)) hNPos.le
  have hWeightedMulLe := mul_le_mul_of_nonneg_right (tail_offset_bound_le_two_thirds hk hs i.2.le) hNPos.le
  have hqm : quadraticFactor k * hInCone k s (i + 1) N + tailOffsetBound k s (i + 1) * N ≤ tailOffsetBound k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (offset_scale_pos hk).le
    rw [tail_bound_eq_succ_add_offset i.2]
    linarith
  have hProdMulRMem : (∏ a, copyIndex (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ truncatedSpace p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) N :=
    SevenSlotEmbedding.mem_weightBelow_of_atMost (mul_mem_weightAtMost (hScaledFamily i P hP) hR2) (by linarith)
  refine mem_expression_image_joinExpressions (mem_expression_image_iff.2 ⟨hProdMulRMem, hEstimate i _ P (hm i) (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, hPlMem, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hPlMem
  obtain ⟨hgEq, hgPos⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have hgLeK2 : g i f ≤ k := hgEq ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have hgOne : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 hgPos
  have hGLeK : (g i f : ℝ) ≤ k := Nat.cast_le.2 hgLeK2
  show _ ∈ LevelVector p (coordinateDepth ι κ φ n s) N y' (((stageExpression2 κ n x i ⊓ stageGridConstraintJoin κ n i) ⊓ baseConstraint κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f) + errorThreshold2 k s)))
  rw [expression_image_inf_eq_sup, expression_image_inf_eq_sup, expression_image_inf_eq_sup, hgEq]
  obtain ⟨Z₀, hZZeroEq⟩ : ∃ Z₀, Z₀ = LevelVector p (coordinateDepth ι κ φ n s) N y' (stageExpression2 κ n x i) ⊔ LevelVector p (coordinateDepth ι κ φ n s) N y' (stageGridConstraintJoin κ n i) ⊔
    LevelVector p (coordinateDepth ι κ φ n s) N y' (baseConstraint κ n) ⊔ LevelVector p (coordinateDepth ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (nonnegativeOffsetGap k s (i + 1) (g i f) + errorThreshold2 k s))) := ⟨_, rfl⟩
  have hPrefixLeZZero : LevelVector p (coordinateDepth ι κ φ n s) N y' (stageExpression2 κ n x i) ≤ Z₀ :=
    hZZeroEq ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hProductLeZZero : LevelVector p (coordinateDepth ι κ φ n s) N y' (stageGridConstraintJoin κ n i) ≤ Z₀ := hZZeroEq ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have hBaseLeZZero : LevelVector p (coordinateDepth ι κ φ n s) N y' (baseConstraint κ n) ≤ Z₀ := hZZeroEq ▸ le_sup_of_le_left le_sup_right
  have hAtomLeZZero : LevelVector p (coordinateDepth ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (nonnegativeOffsetGap k s (i + 1) (g i f) + errorThreshold2 k s))) ≤ Z₀ := hZZeroEq ▸ le_sup_right
  rw [← hZZeroEq]
  obtain ⟨Z, hZSpec⟩ : ∃ Z : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ copyIndex (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (copyIndex (κ := κ) (φ := φ) (s := s) p n).toLinearMap), fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZSpec]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * errorThreshold2 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, hInCone k s (a + 1) N := ⟨_, rfl⟩
  have hScaledLtB : 3 * errorThreshold2 k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have hBLeScaledAddOne : (b : ℝ) ≤ 3 * errorThreshold2 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * errorThreshold2 k s * N by positivity)]
  have hCUpper : (c : ℝ) ≤ 1 + 2 * growthScale k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (sum_offsets_le_twice_last hk i.2.le) hNPos.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : growthScale k s (i + 1) * N < hInCone k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := twelve_mul_offset_le_succ hk i.2
  have s2 := mul_complex_equality_le_auxiliary_offset hk i.2
  have hMulOne := mul_le_mul_of_nonneg_right s1 hNPos.le
  have hScaledInequality := mul_le_mul_of_nonneg_right s2 hNPos.le
  obtain ⟨E, hE⟩ : ∃ E, hInCone k s (i + 1) N = E + b + c := by
    have : b + c ≤ hInCone k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ hInCone k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨hInCone k s (i + 1) N - (b + c), by omega⟩
  have hFloorCastEq : (hInCone k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have hENonneg : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hbNonneg : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hFloorCastEq, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ relationSpace p _ n k r ⊔ null p _ n k r τ γ U i) * weightAtMost p _ _ 1 k) ^
      hInCone k s (i + 1) N ≤ Z := by
    rw [hE]
    refine exists_common_frame_coordinates (y := k * k) ?_ hI ((null_le_weightAtMost2 i).trans (weightAtMost_mono5 hkLeSq)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact weightAtMost_mono5 (mul_le_mul_of_nonneg_right hGLeK (by linarith)) (pow_mem_weight_le (copy_index_mem_weight_at_most_iff.1 (hRhoFirst i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZSpec _).2 ?_)
      have hg : nonnegativeOffsetGap k s (i + 1) (g i f) = g i f * (growthScale k s (i + 1) - 2 * growthScale k s i - 4 * errorThreshold2 k s) - 4 * errorThreshold2 k s := by
        rw [nonnegativeOffsetGap, hShiftEq3, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ growthScale k s (i + 1) - 2 * growthScale k s i - 4 * errorThreshold2 k s by linarith) hgOne
        linarith
      have := mem_expression_image_iff.2 (hπ i f (nonnegativeOffsetGap k s (i + 1) (g i f)) (g i f * E) _ _ (le_max_left _ _) (by
        have h1 : (growthScale k s (i + 1) - 2 * growthScale k s i - 4 * errorThreshold2 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (mul_mem_weightAtMost (copy_index_mem_weight_at_most_iff.2 hC) hR2) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGLeK hENonneg) (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [expression_image_inf_eq_sup] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le hProductLeZZero hAtomLeZZero this
    · rw [relationSpace, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine CoverStage.map_mem_of_monomials_mem3 (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) r) (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (hZSpec _).2 ?_
      have h1 := mem_weightedDegGeOne.1 (pow_le_weightAtLeast_mul inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 (pow_le_weightAtMost_mul inf_le_right b hB) a ha) (by linarith : (0 : ℝ) ≤ k)
      have := mem_expression_image_iff.2 (hY i a _ _ (by linarith) (mul_mem_weightAtMost (copy_index_mem_weight_at_most_iff.2 hC) hR2) (by push_cast; linarith))
      rw [expression_image_inf_eq_sup] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le hProductLeZZero hBaseLeZZero this
    · rw [hc]
      refine null_pow_mul_le_of_stages (fun a => hInCone k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine pow_le_of_prod_mem2 (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (hZSpec _).2 ?_) ha
      have hC' : C ∈ weightAtMost p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine weightAtMost_mono5 ?_ hC
        have := mul_le_mul_of_nonneg_left hkLeSq c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (mul_mem_weightAtMost (hScaledFamily j P' hP') hR2) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (copyIndex p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J hJMem => ?_)).1 (hProductLeZZero (mem_expression_image_iff.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine hPrefixLeZZero (stage_image_le_later_prefix_image x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ (⟨j, hjs⟩ : Fin s))) (stageError k s (i + 1) * N) := mem_weightAtMost_iff.2 fun a ha =>
          (indexWeight_mono (indicator_weight_cover_mono (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans (mem_weightAtMost_iff.1 hR1 a ha)
        refine weightAtMost_mono5 ?_ (mul_mem_weightAtMost ((hS J hJMem).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (linear_bound_gap hk (show j + 1 < i + 1 by omega) i.2) hNPos.le
        show _ ≤ stageError k s (j + 1) * N
        linarith
      · refine weightAtMost_mono5 ?_ (mul_mem_weightAtMost (hS J hJMem).2.1 hR2)
        have := mul_le_mul_of_nonneg_right (tail_bound_antitone hk (show j + 1 ≤ i from hj) i.2.le) hNPos.le
        show _ ≤ tailOffsetBound k s (j + 1) * N
        linarith
  exact hle (prod_fin_mem_submodule_pow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end ArithmeticCore.ConstantTuple2.CoordinateVanishing
