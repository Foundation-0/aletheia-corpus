/- Reading edition
Combines near-maximal minor selection with the log-Jacobian factorization to bound every
block-compatible tangent minor at each place, with explicit constants at infinite places
and ratio-one frames at finite places.
-/

module
public import P.Vojta.M.MinorLogJacobianFactorizationPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.CenteredGaussianCombinations.LocalFrameBounds
open Finset NumberField MaximalMinorSelection MinorFactorization

variable (S : System)

theorem exists_frame_minor_bound {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.satisfiesStageHypotheses x v) {lead : S.B → S.σ} (hl : S.IsCompatibleLead lead) (hN : S.isNormalized lead x)
    (abv : AbsoluteValue F ℝ) (κ : ℝ) (hOneLeCard3 : 1 ≤ κ)
    (hκ : ∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) :
    ∃ (shiftedVertexProduct : S.B → S.σ ⊕ S.ν) (I : S.σ → S.σ ⊕ S.ν),
      (∀ t, abv (x (I t)) ≤ abv (x (shiftedVertexProduct (S.β (.inl t))))) ∧ (∀ t, x (shiftedVertexProduct (S.β (.inl t))) ≠ 0) ∧
      (∀ s, abv (x (shiftedVertexProduct (S.β (.inl s)))) = ⨆ l : {l // S.β l = S.β (.inl s)}, abv (x l)) ∧
      ∀ c : S.σ → Fin 3, (∀ t, S.frameRatio2 lead x (shiftedVertexProduct, I, c) t ≠ 0) →
        S.frameLogJacobian lead x v (shiftedVertexProduct, I, c) ≠ 0 ∧ ∀ J, abv (S.restrictedTuple v J) ≤ κ ^ Fintype.card S.σ *
          ((∏ s, abv (x (shiftedVertexProduct (S.β (.inl s))))) * (∏ t, abv (S.frameRatio2 lead x (shiftedVertexProduct, I, c) t)) *
            abv (S.frameLogJacobian lead x v (shiftedVertexProduct, I, c))) := by
  classical
  have hbl : ∀ B, ∃ b : S.σ ⊕ S.ν, (∃ s, S.β (.inl s) = B) →
      S.β b = B ∧ ∀ l, S.β l = B → abv (x l) ≤ abv (x b) := by
    intro B
    by_cases hB : ∃ s, S.β (.inl s) = B
    · obtain ⟨s, hs⟩ := hB
      obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (univ.filter fun l => S.β l = B) (fun l => abv (x l))
        ⟨.inl s, by simp [hs]⟩
      exact ⟨b, fun _ => ⟨(Finset.mem_filter.mp hb).2, fun l hl' => hmax l (by simp [hl'])⟩⟩
    · exact ⟨.inl (lead B), fun h' => absurd h' hB⟩
  choose shiftedVertexProduct hbl using hbl
  have hb : ∀ s, S.β (shiftedVertexProduct (S.β (.inl s))) = S.β (.inl s) := fun s => (hbl _ ⟨s, rfl⟩).1
  have hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (shiftedVertexProduct (S.β (.inl s)))) :=
    fun s => (hbl _ ⟨s, rfl⟩).2
  have hOneLeAbv : ∀ s, 1 ≤ abv (x (shiftedVertexProduct (S.β (.inl s)))) := by
    intro s
    have h1 := hmax s (.inl (lead (S.β (.inl s)))) (hl s)
    rwa [hN.2 s, map_one] at h1
  have hxb : ∀ s, x (shiftedVertexProduct (S.β (.inl s))) ≠ 0 := fun s h0 => by
    have := hOneLeAbv s
    rw [h0, map_zero] at this
    linarith
  obtain ⟨I, hI, hlead, hIProp⟩ := exists_near_maximal_minor S (lead := lead) h abv κ hOneLeCard3 hκ shiftedVertexProduct hb hmax hxb
  refine ⟨shiftedVertexProduct, I, fun t => hmax t (I t) (hI t), hxb, fun s => ?_, fun c hu => ?_⟩
  · apply le_antisymm
    · exact le_ciSup (f := fun l : {l // S.β l = S.β (.inl s)} => abv (x l)) (Finite.bddAbove_range _)
        ⟨shiftedVertexProduct (S.β (.inl s)), hb s⟩
    · exact Real.iSup_le (fun l => hmax s l.1 l.2) (abv.nonneg _)
  have hfac := minor_eq_coord_prod_mul_log_jacobian S h hl hN (shiftedVertexProduct, I, c) hI hlead hxb hu
  have hInl : columnMinor S v Sum.inl = 1 := by
    have hTriple := h.2.2.1
    rw [columnMinor]
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [hTriple, Matrix.one_apply]
  have hpos : 0 < abv (columnMinor S v I) := by
    have h1 := hIProp Sum.inl (fun _ => rfl)
    rw [hInl, map_one] at h1
    by_contra hle
    push_neg at hle
    have h2 : κ ^ Fintype.card S.σ * abv (columnMinor S v I) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  refine ⟨fun hCMem5 => ?_, fun J => ?_⟩
  · have : columnMinor S v I = 0 := by
      show columnMinor S v (shiftedVertexProduct, I, c).2.1 = 0
      rw [hfac, hCMem5, mul_zero]
    rw [this, map_zero] at hpos
    exact lt_irrefl _ hpos
  · have hBetaEq : ∀ t, S.β (J.1 t) = S.β (.inl t) := fun t => congrFun J.2 t
    have h1 := hIProp J.1 hBetaEq
    have h2 : abv (columnMinor S v I) = (∏ s, abv (x (shiftedVertexProduct (S.β (.inl s))))) *
        (∏ t, abv (S.frameRatio2 lead x (shiftedVertexProduct, I, c) t)) * abv (S.frameLogJacobian lead x v (shiftedVertexProduct, I, c)) := by
      show abv (columnMinor S v (shiftedVertexProduct, I, c).2.1) = _
      rw [hfac, map_mul, map_mul, map_prod, map_prod]
    rw [← h2]
    exact h1

theorem abv_sum_le_card_succ_mul {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (f : S.σ → F) (m : ℝ) (hm : 0 ≤ m)
    (hf : ∀ i, abv (f i) ≤ m) : abv (∑ i, f i) ≤ ((Fintype.card S.σ : ℝ) + 1) * m := by
  calc abv (∑ i, f i) ≤ ∑ i, abv (f i) := abv.sum_le _ _
    _ ≤ ∑ _i : S.σ, m := Finset.sum_le_sum fun i _ => hf i
    _ = (Fintype.card S.σ : ℝ) * m := by simp [Finset.card_univ]
    _ ≤ ((Fintype.card S.σ : ℝ) + 1) * m := by nlinarith

theorem finite_place_sum_le_of_forall_le {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι : Type} (s : Finset ι)
    (f : ι → F) (m : ℝ) (hm : 0 ≤ m) (hf : ∀ i, w (f i) ≤ m) : w (∑ i ∈ s, f i) ≤ m := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le w _ _).trans (max_le (hf a) ih)

theorem exists_frame_bound_infinite_place {F : Type} [Field F] [NumberField F] {x : S.σ ⊕ S.ν → F}
    {v : S.σ → S.σ ⊕ S.ν → F} (h : S.satisfiesStageHypotheses x v) {lead : S.B → S.σ} (hl : S.IsCompatibleLead lead)
    (hN : S.isNormalized lead x) (w : InfinitePlace F) :
    ∃ k : S.Frame, (S.frameLogJacobian lead x v k ≠ 0 ∧ ∀ t, S.frameRatio2 lead x k t ≠ 0) ∧
      ∀ J, w (S.restrictedTuple v J) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameLogJacobian lead x v k)) := by
  classical
  have hOneLeCard3 : (1 : ℝ) ≤ (Fintype.card S.σ : ℝ) + 1 := by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card S.σ)]
  obtain ⟨shiftedVertexProduct, I, hle, hxb, hsup, hfr⟩ := exists_frame_minor_bound S h hl hN w.1 _ hOneLeCard3 (abv_sum_le_card_succ_mul S w.1)
  set c : S.σ → Fin 3 := fun t => if x (I t) / x (shiftedVertexProduct (S.β (.inl t))) + 1 = 0 then 2 else 1 with hc
  have hCastEq16 : ∀ t, (((c t : ℕ)) : F) = if x (I t) / x (shiftedVertexProduct (S.β (.inl t))) + 1 = 0 then 2 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hu : ∀ t, S.frameRatio2 lead x (shiftedVertexProduct, I, c) t ≠ 0 := by
    intro t
    simp only [System.frameRatio2, hCastEq16]
    split_ifs with h0
    · intro h2
      have : (1 : F) = 0 := by linear_combination h2 - h0
      exact one_ne_zero this
    · exact h0
  have hu3 : ∀ t, w.1 (S.frameRatio2 lead x (shiftedVertexProduct, I, c) t) ≤ 3 := by
    intro t
    simp only [System.frameRatio2, hCastEq16]
    have hr : w.1 (x (I t) / x (shiftedVertexProduct (S.β (.inl t)))) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
    have h2 : w.1 (2 : F) ≤ 2 := by
      calc w.1 (2 : F) = w.1 (1 + 1) := by norm_num
        _ ≤ w.1 1 + w.1 1 := w.1.add_le _ _
        _ = 2 := by rw [map_one]; norm_num
    split_ifs
    · linarith [w.1.add_le (x (I t) / x (shiftedVertexProduct (S.β (.inl t)))) 2]
    · linarith [w.1.add_le (x (I t) / x (shiftedVertexProduct (S.β (.inl t)))) 1, map_one w.1]
  obtain ⟨hCMem5, hbound⟩ := hfr c hu
  refine ⟨(shiftedVertexProduct, I, c), ⟨hCMem5, hu⟩, fun J => ?_⟩
  have hProdLe : ∏ t, w.1 (S.frameRatio2 lead x (shiftedVertexProduct, I, c) t) ≤ 3 ^ Fintype.card S.σ := by
    calc ∏ t, w.1 (S.frameRatio2 lead x (shiftedVertexProduct, I, c) t) ≤ ∏ _t : S.GridBoundary lead, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun t _ => w.1.nonneg _) (fun t _ => hu3 t)
      _ = 3 ^ Fintype.card (S.GridBoundary lead) := by simp
      _ ≤ 3 ^ Fintype.card S.σ := pow_le_pow_right₀ (by norm_num) (Fintype.card_subtype_le _)
  have hP : 0 ≤ ∏ s, w.1 (x (shiftedVertexProduct (S.β (.inl s)))) := Finset.prod_nonneg fun s _ => w.1.nonneg _
  have hb2 := hbound J
  have hPowNonneg : (0 : ℝ) ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ := by positivity
  calc w (S.restrictedTuple v J) = w.1 (S.restrictedTuple v J) := rfl
    _ ≤ _ := hb2
    _ ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ *
        ((∏ s, w.1 (x (shiftedVertexProduct (S.β (.inl s))))) * 3 ^ Fintype.card S.σ * w.1 (S.frameLogJacobian lead x v (shiftedVertexProduct, I, c))) := by
      gcongr
    _ = _ := by
      simp only [InfinitePlace.coe_apply, hsup]
      ring

theorem exists_frame_bound_finite_place {F : Type} [Field F] [NumberField F] {x : S.σ ⊕ S.ν → F}
    {v : S.σ → S.σ ⊕ S.ν → F} (h : S.satisfiesStageHypotheses x v) {lead : S.B → S.σ} (hl : S.IsCompatibleLead lead)
    (hN : S.isNormalized lead x) (w : FinitePlace F) :
    ∃ k : S.Frame, (S.frameLogJacobian lead x v k ≠ 0 ∧ ∀ t, S.frameRatio2 lead x k t ≠ 0) ∧
      (∀ t, w (S.frameRatio2 lead x k t) = 1) ∧
      ∀ J, w (S.restrictedTuple v J) ≤ (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameLogJacobian lead x v k) := by
  classical
  obtain ⟨shiftedVertexProduct, I, hle, hxb, hsup, hfr⟩ := exists_frame_minor_bound S h hl hN w.1 1 le_rfl
    (fun f m hm hf => by rw [one_mul]; exact finite_place_sum_le_of_forall_le w univ f m hm hf)
  set c : S.σ → Fin 3 := fun t => if w (x (I t) / x (shiftedVertexProduct (S.β (.inl t)))) = 1 then 0 else 1 with hc
  have hCastEq16 : ∀ t, (((c t : ℕ)) : F) = if w (x (I t) / x (shiftedVertexProduct (S.β (.inl t)))) = 1 then 0 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hu1 : ∀ t, w (S.frameRatio2 lead x (shiftedVertexProduct, I, c) t) = 1 := by
    intro t
    simp only [System.frameRatio2, hCastEq16]
    have hr : w (x (I t) / x (shiftedVertexProduct (S.β (.inl t)))) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
    split_ifs with h1
    · simpa using h1
    · have hlt : w (x (I t) / x (shiftedVertexProduct (S.β (.inl t)))) < 1 := lt_of_le_of_ne hr h1
      apply le_antisymm
      · exact (FinitePlace.add_le w _ _).trans (max_le hr (by simp))
      · by_contra hNotLt6
        push_neg at hNotLt6
        have h3 : w (1 : F) ≤ max (w (x (I t) / x (shiftedVertexProduct (S.β (.inl t))) + 1)) (w (-(x (I t) / x (shiftedVertexProduct (S.β (.inl t)))))) := by
          have := FinitePlace.add_le w (x (I t) / x (shiftedVertexProduct (S.β (.inl t))) + 1) (-(x (I t) / x (shiftedVertexProduct (S.β (.inl t)))))
          simpa using this
        rw [map_one, map_neg_eq_map] at h3
        have := max_lt hNotLt6 hlt
        linarith
  have hu : ∀ t, S.frameRatio2 lead x (shiftedVertexProduct, I, c) t ≠ 0 := fun t h0 => by
    have := hu1 t
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨hCMem5, hbound⟩ := hfr c hu
  refine ⟨(shiftedVertexProduct, I, c), ⟨hCMem5, hu⟩, hu1, fun J => ?_⟩
  have hb2 := hbound J
  have hU : ∏ t, w.1 (S.frameRatio2 lead x (shiftedVertexProduct, I, c) t) = 1 := Finset.prod_eq_one fun t _ => hu1 t
  calc w (S.restrictedTuple v J) = w.1 (S.restrictedTuple v J) := rfl
    _ ≤ _ := hb2
    _ = _ := by
      rw [hU]
      simp only [FinitePlace.coe_apply, hsup, one_pow, one_mul, mul_one]

end ArithmeticCore.V.CenteredGaussianCombinations.LocalFrameBounds
