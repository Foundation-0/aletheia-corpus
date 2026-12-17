/- Reading edition
Shows the logarithm of a number field discriminant is nonnegative, bounds a polynomial
counting factor by a lifted growth function, and assembles four auxiliary statements into
the main height gap result.
-/

module
public import P.AbelianHeights.S.SizeParameterMonotonicity
public import P.AbelianHeights.H.HeightGapAuxiliaryStatements
public import P.Arithmetic.N.NumberFieldHeightUnderExtension

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype Matrix

theorem log_abs_discr_nonneg48 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero L)
  exact_mod_cast this

theorem cubic_mul_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {s s' : ℕ} (hs : s ≤ s') :
    10 * (s + 1) ^ 3 * (G (G s' + 8 * (s' + 1) ^ 3) + 1) ≤ G' s' := by
  have h := hL.1
  have h1 : s' + 1 ≤ G^[2] s' := h.up (i := 1) (by simpa using h.lowerTail s') (by norm_num)
  have h2 : 1000 ≤ G^[2] s' := h.thousand_le_iterate s'
  have h3 : (s' + 1) ^ 3 ≤ G^[3] s' := h.twice_pow_le h1 (by omega)
  have h4 : 8 * (s' + 1) ^ 3 ≤ G^[4] s' := h.val_prod_le_add (h.up h2 (by norm_num) |>.trans' (by norm_num)) h3
  have h5 : G s' ≤ G^[4] s' := h.up (i := 1) (by simp) (by norm_num)
  have hFiveIter : G s' + 8 * (s' + 1) ^ 3 ≤ G^[5] s' := h.val_add_le h5 h4
  have h7 : G (G s' + 8 * (s' + 1) ^ 3) ≤ G^[6] s' := h.growth_le_step hFiveIter
  have hSevenIter : G (G s' + 8 * (s' + 1) ^ 3) + 1 ≤ G^[7] s' :=
    h.val_add_le h7 (h.up h2 (by norm_num) |>.trans' (by norm_num))
  have hIterBound13 : (s + 1) ^ 3 ≤ G^[6] s' :=
    le_trans (Nat.pow_le_pow_left (by omega) 3) (h.up h3 (by norm_num))
  have hCubeLe : 10 * (s + 1) ^ 3 ≤ G^[7] s' := h.val_prod_le_add (h.up h2 (by norm_num) |>.trans' (by norm_num)) hIterBound13
  have hSum := h.val_prod_le_add hCubeLe hSevenIter
  exact hL.le hSum (by norm_num)

theorem boxGapReduction_holds (hA : nondegeneracyAlternative) (hR : rankAlternative) (hB : heightBound11) (hC : heightInequalityChain) :
    ForwardStepReduction3 := by
  classical
  intro G G' hL hT hBControl hPreliminary hGLePow hGE s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ hS hEstimates hDegReduction hData hGrowth2 s' hs' T ρ
    hleft hρ hSupport38
  have hGrowthMono2 := hL.1
  have hcard : card (𝒞.θ ⊕ 𝒞.η) ≤ s' := by have := hS.baseLe3; omega
  have hx1 : x (.inl a₀) = 1 := by rw [hGrowth2.base, hGrowth2.one, map_one]
  have hxy : x ∘ Sum.inl = algebraMap L L' ∘ y := funext hGrowth2.base
  have hGLeG : G s' ≤ G' s' := hL.le (i := 1) (by simp) (by norm_num)
  rcases hGE s' (𝒞.θ ⊕ 𝒞.η) L' T ρ x (.inl a₀) hcard hρ hSupport38 hx1 with hex | ⟨K, _, _, w, hind, shiftDerivation, v, hChart18⟩
  · exact .inl (exceptional_mono hGLeG hex)
  set E : IndependentParameterField := IndependentParameterField.mk K T _ hind
  let T' : E.τ → 𝒞.θ := fun t => (t.1).getLeft (hleft _ t.2)
  have hT' : Sum.inl ∘ T' = Subtype.val := funext fun t => Sum.inl_getLeft _ _
  have hReprAux : ForGenericSequence (G s') E w (.inl a₀) (.inl ∘ T') shiftDerivation x v := by rw [hT']; exact hChart18
  have hxComp : x ∘ Sum.inl ∘ T' = fun t : T => x t := by
    rw [← Function.comp_assoc, Function.comp_assoc x, hT']; rfl
  have he1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have hxe : logHeight (x ∘ Sum.inl) = finrank L L' * logHeight y := by
    rw [hxy]; exact ArithmeticCore.HeightUnderFieldExtension.log_height_algebra_map y
  have hdisc := log_abs_discr_nonneg48 L
  have hsG : s ≤ G s' := hs'.trans (hGrowthMono2.lowerTail s').le
  rcases isEmpty_or_nonempty T with hE | hNonzero
  ·
    right
    have hRel : Specialises2 w x := by
      have := specialises_comp Sum.inl hChart18.specialises
      exact this
    have hh := hB G hGrowthMono2 hT (G s') E (𝒞.θ ⊕ 𝒞.η) L' w x hE hChart18.weightedColumnBlocks hRel
    have hy : logHeight y ≤ logHeight x := by
      have h1 : logHeight y ≤ logHeight (x ∘ Sum.inl) := by
        rw [hxe]; nlinarith [logHeight_nonneg y]
      exact h1.trans (logHeight_comp_le _ _)
    have hd : (finrank ℚ L' : ℝ) ≤ s := by exact_mod_cast hGrowth2.degree
    have hN : 2 * (G^[9] (G s') * s) ≤ G' s' := by
      have a1 : G^[9] (G s') ≤ G^[10] s' := by rw [← Function.iterate_succ_apply]
      have a2 : s ≤ G^[10] s' := hsG.trans (hGrowthMono2.up (i := 1) (by simp) (by norm_num))
      have a3 := hGrowthMono2.val_prod_le_add a1 a2
      have hTwoLe : 2 ≤ G^[11] s' := (hGrowthMono2.up (hGrowthMono2.thousand_le_iterate s') (by norm_num)).trans' (by norm_num)
      exact hL.le (hGrowthMono2.val_prod_le_add hTwoLe a3) (by norm_num)
    have hN' : (2 * (G^[9] (G s') * s) : ℝ) ≤ G' s' := by exact_mod_cast hN
    have hpos : 0 ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    have hIterNonneg : (0 : ℝ) ≤ G^[9] (G s') := Nat.cast_nonneg _
    unfold ImportedBelow
    nlinarith
  ·
    obtain ⟨f₀, hf₀⟩ := hGrowth2.ne_zero.2
    have hSmallE : ∀ {e : ℕ}, e ≤ G' s' → Exceptional2 e (x ∘ Sum.inl ∘ T') →
        Exceptional2 (G' s') (fun t : T => x t) := fun he hx => by
      rw [hxComp] at hx; exact exceptional_mono he hx
    have hIterBound13 : G^[9] (G s') ≤ G' s' := by
      rw [← Function.iterate_succ_apply]; exact hL.le (i := 10) le_rfl (by norm_num)
    rcases hA G hGrowthMono2 hT s (G s') g 𝒞 𝓗 E L' w a₀ T' shiftDerivation x v E₀ f₀ hS hsG hReprAux hGrowth2.isOpen
      hGrowth2.ne_zero.1 hf₀ with hex | ⟨tangentPoint, tangentDir, hTangentEq2, htan⟩
    · exact .inl (hSmallE hIterBound13 hex)
    rcases hR G hGrowthMono2 hT s (G s') g 𝒞 𝓗 E L' w a₀ T' shiftDerivation x v hS hsG hReprAux with hex | ⟨k, col, hrw, hrx⟩
    · exact .inl (hSmallE hIterBound13 hex)
    set bigK := G s' + 8 * (s' + 1) ^ 3 with hsK
    have hGLeK : G s' ≤ bigK := Nat.le_add_right _ _
    have hsLeK : s ≤ bigK := hsG.trans hGLeK
    have hGK : G bigK ≤ G' s' := le_trans (by
      have := cubic_mul_le_lift hL hs'
      nlinarith [Nat.one_le_pow 3 (s + 1) (by omega)]) (cubic_mul_le_lift hL hs')
    have hDegLe : finrank ℚ L' ≤ s := hGrowth2.degree
    have hFinrankLe : finrank ℚ L ≤ finrank ℚ L' := by
      rw [← Module.finrank_mul_finrank ℚ L L']
      exact Nat.le_mul_of_pos_right _ Module.finrank_pos
    obtain ⟨hk, hP⟩ := hBControl s g (goodConditionParameter g n) k 𝒞 𝓗 E.τ L L' y x a₀ E₀ T' v col hS hEstimates hGrowth2 htan hrx
    have hK := hPreliminary bigK g b k 𝒞 𝓗 E L' w a₀ T' shiftDerivation x v E₀ col (sized_mono hsLeK hS) hEstimates (by omega)
      (columnExchange_mono hsLeK hData) (hDegLe.trans hsLeK) (forGenericSequence_mono hGLeK hReprAux) tangentPoint tangentDir ⟨f₀, hTangentEq2⟩ hrw
    dsimp only at hK
    rcases hK with hex | hK
    · exact .inl (hSmallE hGK hex)
    have hReduced : ForGenericSequence bigK E (w ∘ Sum.inl) a₀ T' shiftDerivation (algebraMap L L' ∘ y) (fun t => v t ∘ Sum.inl) := by
      rw [← hxy]; exact forGenericSequence_mono hGLeK (genericSequence_restrict_inl hReprAux)
    rcases hGLePow bigK 𝒞.θ E L L' (w ∘ Sum.inl) a₀ T' shiftDerivation y (fun t => v t ∘ Sum.inl) ((hFinrankLe.trans hDegLe).trans hsLeK)
      hReduced with hex | hGSq
    · left
      have := exceptional_map3 (algebraMap L L') hex
      refine hSmallE hGK ?_
      rw [show x ∘ Sum.inl ∘ T' = (algebraMap L L' ∘ y) ∘ T' from by rw [← hxy]; rfl]
      exact this
    right
    unfold relativeLogHeight3 at hGSq
    rw [← hxy] at hGSq
    rw [hxe] at hP hK
    have hGrowthPart := hGrowth2.hHeightIneq
    have hfr := hGrowth2.frames
    rw [hxe] at hGrowthPart hfr
    have hc0 : (0 : ℝ) ≤ G bigK := Nat.cast_nonneg _
    have hGLe8 : (G s : ℝ) ≤ G bigK := by exact_mod_cast hGrowthMono2.1 hsLeK
    have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
    have hP' : 2 * logHeight (minorDet (fun e (q : E.τ × 𝓗.E) => 𝓗.relationPairing x a₀ (v q.1) e q.2) col) +
        (k * (card E.τ - 1 : ℝ) - 1 / (goodConditionParameter g n + 1 : ℝ)) * (finrank L L' * logHeight y) ≤
        k * logHeight (auxiliaryValue2 (x ∘ Sum.inl) fun t => v t ∘ Sum.inl) + G bigK * finrank ℚ L' := by
      have := mul_le_mul_of_nonneg_right hGLe8 hFinrankNonneg
      have hc : ((k * (card E.τ - 1) : ℕ) : ℝ) = k * (card E.τ - 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (Fintype.card_pos)]; simp
      linarith
    have hfin := hC s bigK g n k 𝒞.k₁ (card E.τ) (G bigK) (finrank L L') (finrank ℚ L') (logHeight y)
      (Real.log |(discr L : ℝ)|) (Real.log |(discr L' : ℝ)|) _ _ (logHeight fun E => aeval x (𝓗.D E))
      (logHeight fun f => aeval x (𝒞.W f)) hk (by have := hS.baseLe3; omega) (by omega)
      (le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 3)) (Nat.le_add_left _ _)) hc0 he1 (by exact_mod_cast hDegLe) (logHeight_nonneg y) hdisc hP' hK hGSq
      (by linarith [mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ s from le_rfl) hFinrankNonneg])
      (by linarith) (by have := hGrowth2.discriminant; linarith)
    unfold ImportedBelow
    have hBoundG : (10 * (s + 1) ^ 3 * (G bigK + 1) : ℝ) ≤ G' s' := by exact_mod_cast cubic_mul_le_lift hL hs'
    linarith

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
