import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Heights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.RelationValuationBound

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimate.G IsogenyEstimate.E Height

noncomputable section

theorem sum_finitePlaceAbs_le (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : F) : ∑ w ∈ S, Real.log (Core.finitePlaceAbs w b)⁻¹ ≤ Height.logHeight₁ b := by
  have h := IsogenyEstimate.G.finitePlace_log_sum_height_bound F (S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding) b
  rw [Finset.sum_map] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) h
  simp [Core.finitePlaceAbs, FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]

theorem log_step (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (b t : F)
    (T : ℕ) (hT : 1 ≤ T) (hb : b ≠ 0) (h : Core.finitePlaceAbs w b ≤ Core.finitePlaceAbs w t ^ T) :
    (T : ℝ) * Real.log (Core.finitePlaceAbs w t)⁻¹ ≤ Real.log (Core.finitePlaceAbs w b)⁻¹ := by
  have hb0 : 0 < Core.finitePlaceAbs w b := AbsoluteValue.pos _ hb
  have ht0 : 0 < Core.finitePlaceAbs w t := by
    by_contra hc
    have h0 : Core.finitePlaceAbs w t = 0 := le_antisymm (not_lt.mp hc) (AbsoluteValue.nonneg _ _)
    rw [h0, zero_pow (by omega)] at h
    linarith
  rw [Real.log_inv, Real.log_inv, mul_neg, neg_le_neg_iff, ← Real.log_pow]
  exact Real.log_le_log hb0 h


theorem v11_eq {F : Type} [Field F] (y q : Fin 5 → F) :
    Core.v11 y q = projectivePointOfAffine (xOf y q) ∘ finSuccEquiv 10 := by
  funext k
  fin_cases k <;> rfl

theorem height_lin (F : Type) [Field F] [NumberField F] (x ξ : Fin 10 → F)
    (L : Fin 10 → MvPolynomial (Fin 10) ℤ) (B : ℕ) (hB : 1 ≤ B) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (hN : ∀ i, mvNorm (L i) ≤ B) (hξ : ∀ i, ξ i = aeval x (L i)) :
    logHeight (projectivePointOfAffine ξ) ≤ logHeight (projectivePointOfAffine x) + (Module.finrank ℚ F : ℝ) * Real.log B := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hloc_inf : ∀ v : InfinitePlace F,
      (⨆ o, v (projectivePointOfAffine ξ o)) ≤ (B : ℝ) * ⨆ o, v (projectivePointOfAffine x o) := by
    intro v
    have hM := PolynomialHeightBounds.sup_one_le (fun z => v z) (map_one v) x
    refine PolynomialHeightBounds.sup_le_of (fun z => v z) (map_one v) ξ _
      (one_le_mul_of_one_le_of_one_le hB' hM) (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (mvNorm (L i) : ℝ) * (⨆ o, v (projectivePointOfAffine x o)) ^ (L i).totalDegree :=
          PolynomialHeightBounds.loc_inf v.val (fun z => (PolynomialHeightBounds.inf_int v z).le) x _ hM
            (fun i => PolynomialHeightBounds.le_sup_some (fun z => v z) x i) (L i)
      _ ≤ (B : ℝ) * (⨆ o, v (projectivePointOfAffine x o)) ^ 1 := by
          gcongr
          · exact_mod_cast hN i
          · exact hL i
      _ = _ := by rw [pow_one]
  have hloc_fin : ∀ v : FinitePlace F, (⨆ o, v (projectivePointOfAffine ξ o)) ≤ ⨆ o, v (projectivePointOfAffine x o) := by
    intro v
    have hM := PolynomialHeightBounds.sup_one_le (fun z => v z) (map_one v) x
    refine PolynomialHeightBounds.sup_le_of (fun z => v z) (map_one v) ξ _ hM (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (⨆ o, v (projectivePointOfAffine x o)) ^ (L i).totalDegree :=
          PolynomialHeightBounds.loc_fin v.val (PolynomialHeightBounds.fin_nonarch v) (fun z => PolynomialHeightBounds.fin_int_le v z) x _ hM
            (fun i => PolynomialHeightBounds.le_sup_some (fun z => v z) x i) (L i)
      _ ≤ (⨆ o, v (projectivePointOfAffine x o)) ^ 1 := pow_le_pow_right₀ hM (hL i)
      _ = _ := pow_one _
  have hBpos : (0 : ℝ) < B := by linarith
  have hmain : mulHeight (projectivePointOfAffine ξ) ≤ (B : ℝ) ^ Module.finrank ℚ F * mulHeight (projectivePointOfAffine x) := by
    rw [NumberField.mulHeight_eq (PolynomialHeightBounds.projectivePointOfAffine_ne_zero ξ),
      NumberField.mulHeight_eq (PolynomialHeightBounds.projectivePointOfAffine_ne_zero x)]
    have hA : ∏ v : InfinitePlace F, (⨆ o, v (projectivePointOfAffine ξ o)) ^ v.mult ≤
        (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (projectivePointOfAffine x o)) ^ v.mult := by
      calc _ ≤ ∏ v : InfinitePlace F, ((B : ℝ) * ⨆ o, v (projectivePointOfAffine x o)) ^ v.mult := by
            apply Finset.prod_le_prod₀
            · intro v _
              exact pow_nonneg (zero_le_one.trans (PolynomialHeightBounds.sup_one_le (fun z => v z) (map_one v) ξ)) _
            · intro v _
              exact pow_le_pow_left₀
                (zero_le_one.trans (PolynomialHeightBounds.sup_one_le (fun z => v z) (map_one v) ξ)) (hloc_inf v) _
        _ = _ := by
            simp_rw [mul_pow]
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    have hF : ∏ᶠ v : FinitePlace F, (⨆ o, v (projectivePointOfAffine ξ o)) ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (projectivePointOfAffine x o)) :=
      PolynomialHeightBounds.finprod_le_of_one_le (fun v => PolynomialHeightBounds.sup_one_le (fun z => v z) (map_one v) ξ)
        hloc_fin (PolynomialHeightBounds.hasFiniteMulSupport_iSup_proj1 x)
    have h0 : 0 ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (projectivePointOfAffine ξ o)) :=
      finprod_nonneg (fun v => zero_le_one.trans (PolynomialHeightBounds.sup_one_le (fun z => v z) (map_one v) ξ))
    have h1 : 0 ≤ (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (projectivePointOfAffine x o)) ^ v.mult :=
      mul_nonneg (pow_nonneg hBpos.le _) (Finset.prod_nonneg fun v _ =>
        pow_nonneg (zero_le_one.trans (PolynomialHeightBounds.sup_one_le (fun z => v z) (map_one v) x)) _)
    calc _ ≤ _ := mul_le_mul hA hF h0 h1
      _ = _ := by ring
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight (projectivePointOfAffine ξ))
      ≤ Real.log ((B : ℝ) ^ Module.finrank ℚ F * mulHeight (projectivePointOfAffine x)) :=
        Real.log_le_log (mulHeight_pos _) hmain
    _ = _ := by
        rw [Real.log_mul (pow_pos hBpos _).ne' (mulHeight_pos _).ne', Real.log_pow]
        ring

theorem deg_le_one_of_hom (P : MvPolynomial (Fin 10) ℤ) (h : P.IsHomogeneous 1) :
    P.totalDegree ≤ 1 := by
  by_cases hP : P = 0
  · simp [hP]
  · exact (h.totalDegree hP).le

theorem log_two_pow_le (n : ℕ) : Real.log ((2 ^ n : ℕ) : ℝ) ≤ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end

end IsogenyEstimate.X.RelationValuationBound

namespace IsogenyEstimate.X

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimate.G IsogenyEstimate.E Height

theorem X5a_holds : X5a := by
  intro F _ _ y q ξ δ lam mu hLP hlam K D0 T' Fx S hK1 hKδ hD0 hT' hdeg hCx hne hS
  have hdpos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hT1 : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hFx : Fx ≠ 0 := by
    rintro rfl
    exact hne (by simp)
  have h1 : (T' : ℝ) * ∑ w ∈ S, Real.log (Core.finitePlaceAbs w (q 0 - y 0))⁻¹ ≤
      Height.logHeight₁ (aeval ξ Fx) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun w hw => RelationValuationBound.log_step F w _ _ T' hT1 hne (hS w hw)).trans
      (RelationValuationBound.sum_finitePlaceAbs_le F S _)
  have h2 := IsogenyEstimate.G.height_aeval_bound F (Fin 10) Fx ξ
  have hnorm : Real.log (mvNorm Fx) ≤ (Theta δ : ℝ) := by
    have h1' := PolynomialHeightBounds.one_le_mvNorm Fx hFx
    calc Real.log (mvNorm Fx) ≤ Real.log ((2 ^ Theta δ : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hCx.2)
      _ ≤ _ := RelationValuationBound.log_two_pow_le _
  have hξ : ∀ i, ξ i = aeval (xOf y q) (mu i) := by
    intro i
    have h := congrArg (aeval ξ) (hLP.2.2.1 i)
    rw [aeval_X, aeval_bind₁] at h
    rw [show (fun j => aeval ξ (lam j)) = xOf y q from funext hlam] at h
    exact h.symm
  have h3 := RelationValuationBound.height_lin F (xOf y q) ξ mu (2 ^ (δ ^ 2)) Nat.one_le_two_pow
    (fun i => RelationValuationBound.deg_le_one_of_hom _ (hLP.2.1 i).1) (fun i => (hLP.2.1 i).2) hξ
  have hv : Height.logHeight (Core.v11 y q) = Height.logHeight (projectivePointOfAffine (xOf y q)) := by
    rw [RelationValuationBound.v11_eq, logHeight_comp_equiv]
  have hδ1 : 1 ≤ δ := le_trans hK1 hKδ
  have hLB : Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) ≤ (Theta δ : ℝ) := by
    refine (RelationValuationBound.log_two_pow_le _).trans ?_
    have : δ ^ 2 ≤ Theta δ := by
      unfold Theta
      exact Nat.pow_le_pow_right hδ1 (by omega)
    exact_mod_cast this
  have hxi0 := logHeight_nonneg (projectivePointOfAffine ξ)
  have hdegR : (Fx.totalDegree : ℝ) ≤ D0 := by exact_mod_cast hdeg
  set I0 := ∑ w ∈ S, Real.log (Core.finitePlaceAbs w (q 0 - y 0))⁻¹ with hI0
  set H := Height.logHeight (Core.v11 y q) with hH
  set d := (Module.finrank ℚ F : ℝ) with hd
  set Θr := (Theta δ : ℝ) with hΘ
  set hx := logHeight (projectivePointOfAffine ξ) with hhx
  set Lb := Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) with hLb
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hDr : (1 : ℝ) ≤ D0 := by exact_mod_cast hD0
  have hT'r : (T' : ℝ) = K * D0 := by rw [hT']; push_cast; ring
  have hΘ0 : 0 ≤ Θr := Nat.cast_nonneg _
  have e1 : (Fx.totalDegree : ℝ) * hx ≤ D0 * hx := mul_le_mul_of_nonneg_right hdegR hxi0
  have e2 : (D0 : ℝ) * hx ≤ D0 * (H + d * Θr) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : d * Lb ≤ d * Θr := mul_le_mul_of_nonneg_left hLB hdpos.le
    linarith
  have e3 : d * Real.log (mvNorm Fx) ≤ d * Θr := mul_le_mul_of_nonneg_left hnorm hdpos.le
  have key : (K : ℝ) * D0 * I0 ≤ D0 * H + D0 * (d * Θr) + d * Θr := by
    rw [← hT'r]
    linarith
  have e4 : (D0 : ℝ) * (d * Θr) ≤ K * D0 * (d * Θr) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have e5 : d * Θr ≤ K * D0 * (d * Θr) := by
    have : (1 : ℝ) ≤ K * D0 := by nlinarith
    nlinarith [mul_nonneg hdpos.le hΘ0]
  rw [← Finset.sum_div]
  have hK0 : (0 : ℝ) < K := by linarith
  have hD00 : (0 : ℝ) < D0 := by linarith
  have hdiff : I0 / d - (H / d / K + 2 * Θr) =
      (K * D0 * I0 - (D0 * H + 2 * (K * D0 * (d * Θr)))) / (d * K * D0) := by
    field_simp
  have : (K * D0 * I0 - (D0 * H + 2 * (K * D0 * (d * Θr)))) / (d * K * D0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

end IsogenyEstimate.X
