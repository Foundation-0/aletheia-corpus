/- Reading edition
Bounds the number of equivalence classes in selected product fibers and controls
logarithmic and exponential error terms using an explicit threshold.
-/

module
public import P.Consequences.E.ExplicitSumProductReductionChain
public import P.Consequences.D.DyadicScaleCountingInComplexSets
public import P.Consequences.C.ConditionalEntropyFiberBounds
public import P.Consequences.A.ArchimedeanScaleDifferenceBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Finset Real NumberField
open scoped Pointwise Classical

def errorThreshold (c η : ℝ) : ℝ :=
  1 / (η / 210) + 4 / (η * (η / 210) * Real.log 2) + 2 * Real.log (c + 1) / ((η / 210) * Real.log 2) +
    8 / (η / 210) + (max ((32 / (η / 210)) ^ 2) 1) / Real.log 2

theorem error_threshold_pos_and_bound (c η : ℝ) (hc : 0 < c) (hη : 0 < η) (hEtaLeOne7 : η ≤ 1) :
    0 < errorThreshold c η ∧ ∀ (d r : ℕ) (m : ℝ), r ≤ d → errorThreshold c η * (d + 1) * Real.log (2 * d + 2) ≤ m →
      Real.log 2 + r * Real.log (c * m ^ 2 + 1) + (d + 1) * Real.exp (-(η / 4 * m)) * m ≤ η / 70 * m := by
  unfold errorThreshold
  set ε : ℝ := η / 210 with hε
  have hε0 : 0 < ε := by positivity
  have hLogTwo3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set T : ℝ := (32 / ε) ^ 2 with hTDef
  have hT : ∀ b : ℝ, T ≤ b → ‖Real.log b‖ ≤ ε / 16 * ‖id b‖ := by
    intro b hb
    have h32 : 1 ≤ 32 / ε := by rw [le_div_iff₀ hε0, hε]; linarith
    have hTBound12 : 1 ≤ T := by rw [hTDef]; nlinarith
    have hb1 : 1 ≤ b := hTBound12.trans hb
    have hBPos : 0 < b := by linarith
    simp only [id, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.log_nonneg hb1), abs_of_nonneg hBPos.le]
    have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hBPos
    have hLogBound28 : Real.log b ≤ 2 * Real.sqrt b := by
      have h1 := Real.log_le_sub_one_of_pos hs
      have h2 : Real.log (Real.sqrt b) = Real.log b / 2 := Real.log_sqrt hBPos.le
      linarith
    have hSqrtT : Real.sqrt T = 32 / ε := by rw [hTDef]; exact Real.sqrt_sq (by positivity)
    have hSqrtBGe : 32 / ε ≤ Real.sqrt b := hSqrtT ▸ Real.sqrt_le_sqrt hb
    have hEpsSqrtLower : 32 ≤ ε * Real.sqrt b := by rwa [div_le_iff₀' hε0] at hSqrtBGe
    have hSqrtMul : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hBPos.le
    nlinarith
  set L : ℝ := Real.log (c + 1) with hL
  have hLogNonneg71 : 0 ≤ L := Real.log_nonneg (by linarith)
  set C₀ : ℝ := 1 / ε + 4 / (η * ε * Real.log 2) + 2 * L / (ε * Real.log 2) + 8 / ε + (max T 1) / Real.log 2
    with hC₀
  have h1 : 1 / ε ≤ C₀ := by
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) hLogTwo3.le
    linarith
  have h2 : 4 / (η * ε * Real.log 2) ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) hLogTwo3.le
    linarith
  have h3 : 2 * L / (ε * Real.log 2) ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) hLogTwo3.le
    linarith
  have h4 : 8 / ε ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) hLogTwo3.le
    linarith
  have h5 : (max T 1) / Real.log 2 ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    linarith
  have hC0Pos3 : 0 < C₀ := lt_of_lt_of_le (by positivity) h1
  refine ⟨hC0Pos3, fun d r m hrd hm => ?_⟩
  have hd : (r : ℝ) ≤ d := by exact_mod_cast hrd
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hLogLe : Real.log (2 * r + 2) ≤ Real.log (2 * d + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hLogTwoLe5 : Real.log 2 ≤ Real.log (2 * r + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hC0Le : C₀ * (r + 1) * Real.log (2 * r + 2) ≤ m := by
    refine le_trans ?_ hm
    have : (r + 1 : ℝ) * Real.log (2 * r + 2) ≤ (d + 1) * Real.log (2 * d + 2) :=
      mul_le_mul (by linarith) hLogLe (hLogTwo3.le.trans hLogTwoLe5) (by positivity)
    calc C₀ * (r + 1) * Real.log (2 * r + 2) = C₀ * ((r + 1) * Real.log (2 * r + 2)) := by ring
      _ ≤ C₀ * ((d + 1) * Real.log (2 * d + 2)) := mul_le_mul_of_nonneg_left this hC0Pos3.le
      _ = C₀ * (d + 1) * Real.log (2 * d + 2) := by ring
  have hMulLogTwoLe3 : C₀ * (d + 1) * Real.log 2 ≤ m := by
    refine le_trans ?_ hm
    have : Real.log 2 ≤ Real.log (2 * d + 2) :=
      Real.log_le_log (by norm_num) (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    have : 0 ≤ C₀ * (d + 1) := by positivity
    exact mul_le_mul_of_nonneg_left ‹_› this
  have hDNonneg : (0 : ℝ) ≤ d := d.cast_nonneg
  have hC0Log2Le : C₀ * Real.log 2 ≤ m := by
    refine le_trans ?_ hMulLogTwoLe3
    have : C₀ * Real.log 2 * 1 ≤ C₀ * Real.log 2 * (d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hm0 : 0 ≤ m := le_trans (by positivity) hC0Log2Le
  have ha : Real.log 2 ≤ ε * m := by
    have : 1 / ε * Real.log 2 ≤ m := le_trans (mul_le_mul_of_nonneg_right h1 hLogTwo3.le) hC0Log2Le
    have h' : Real.log 2 = ε * (1 / ε * Real.log 2) := by field_simp
    rw [h']
    exact mul_le_mul_of_nonneg_left this hε0.le
  have hb : (d + 1) * Real.exp (-(η / 4 * m)) * m ≤ ε * m := by
    refine mul_le_mul_of_nonneg_right ?_ hm0
    have hx : (d + 1) / ε ≤ η / 4 * m := by
      have : 4 / (η * ε * Real.log 2) * (d + 1) * Real.log 2 ≤ m :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hLogTwo3.le) hMulLogTwoLe3
      have e : 4 / (η * ε * Real.log 2) * (d + 1) * Real.log 2 = 4 / η * ((d + 1) / ε) := by
        field_simp
      rw [e] at this
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ η / 4 by positivity)
      have e2 : η / 4 * (4 / η * ((d + 1) / ε)) = (d + 1) / ε := by field_simp
      linarith
    have hLtExp : η / 4 * m < Real.exp (η / 4 * m) := by
      linarith [Real.add_one_le_exp (η / 4 * m)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have : d + 1 ≤ ε * (η / 4 * m) := by
      rw [div_le_iff₀ hε0] at hx; linarith
    calc (d : ℝ) + 1 ≤ ε * (η / 4 * m) := this
      _ ≤ ε * Real.exp (η / 4 * m) := mul_le_mul_of_nonneg_left hLtExp.le hε0.le
  have hc' : r * Real.log (c * m ^ 2 + 1) ≤ ε * m := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr]; positivity
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    set t : ℝ := m / (r + 1) with ht
    have hRPos : (0 : ℝ) < r + 1 := by positivity
    have hmt : m = (r + 1) * t := by rw [ht]; field_simp
    have hTNonneg : 0 ≤ t := by positivity
    have hC0LogLeT : C₀ * Real.log (2 * r + 2) ≤ t := by
      rw [ht, le_div_iff₀ hRPos]; linarith
    have hLogPolyLe : Real.log (c * m ^ 2 + 1) ≤ L + 2 * Real.log (m + 1) := by
      rw [hL, ← Real.log_rpow (by linarith) 2, ← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [show ((m + 1) ^ (2 : ℝ)) = (m + 1) ^ 2 by norm_cast]
      have : 0 ≤ 2 * c * m + c + m ^ 2 + 2 * m := by positivity
      linarith
    have hLogMLe : Real.log (m + 1) ≤ Real.log (r + 1) + Real.log (t + 1) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [hmt]
      have : 0 ≤ r * 1 := by positivity
      linarith
    have hlr : Real.log (r + 1) ≤ ε / 8 * t := by
      have e1 : Real.log (r + 1) ≤ Real.log (2 * r + 2) := Real.log_le_log (by positivity) (by linarith)
      have : 8 / ε * Real.log (2 * r + 2) ≤ t :=
        le_trans (mul_le_mul_of_nonneg_right h4 (hLogTwo3.le.trans hLogTwoLe5)) hC0LogLeT
      have e2 : ε / 8 * (8 / ε * Real.log (2 * r + 2)) = Real.log (2 * r + 2) := by field_simp
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ ε / 8 by positivity)
      linarith
    have hlt : Real.log (t + 1) ≤ ε / 8 * t := by
      have htT : max T 1 ≤ t := by
        have : max T 1 / Real.log 2 * Real.log 2 ≤ t :=
          le_trans (mul_le_mul_of_nonneg_right h5 hLogTwo3.le)
            (le_trans (mul_le_mul_of_nonneg_left hLogTwoLe5 hC0Pos3.le) hC0LogLeT)
        rwa [div_mul_cancel₀ _ hLogTwo3.ne'] at this
      have hTBound12 : T ≤ t + 1 := by linarith [le_max_left T 1]
      have hOneLeT : 1 ≤ t := le_trans (le_max_right T 1) htT
      have := hT (t + 1) hTBound12
      simp only [id, Real.norm_eq_abs] at this
      rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg (by linarith)] at this
      have : ε * 1 ≤ ε * t := mul_le_mul_of_nonneg_left hOneLeT hε0.le
      linarith
    have hRLLe : r * L ≤ ε / 2 * m := by
      have : 2 * L / (ε * Real.log 2) * (r + 1) * Real.log 2 ≤ m := by
        refine le_trans ?_ hC0Le
        have := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ r + 1 by positivity)
        exact mul_le_mul this hLogTwoLe5 hLogTwo3.le (by positivity)
      have e : 2 * L / (ε * Real.log 2) * (r + 1) * Real.log 2 = 2 / ε * (L * (r + 1)) := by
        field_simp
      rw [e] at this
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ ε / 2 by positivity)
      have e2 : ε / 2 * (2 / ε * (L * (r + 1))) = L * (r + 1) := by field_simp
      rw [e2] at this
      linarith
    have hrm : r * (2 * Real.log (m + 1)) ≤ ε / 2 * m := by
      have : 2 * Real.log (m + 1) ≤ ε / 2 * t := by linarith
      calc r * (2 * Real.log (m + 1)) ≤ r * (ε / 2 * t) := mul_le_mul_of_nonneg_left this hr0
        _ ≤ (r + 1) * (ε / 2 * t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 * m := by rw [hmt]; ring
    calc r * Real.log (c * m ^ 2 + 1) ≤ r * (L + 2 * Real.log (m + 1)) :=
          mul_le_mul_of_nonneg_left hLogPolyLe hr0
      _ ≤ ε * m := by rw [mul_add]; linarith
  have : η / 70 * m = 3 * (ε * m) := by rw [hε]; ring
  rw [this]
  linarith


open ArchimedeanScaleDifferences in
private theorem card_fiber_classes_le (hD : ArchimedeanScaleBound) {K : Type} [Field K] [NumberField K] (θ : ℝ) (hθ : 0 < θ)
    (hThetaCondition : θ < 1 / 4) (A B C : Finset K) (N : ℕ) (hAN : #A ≤ N) (hBN : #B ≤ N) (hCN : #C ≤ N) (y : K × K) :
    #(((A ×ˢ B ×ˢ C).filter fun ω => hasAllPlaceScales θ A B C ω.1 ω.2.1 ω.2.2 ∧ (ω.1 * ω.2.2, ω.2.1) = y).image
      fun ω => Quotient.mk (archimedeanDyadicSetoid K) ω.2.2) ≤
      (⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1) ^ Fintype.card (InfinitePlace K) := by
  set s := (A ×ˢ B ×ˢ C).filter fun ω => hasAllPlaceScales θ A B C ω.1 ω.2.1 ω.2.2 ∧ (ω.1 * ω.2.2, ω.2.1) = y
  rcases s.eq_empty_or_nonempty with hs | ⟨sample, hMemS16⟩
  · rw [hs]; simp
  obtain ⟨hyMem9, -, hy₀⟩ := (mem_filter.1 hMemS16)
  obtain ⟨ha₀, hb₀, hc₀⟩ : sample.1 ∈ A ∧ sample.2.1 ∈ B ∧ sample.2.2 ∈ C := by simpa [mem_product] using hyMem9
  have hfin := fun w => scale_differences_finite_and_bound hD θ hθ hThetaCondition A B C N hAN hBN hCN w ha₀ hb₀ hc₀
  let F : K → InfinitePlace K → ℤ := fun c w => ⌊Real.logb 2 (w c)⌋
  have h1 : #(s.image fun ω => Quotient.mk (archimedeanDyadicSetoid K) ω.2.2) ≤ #(s.image fun ω => F ω.2.2) := by
    refine Finset.card_le_card_of_injOn (fun q => F q.out) ?_ ?_
    · intro q hq
      obtain ⟨ω, hω, rfl⟩ := mem_image.1 hq
      exact mem_image.2 ⟨ω, hω, (Quotient.mk_out (s := archimedeanDyadicSetoid K) ω.2.2).symm⟩
    · intro q _ q' _ h
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact Quotient.sound h
  have h2 : (s.image fun ω => F ω.2.2) ⊆ Fintype.piFinset fun w => (hfin w).1.toFinset := by
    intro f hf
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hf
    obtain ⟨-, hG, hy⟩ := mem_filter.1 hω
    have e := hy.trans hy₀.symm
    have e1 : ω.1 * ω.2.2 = sample.1 * sample.2.2 := congrArg Prod.fst e
    have e2 : ω.2.1 = sample.2.1 := congrArg Prod.snd e
    rw [Fintype.mem_piFinset]
    intro w
    rw [Set.Finite.mem_toFinset]
    have := hG w
    unfold scaleDifferences at this ⊢
    rwa [e1, e2] at this
  have h3 : ∀ w, (hfin w).1.toFinset.card ≤ ⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1 := by
    intro w
    rw [← Set.ncard_eq_toFinset_card _ (hfin w).1]
    exact (Nat.le_floor (hfin w).2).trans (Nat.le_succ _)
  calc #(s.image fun ω => Quotient.mk (archimedeanDyadicSetoid K) ω.2.2) ≤ #(s.image fun ω => F ω.2.2) := h1
    _ ≤ #(Fintype.piFinset fun w => (hfin w).1.toFinset) := card_le_card h2
    _ = ∏ w, (hfin w).1.toFinset.card := Fintype.card_piFinset _
    _ ≤ (⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1) ^ (Finset.univ : Finset (InfinitePlace K)).card :=
      Finset.prod_le_pow_card _ _ _ (fun w _ => h3 w)
    _ = (⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1) ^ Fintype.card (InfinitePlace K) := by
      rw [Finset.card_univ]

theorem error_threshold_le_quadratic (s : ℕ) (η : ℝ) (hEtaLeOne7 : η ≤ 1) (hOneLeEtaS : 1 ≤ η * s) :
    errorThreshold (50 / (Real.exp (-(60 * Real.log 36 / η)) / 2) ^ 2) η ≤ 10 ^ 8 * (s : ℝ) ^ 2 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hη : 0 < η := by
    rcases lt_or_ge 0 η with h | h
    · exact h
    · nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / η := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hη]; linarith
  have hus : u ≤ s := by rw [hu, div_le_iff₀ hη]; linarith
  have hLogTwo3 := Real.log_two_gt_d9
  have hLogTwoPos : 0 < Real.log 2 := by linarith
  have hLogThirtySixLe : Real.log 36 ≤ 35 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 36); linarith
  have hLogThirtySixNonneg : 0 ≤ Real.log 36 := Real.log_nonneg (by norm_num)
  have hLogTwoHundredOneLe : Real.log 201 ≤ 200 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 201); linarith
  set a := 60 * Real.log 36 / η with ha
  have ha0 : 0 ≤ a := by positivity
  have hau : a ≤ 2100 * u := by
    have e : a = 60 * Real.log 36 * u := by rw [ha, hu]; ring
    rw [e]; nlinarith
  have hOneLeExp : 1 ≤ Real.exp a := Real.one_le_exp ha0
  have e0 : 50 / (Real.exp (-a) / 2) ^ 2 = 200 * Real.exp a ^ 2 := by
    rw [Real.exp_neg]; field_simp; ring
  have hL : Real.log (50 / (Real.exp (-a) / 2) ^ 2 + 1) ≤ 4400 * u := by
    rw [e0]
    have h1 : Real.log (200 * Real.exp a ^ 2 + 1) ≤ Real.log (201 * Real.exp a ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have h2 : Real.log (201 * Real.exp a ^ 2) = Real.log 201 + 2 * a := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]; push_cast; ring
    linarith
  have hLogNonneg71 : 0 ≤ Real.log (50 / (Real.exp (-a) / 2) ^ 2 + 1) := Real.log_nonneg (by
    have : 0 ≤ 50 / (Real.exp (-a) / 2) ^ 2 := by positivity
    linarith)
  set L := Real.log (50 / (Real.exp (-a) / 2) ^ 2 + 1) with hLDef
  unfold errorThreshold
  rw [← hLDef]
  have e1 : 1 / (η / 210) = 210 * u := by rw [hu]; field_simp
  have e2 : 4 / (η * (η / 210) * Real.log 2) = 840 * u ^ 2 / Real.log 2 := by rw [hu]; field_simp; ring
  have hDivEq : 2 * L / (η / 210 * Real.log 2) = 420 * u * L / Real.log 2 := by rw [hu]; field_simp; ring
  have hEightDiv : 8 / (η / 210) = 1680 * u := by rw [hu]; field_simp; ring
  have hThirtyTwoDiv : 32 / (η / 210) = 6720 * u := by rw [hu]; field_simp; ring
  rw [e1, e2, hDivEq, hEightDiv, hThirtyTwoDiv]
  have hmax : max ((6720 * u) ^ 2) 1 = (6720 * u) ^ 2 := max_eq_left (by nlinarith)
  rw [hmax]
  have hnum : 840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2 ≤ 47007240 * (s : ℝ) ^ 2 := by
    have h1 : u * L ≤ s * (4400 * s) := mul_le_mul hus (hL.trans (by linarith)) hLogNonneg71 hs0
    have h2 : u ^ 2 ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hus 2
    nlinarith
  have hConstLe : (840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2) / Real.log 2 ≤ 4700724000 / 69 * (s : ℝ) ^ 2 := by
    calc (840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2) / Real.log 2 ≤ 47007240 * (s : ℝ) ^ 2 / Real.log 2 :=
          div_le_div_of_nonneg_right hnum hLogTwoPos.le
      _ ≤ 47007240 * (s : ℝ) ^ 2 / (69 / 100) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = 4700724000 / 69 * (s : ℝ) ^ 2 := by ring
  have hsum : 210 * u + 840 * u ^ 2 / Real.log 2 + 420 * u * L / Real.log 2 + 1680 * u +
      (6720 * u) ^ 2 / Real.log 2 = 1890 * u + (840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2) / Real.log 2 := by ring
  rw [hsum]
  have hss : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  have hSSqNonneg : (0 : ℝ) ≤ (s : ℝ) ^ 2 := by positivity
  linarith

open ArchimedeanScaleDifferences ConditionalEntropyBounds in
theorem archimedean_fiber_estimate : QuotientEntropyGivenProductBound := by
  intro s η hEtaLeOne7 hOneLeEtaS K _ _ A B C N hA hB hC hN4 hC0Pos3 hAN hBN hCN hLogBound28 hsum
  have hD : ArchimedeanScaleBound := complex_dyadic_counting_bound
  have hη : 0 < η := by
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rcases lt_or_ge 0 η with h | h
    · exact h
    · nlinarith
  set θ : ℝ := Real.exp (-(60 * Real.log 36 / η)) / 2 with hThetaDef
  have hThetaPos : 0 < θ := by positivity
  have hLogThirtySixPos : 0 < Real.log 36 := Real.log_pos (by norm_num)
  have hThetaLt : θ < 1 / 4 := by
    have : Real.exp (-(60 * Real.log 36 / η)) < 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      refine Real.exp_lt_exp.2 (neg_lt_neg ?_)
      have h1 : Real.log 2 < Real.log 36 := Real.log_lt_log (by norm_num) (by norm_num)
      have h2 : Real.log 36 ≤ 60 * Real.log 36 / η := by
        rw [le_div_iff₀ hη]; nlinarith
      linarith
    rw [hThetaDef]; linarith
  have hLogInvTheta : Real.log (1 / (2 * θ)) = 60 * Real.log 36 / η := by
    rw [hThetaDef, show 2 * (Real.exp (-(60 * Real.log 36 / η)) / 2) = Real.exp (-(60 * Real.log 36 / η)) by ring,
      one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  obtain ⟨-, hbound⟩ := error_threshold_pos_and_bound (50 / θ ^ 2) η (by positivity) hη hEtaLeOne7
  have hBoundLe : errorThreshold (50 / θ ^ 2) η * (Module.finrank ℚ K + 1) * Real.log (2 * Module.finrank ℚ K + 2) ≤
      Real.log N := by
    refine le_trans ?_ hLogBound28
    have hd : (0 : ℝ) ≤ Module.finrank ℚ K + 1 := by positivity
    have hl : 0 ≤ Real.log (2 * Module.finrank ℚ K + 2) := Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (error_threshold_le_quadratic s η hEtaLeOne7 hOneLeEtaS) hd) hl
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (hA.card_pos.trans_le hAN)
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hm0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hPowLe : (36 : ℝ) ^ (15 * Real.log N / Real.log (1 / (2 * θ))) ≤ (N : ℝ) ^ (η / 4) := by
    rw [hLogInvTheta, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hNPos]
    apply le_of_eq
    congr 1
    field_simp
    ring
  set μ := FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C) with hμ
  have hMain := prob_missing_place_scale_le hD η θ hη hThetaPos hThetaLt A B C N hA hB hC hC0Pos3 hAN hBN hCN hsum hPowLe
  set k := ⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ with hk
  set r := Fintype.card (InfinitePlace K) with hr
  have hCardLe : #(μ.supp.image fun ω => Quotient.mk (archimedeanDyadicSetoid K) ω.2.2) ≤ N := by
    refine le_trans ?_ hCN
    refine le_trans (card_le_card ?_) (card_image_le (s := C) (f := Quotient.mk (archimedeanDyadicSetoid K)))
    intro q hq
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hq
    exact mem_image_of_mem _ (mem_product.1 (mem_product.1 hω).2).2
  have hEntropy := condEntropy_le_of_good_fibers μ (uniform_is_probability _ (hA.product (hB.product hC)))
    (fun ω => Quotient.mk (archimedeanDyadicSetoid K) ω.2.2) (fun ω => (ω.1 * ω.2.2, ω.2.1))
    (fun ω => hasAllPlaceScales θ A B C ω.1 ω.2.1 ω.2.2) ((k + 1) ^ r) N (Nat.one_le_pow _ _ k.succ_pos)
    (fun y => by convert card_fiber_classes_le hD θ hThetaPos hThetaLt A B C N hAN hBN hCN y; rfl) (by convert hCardLe)
  have hind := condEntropy_uniform_middle_eq A B C hA hB hC (fun p => Quotient.mk (archimedeanDyadicSetoid K) p.2)
    (fun p => p.1 * p.2)
  have hrd : r ≤ Module.finrank ℚ K := by
    rw [hr, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      ← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega
  have hfin := hbound (Module.finrank ℚ K) r (Real.log N) hrd hBoundLe
  have hKLe : ((k + 1 : ℕ) : ℝ) ≤ 50 / θ ^ 2 * Real.log N ^ 2 + 1 := by
    push_cast
    have : (k : ℝ) ≤ 50 * Real.log N ^ 2 / θ ^ 2 := Nat.floor_le (by positivity)
    rw [show 50 / θ ^ 2 * Real.log N ^ 2 = 50 * Real.log N ^ 2 / θ ^ 2 by ring]
    linarith
  have hLogPowLe : Real.log (((k + 1) ^ r : ℕ) : ℝ) ≤ r * Real.log (50 / θ ^ 2 * Real.log N ^ 2 + 1) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hKLe) (Nat.cast_nonneg _)
  have hP : μ.hProb2 (fun ω => ¬ hasAllPlaceScales θ A B C ω.1 ω.2.1 ω.2.2) * Real.log N ≤
      (Module.finrank ℚ K + 1) * Real.exp (-(η / 4 * Real.log N)) * Real.log N := by
    refine mul_le_mul_of_nonneg_right (hMain.trans ?_) hm0
    rw [Real.rpow_def_of_pos hNPos, show Real.log N * -(η / 4) = -(η / 4 * Real.log N) by ring]
    have : (r : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hrd
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  calc μ.condEntropy (fun ω => Quotient.mk (archimedeanDyadicSetoid K) ω.2.2) (fun ω => ω.1 * ω.2.2)
      = μ.condEntropy (fun ω => Quotient.mk (archimedeanDyadicSetoid K) ω.2.2) (fun ω => (ω.1 * ω.2.2, ω.2.1)) := hind.symm
    _ ≤ Real.log 2 + Real.log (((k + 1) ^ r : ℕ) : ℝ) +
        μ.hProb2 (fun ω => ¬ hasAllPlaceScales θ A B C ω.1 ω.2.1 ω.2.2) * Real.log N := hEntropy
    _ ≤ η / 70 * Real.log N := by linarith

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
