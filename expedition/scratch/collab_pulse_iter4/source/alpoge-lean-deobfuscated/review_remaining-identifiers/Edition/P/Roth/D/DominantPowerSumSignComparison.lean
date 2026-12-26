/- Reading edition
Combines a lower bound for dominant terms with a modulus gap estimate for the remaining
terms to compare real signs of power sums.
-/

module
public import P.Roth.S.SimpleRecurrencePositivitySpecs
public import P.Roth.E.EmbeddingNormHeightLowerBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

private theorem power_sum_eq_radius_sum_add_rest {n : ℕ} (e z : Fin n → ℂ) (R : ℝ) (m : ℕ) :
    powerSum e z m = modulusLayerSum e z R m +
      ∑ s ∈ Finset.univ.filter (fun s => ¬ ‖z s‖ = R), e s * z s ^ m := by
  unfold powerSum modulusLayerSum
  rw [Finset.sum_filter_add_sum_filter_not]

private theorem same_sign_of_norm_sub_lt {a b : ℂ} (hb : b.im = 0) (hab : ‖a - b‖ < ‖b‖) :
    (0 < a.re ∧ 0 < b.re) ∨ (a.re < 0 ∧ b.re < 0) := by
  have hBReal : b = (b.re : ℂ) := Complex.ext rfl (by simp [hb])
  have hb' : ‖b‖ = |b.re| := by
    conv_lhs => rw [hBReal]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : |a.re - b.re| < |b.re| := by
    calc |a.re - b.re| = |(a - b).re| := by rw [Complex.sub_re]
      _ ≤ ‖a - b‖ := Complex.abs_re_le_norm _
      _ < ‖b‖ := hab
      _ = |b.re| := hb'
  rcases lt_trichotomy b.re 0 with h | h | h
  · rw [abs_of_neg h] at h1
    have := (abs_lt.mp h1).2
    exact Or.inr ⟨by linarith, h⟩
  · rw [h, abs_zero] at h1
    exact absurd h1 (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos h] at h1
    have := (abs_lt.mp h1).1
    exact Or.inl ⟨by linarith, h⟩

private theorem two_le_gap_bound (d h : ℕ) : 2 ≤ expHeightBound d h := by
  unfold expHeightBound
  have := Nat.one_le_pow (d * (4 * h + 1)) 3 (by norm_num)
  omega

variable {K : Type} [Field K] [NumberField K]

private theorem nondominant_sum_norm_le (hNormSeparation : EmbeddingNormSeparation) (hHeightBounds3 : BasicScalarHeightBounds)
    (σ : K →+* ℂ) (τ : K →+* K) (hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) {n h : ℕ}
    (α e : Fin n → K) (hα0 : ∀ s, α s ≠ 0) (hAlphaHeightLe : ∀ s, scalarHeight (α s) ≤ h)
    (hEHeightLe : ∀ s, scalarHeight (e s) ≤ h) {R : ℝ} (s₀ : Fin n) (hs₀ : ‖σ (α s₀)‖ = R)
    (hR : ∀ s, ‖σ (α s)‖ ≤ R) (m : ℕ) :
    ‖∑ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R), σ (e s) * σ (α s) ^ m‖ ≤
      n * (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
        ((1 - 1 / (expHeightBound (Module.finrank ℚ K) h : ℝ)) * R) ^ m) := by
  have hG : (1 : ℝ) ≤ expHeightBound (Module.finrank ℚ K) h := by
    exact_mod_cast Nat.le_of_succ_le (two_le_gap_bound _ h)
  have hGapFactorNonneg : 0 ≤ 1 - 1 / (expHeightBound (Module.finrank ℚ K) h : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hG
  have hRNonneg16 : 0 ≤ R := hs₀ ▸ norm_nonneg _
  have hOffRadius : ∀ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R),
      ‖σ (e s) * σ (α s) ^ m‖ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * h) *
        ((1 - 1 / (expHeightBound (Module.finrank ℚ K) h : ℝ)) * R) ^ m := by
    intro s hs
    have hs' : ¬ ‖σ (α s)‖ = R := (Finset.mem_filter.mp hs).2
    have hlt : ‖σ (α s)‖ < ‖σ (α s₀)‖ := hs₀ ▸ lt_of_le_of_ne (hR s) hs'
    have hLAuxApplied := hNormSeparation K σ τ hστ (α s) (α s₀) h (hα0 s) (hα0 s₀) (hAlphaHeightLe s) (hAlphaHeightLe s₀) hlt
    rw [hs₀] at hLAuxApplied
    rw [norm_mul, norm_pow]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) hLAuxApplied m) (by positivity)
      (Real.exp_pos _).le
    exact ((hHeightBounds3 K).2.2.2.2.2 σ (e s)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hEHeightLe s) (Nat.cast_nonneg _)))
  have hcard : ((Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R)).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  calc _ ≤ ∑ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R), ‖σ (e s) * σ (α s) ^ m‖ :=
        norm_sum_le _ _
    _ ≤ (Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R)).card •
          (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
            ((1 - 1 / (expHeightBound (Module.finrank ℚ K) h : ℝ)) * R) ^ m) :=
        Finset.sum_le_card_nsmul _ _ _ hOffRadius
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem dominant_sum_norm_lower_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (hFormHeightComp : FormHeightComparisonSpec)
    (hExpSumBounds : InfinitePlaceExponentialSumBounds A) (σ : K →+* ℂ) {n h D : ℕ} (α e : Fin n → K)
    (hα : hasNondegenerateBases α) (he0 : ∀ s, e s ≠ 0) (hAlphaHeightLe : ∀ s, scalarHeight (α s) ≤ h)
    (hEHeightLe : ∀ s, scalarHeight (e s) ≤ h) (hD : Real.log |(discr K : ℝ)| ≤ D) {R : ℝ}
    (s₀ : Fin n) (hs₀ : ‖σ (α s₀)‖ = R) (t A' : ℕ)
    (hA' : ∀ k ≤ n, A k 0 (Module.finrank ℚ K) t ≤ A') (m : ℕ)
    (hm : (A' : ℝ) * (1 + 2 * n * h + D) ≤ m) :
    R ^ m * Real.exp (-((Module.finrank ℚ K : ℝ) * h + m * ((n * h : ℝ) / (t + 1)))) ≤
      ‖modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m‖ := by
  have hRNonneg16 : 0 ≤ R := hs₀ ▸ norm_nonneg _
  have hmem : s₀ ∈ Finset.univ.filter (fun s => ‖σ (α s)‖ = R) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩
  have hcard : 1 ≤ (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card :=
    Finset.card_pos.mpr ⟨s₀, hmem⟩
  have hCardLe : (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  rcases Nat.lt_or_ge 1 (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card with h2 | h1
  ·
    obtain ⟨ι, hι, hsum, i₀, hi₀⟩ : ∃ ι : Fin (Finset.univ.filter
        (fun s => ‖σ (α s)‖ = R)).card → Fin n, Function.Injective ι ∧
        (∀ f : Fin n → ℂ, ∑ j, f (ι j) = ∑ s ∈ Finset.univ.filter
          (fun s => ‖σ (α s)‖ = R), f s) ∧ ∃ i₀, ι i₀ = s₀ := by
      refine ⟨fun j => ((Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).equivFin.symm j : Fin n),
        fun i j hij => (Finset.equivFin _).symm.injective (Subtype.ext hij), fun f => ?_,
        (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).equivFin ⟨s₀, hmem⟩, by simp⟩
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)) f]
      exact Equiv.sum_comp (Finset.equivFin _).symm (fun x => f x.1)
    have hnr : hasNondegenerateBases (fun j => α (ι j)) :=
      ⟨fun j => hα.1 _, fun i j hij => hα.2 _ _ (hι.ne hij)⟩
    have hConstDeg : ∀ j, (Polynomial.C (e (ι j))).natDegree ≤ 0 :=
      fun j => (Polynomial.natDegree_C _).le
    have hP : ∀ j, formHeight2 (fun i : Fin (0 + 1) => (Polynomial.C (e (ι j))).coeff i) =
        scalarHeight (e (ι j)) := by
      intro j
      unfold scalarHeight
      congr 1
      funext i
      fin_cases i
      simp
    have hUniformBound19 : ∀ x : Fin (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card → K,
        (∀ j, scalarHeight (x j) ≤ h) → ∑ j, scalarHeight (x j) ≤ n * h := by
      intro x hx
      calc ∑ j, scalarHeight (x j) ≤ ∑ _j : Fin (Finset.univ.filter
            (fun s => ‖σ (α s)‖ = R)).card, (h : ℝ) := Finset.sum_le_sum fun j _ => hx j
        _ = (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card * h := by simp
        _ ≤ n * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hCardLe) (Nat.cast_nonneg _)
    obtain ⟨hF, hg⟩ := hFormHeightComp K _ (fun j => α (ι j))
    have hFTrans := hF.trans (hUniformBound19 _ fun j => hAlphaHeightLe _)
    have hrec : exponentialPolynomialHeight 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) =
        formHeight2 (fun j => α (ι j)) + ∑ j, scalarHeight (e (ι j)) := by
      unfold exponentialPolynomialHeight
      congr 1
      exact Finset.sum_congr rfl fun j _ => hP j
    have hACond : (A (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card 0
        (Module.finrank ℚ K) t : ℝ) *
          (1 + exponentialPolynomialHeight 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) +
            Real.log |(discr K : ℝ)|) ≤ m := by
      have hX : 1 + exponentialPolynomialHeight 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) +
          Real.log |(discr K : ℝ)| ≤ 1 + 2 * n * h + D := by
        rw [hrec]
        linarith [hUniformBound19 _ fun j => hEHeightLe (ι j)]
      calc _ ≤ (A (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card 0 (Module.finrank ℚ K) t : ℝ) *
            (1 + 2 * n * h + D) :=
            mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
        _ ≤ (A' : ℝ) * (1 + 2 * n * h + D) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hA' _ hCardLe) (by positivity)
        _ ≤ m := hm
    have hGrowth := hExpSumBounds _ 0 (Module.finrank ℚ K) t h2 K rfl (fun j => α (ι j))
      (fun j => Polynomial.C (e (ι j))) hnr hConstDeg m hACond (InfinitePlace.mk σ) i₀
      (by rw [Polynomial.eval_C]; exact he0 _)
    have hV : ∑ j, σ (e (ι j)) * σ (α (ι j)) ^ m =
        modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m := by
      unfold modulusLayerSum
      exact hsum fun s => σ (e s) * σ (α s) ^ m
    simp only [InfinitePlace.apply, Polynomial.eval_C, map_sum, map_mul, map_pow] at hGrowth
    rw [hV, hi₀, hs₀] at hGrowth
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hRNonneg16 _)) hGrowth
    have hgn : absoluteLogProjectiveHeight (fun j => α (ι j)) ≤ n * h := hg.trans hFTrans
    have h3 : 1 / ((t : ℝ) + 1) * m * absoluteLogProjectiveHeight (fun j => α (ι j)) ≤ 1 / ((t : ℝ) + 1) * m * (n * h) :=
      mul_le_mul_of_nonneg_left hgn (by positivity)
    have h4 : 1 / ((t : ℝ) + 1) * m * (n * h) = m * ((n * h : ℝ) / (t + 1)) := by ring
    have h5 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * h := by positivity
    linarith
  ·
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm h1 hcard)
    have hAEq : a = s₀ := by
      rw [ha] at hmem
      exact (Finset.mem_singleton.mp hmem).symm
    subst hAEq
    have hV : modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m = σ (e a) * σ (α a) ^ m := by
      unfold modulusLayerSum
      rw [ha, Finset.sum_singleton]
    rw [hV, norm_mul, norm_pow, hs₀, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hRNonneg16 _)
    refine le_trans (Real.exp_le_exp.mpr ?_) (exp_neg_degree_mul_height_le_norm K σ (e a) (he0 a))
    have h3 : (Module.finrank ℚ K : ℝ) * formHeight2 ![e a] ≤ (Module.finrank ℚ K : ℝ) * h :=
      mul_le_mul_of_nonneg_left (hEHeightLe a) (Nat.cast_nonneg _)
    have h4 : (0 : ℝ) ≤ m * ((n * h : ℝ) / (t + 1)) := by positivity
    linarith

theorem power_sum_sign_comparison : DominantSignAgreementReduction := by
  intro A hNormSeparation hAux2 hHeightBounds3 hRestrictBound3 hExpSumBounds K _ _ σ τ hστ n h D α e hα he0 hAlphaHeightLe hEHeightLe hD hE R hR7 hRBound2
    m hm
  obtain ⟨s₀, hs₀⟩ := hR7
  have hz : Function.Injective fun s => σ (α s) := by
    intro i j hij
    by_contra hNonzero
    have hij' : α i = α j := σ.injective hij
    apply hα.2 i j hNonzero 1 one_pos
    rw [hij', div_self (hα.1 j), one_pow]
  have hRealized := hAux2 n _ _ hz hE R m
  refine ⟨hRealized, ?_⟩
  apply same_sign_of_norm_sub_lt hRealized
  rw [power_sum_eq_radius_sum_add_rest _ _ R m, add_sub_cancel_left]
  have hRPos : 0 < R := hs₀ ▸ norm_pos_iff.mpr ((map_ne_zero σ).mpr (hα.1 s₀))
  have hExpBound := two_le_gap_bound (Module.finrank ℚ K) h
  obtain ⟨G, hGEq⟩ : ∃ G : ℝ, G = expHeightBound (Module.finrank ℚ K) h := ⟨_, rfl⟩
  have hTwoLeG : 2 ≤ G := by rw [hGEq]; exact_mod_cast hExpBound
  have hA' : ∀ k ≤ n, A k 0 (Module.finrank ℚ K)
      (2 * expHeightBound (Module.finrank ℚ K) h * n * h) ≤ (Finset.range (n + 1)).sup
        (fun n' => A n' 0 (Module.finrank ℚ K)
          (2 * expHeightBound (Module.finrank ℚ K) h * n * h)) :=
    fun k hk => Finset.le_sup (f := fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * expHeightBound (Module.finrank ℚ K) h * n * h))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hm1 : (Finset.range (n + 1)).sup (fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * expHeightBound (Module.finrank ℚ K) h * n * h)) * (1 + 2 * n * h + D) ≤ m :=
    le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hm
  have hBoundLt : 2 * expHeightBound (Module.finrank ℚ K) h * (n + 2 * Module.finrank ℚ K * h) + 1
      ≤ m := le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 1) hm
  set S := (Finset.range (n + 1)).sup (fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * expHeightBound (Module.finrank ℚ K) h * n * h)) with hS
  clear_value S
  have hScaledLeM : (S : ℝ) * (1 + 2 * n * h + D) ≤ m := by
    exact_mod_cast hm1
  have hGrowthLeM : 2 * G * (n + 2 * (Module.finrank ℚ K : ℝ) * h) + 1 ≤ m := by
    rw [hGEq]
    exact_mod_cast hBoundLt
  have hLowerEst := dominant_sum_norm_lower_bound A hRestrictBound3 hExpSumBounds σ α e hα he0 hAlphaHeightLe hEHeightLe hD s₀ hs₀ _ _ hA' m hScaledLeM
  have hUpperEst := nondominant_sum_norm_le hNormSeparation hHeightBounds3 σ τ hστ α e hα.1 hAlphaHeightLe hEHeightLe s₀ hs₀ hRBound2 m
  rw [← hGEq] at hUpperEst
  have ht : (((2 * expHeightBound (Module.finrank ℚ K) h * n * h : ℕ) : ℝ)) = 2 * G * n * h := by
    rw [hGEq]
    push_cast
    ring
  rw [ht] at hLowerEst
  refine lt_of_le_of_lt hUpperEst (lt_of_lt_of_le ?_ hLowerEst)
  have hPositive3 : 0 < G := by linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := Fin.pos s₀
    exact_mod_cast this
  have hq : (n * h : ℝ) / (2 * G * n * h + 1) ≤ 1 / (2 * G) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hMulLe : (m : ℝ) * ((n * h : ℝ) / (2 * G * n * h + 1)) ≤ m / (2 * G) := by
    calc (m : ℝ) * ((n * h : ℝ) / (2 * G * n * h + 1)) ≤ m * (1 / (2 * G)) :=
          mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
      _ = m / (2 * G) := by ring
  have hNLt : (n : ℝ) + 2 * ((Module.finrank ℚ K : ℝ) * h) < m / (2 * G) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hHalfSplit : (m : ℝ) / G = m / (2 * G) + m / (2 * G) := by
    field_simp
    ring
  have hExpLt : (n : ℝ) + (Module.finrank ℚ K : ℝ) * h - m / G <
      -((Module.finrank ℚ K : ℝ) * h + m * ((n * h : ℝ) / (2 * G * n * h + 1))) := by
    linarith
  have hNonneg : 0 ≤ 1 - 1 / G := by
    rw [sub_nonneg, div_le_one hPositive3]
    linarith
  have hPowLeExp : (1 - 1 / G) ^ m ≤ Real.exp (-(m / G)) := by
    calc (1 - 1 / G) ^ m ≤ Real.exp (-(1 / G)) ^ m :=
          pow_le_pow_left₀ hNonneg (Real.one_sub_le_exp_neg _) m
      _ = Real.exp (-(m / G)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  calc (n : ℝ) * (Real.exp ((Module.finrank ℚ K : ℝ) * h) * ((1 - 1 / G) * R) ^ m)
      ≤ Real.exp n * (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
          (Real.exp (-(m / G)) * R ^ m)) := by
        rw [mul_pow]
        refine mul_le_mul hn (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hPowLeExp (pow_nonneg hRPos.le _)) (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
    _ = R ^ m * Real.exp (n + (Module.finrank ℚ K : ℝ) * h - m / G) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
        ring
    _ < R ^ m * Real.exp (-((Module.finrank ℚ K : ℝ) * h +
          m * ((n * h : ℝ) / (2 * G * n * h + 1)))) :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hExpLt) (pow_pos hRPos m)

end ArithmeticCore.Roth2.Subspace2
