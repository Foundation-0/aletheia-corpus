/- Reading edition
Bounds the multiplicative height of a tuple by the product of individual heights to clear
denominators while controlling logarithmic houses of the denominator and numerators.
-/

import P.NumberFields.C.CurveHeightAndGoodReductionStatements
import P.NumberFields.T.TwoSidedFractionalIdealPlaceBounds
import P.NumberFields.N.NumberFieldHeightRecursionProperties

namespace ArithmeticCore.NumberFields
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination Module
open scoped nonZeroDivisors

section Helpers
variable {F : Type} [Field F] [NumberField F]

private lemma house_le_of_forall_infinite_place2 (α : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w α ≤ B) :
    house α ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w α).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

omit [NumberField F] in
private lemma infinite_place_nat_cast8 (w : InfinitePlace F) (k : ℕ) : w (k : F) = k := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply, map_natCast, Complex.norm_natCast]

private lemma log_house_le_of_house_le_exp6 (v : 𝓞 F) {b : ℝ} (hb : 0 ≤ b) (h : house (v : F) ≤ Real.exp b) :
    logHouse v ≤ b := by
  unfold logHouse
  rw [← Real.log_exp b]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le (Real.one_le_exp hb) h)

private lemma log_three_mul_approx_const_le_twice_field : Real.log (3 * idealApproximationConstant F) ≤ 2 * fieldConstant2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hR := log_root_discriminant_nonneg F
  have hLogSix : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hsplit : Real.log (3 * idealApproximationConstant F) =
      Real.log 6 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
    unfold idealApproximationConstant
    rw [show 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) =
        6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [hsplit]
  unfold fieldConstant2
  nlinarith

private lemma mul_height_tuple_le_prod {ι : Type} (s : Finset ι) (x : ι → F) :
    Height.mulHeight (fun j : Option s => j.elim (1 : F) fun i => x i) ≤
      ∏ i : s, Height.mulHeight₁ (x i) := by
  classical
  let T : s → Fin 2 → F := fun i => ![1, x i]
  have hT : ∀ i, T i ≠ 0 := fun i h => by simpa [T] using congrFun h 0
  let g : Option s → (s → Fin 2) := fun j => j.elim (fun _ => 0) fun i a => if a = i then 1 else 0
  have hcomp : (fun j : Option s => j.elim (1 : F) fun i => x i) =
      (fun I : s → Fin 2 => ∏ a, T a (I a)) ∘ g := by
    funext j
    cases j with
    | none => simp [g, T]
    | some i =>
      simp only [Function.comp, g, T, Option.elim]
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
  rw [hcomp]
  refine (Height.mulHeight_comp_le g _).trans (le_of_eq ?_)
  rw [Height.mulHeight_fun_prod_eq hT]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Height.mulHeight₁_eq_mulHeight, Height.mulHeight_swap]

end Helpers

theorem exists_bounded_common_denominator5 : IntegralScalingEstimates := by
  intro F _ _ ι s x
  classical
  set d : ℕ := finrank ℚ F with hd
  have hDPos2 : 0 < d := Module.finrank_pos
  have hden : ∀ i, ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : F) * x i) := fun i => by
    obtain ⟨n, hn, -, h⟩ := NumberField.exists_nat_le_mulHeight₁ (x i)
    exact ⟨n, hn, h⟩
  choose n hn hint using hden
  set D : ℕ := ∏ i ∈ s, n i with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hn i
  have hDPosReal : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  have hDF : (D : F) ≠ 0 := by exact_mod_cast hD0
  let b : ι → 𝓞 F := fun i => ⟨(n i : F) * x i, hint i⟩
  let a : ι → 𝓞 F := fun i => ((∏ j ∈ s.erase i, n j : ℕ) : 𝓞 F) * b i
  have ha : ∀ i ∈ s, ((a i : 𝓞 F) : F) = (D : F) * x i := fun i hi => by
    have hb : ((b i : 𝓞 F) : F) = (n i : F) * x i := rfl
    simp only [a]
    push_cast
    exact (congrArg (fun y => (∏ j ∈ s.erase i, (n j : F)) * y) hb).trans
      (by rw [hD, ← Finset.mul_prod_erase s n hi]; push_cast; ring)
  let t : Option s → 𝓞 F := fun j => j.elim (D : 𝓞 F) fun i => a i
  have htNe0 : t ≠ 0 := fun h => hD0 (by simpa [t] using congrFun h none)
  have hTNone : ((t none : 𝓞 F) : F) = D := by simp [t]
  have hTSome : ∀ i : s, ((t (some i) : 𝓞 F) : F) = (D : F) * x i := fun i => ha i i.2
  have hfin := NumberField.absNorm_mul_finprod_finitePlace_eq_one htNe0
  set Φ : ℝ := ∏ᶠ v : FinitePlace F, ⨆ j, v ((t j : 𝓞 F) : F) with hΦ
  set M : InfinitePlace F → ℝ := fun w => ⨆ j, w ((t j : 𝓞 F) : F) with hM
  have hTLeM : ∀ w j, w ((t j : 𝓞 F) : F) ≤ M w := fun w j => Finite.le_ciSup_of_le j le_rfl
  have hDLeM : ∀ w, (D : ℝ) ≤ M w := fun w => by
    have h := hTLeM w none
    rwa [hTNone, infinite_place_nat_cast8] at h
  have hMPos : ∀ w, 0 < M w := fun w => hDPosReal.trans_le (hDLeM w)
  have hTNe : (fun j => ((t j : 𝓞 F) : F)) ≠ 0 := fun h => hDF (by simpa [hTNone] using congrFun h none)
  set H : ℝ := Height.mulHeight (fun j => ((t j : 𝓞 F) : F)) with hH
  have hHPos : 0 < H := Height.mulHeight_pos _
  have hHEq : H = (∏ w : InfinitePlace F, M w ^ w.mult) * Φ := NumberField.mulHeight_eq hTNe
  have hLogHLe : Real.log H / d ≤ ∑ i ∈ s, StatementData.ht (x i) := by
    have htx : (fun j => ((t j : 𝓞 F) : F)) = (D : F) • (fun j : Option s => j.elim (1 : F) fun i => x i) := by
      funext j
      cases j with
      | none => simp [hTNone]
      | some i => simp [hTSome i]
    have h1 : H ≤ ∏ i : s, Height.mulHeight₁ (x i) := by
      rw [hH, htx, Height.mulHeight_smul_eq_mulHeight _ hDF]
      exact mul_height_tuple_le_prod s x
    have h2 : Real.log H ≤ ∑ i ∈ s, Height.logHeight₁ (x i) := by
      refine (Real.log_le_log hHPos h1).trans (le_of_eq ?_)
      rw [Real.log_prod (fun i _ => Height.mulHeight₁_ne_zero _)]
      exact Finset.sum_coe_sort s (fun i => Height.logHeight₁ (x i))
    simp only [StatementData.ht, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
  set c : ℝ := Real.exp (Real.log H / d) with hc
  have hcd : c ^ d = H := by
    rw [hc, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0), Real.exp_log hHPos]
  set A : Ideal (𝓞 F) := Ideal.span (Set.range t) with hA
  have hANeBot : A ≠ ⊥ := fun h => by
    have hmem : t none ∈ A := Ideal.subset_span ⟨none, rfl⟩
    rw [h, Ideal.mem_bot] at hmem
    exact hDF (by rw [← hTNone, hmem]; simp)
  have hAF : (A : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 hANeBot
  set I : FractionalIdeal (𝓞 F)⁰ F :=
    (A : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.spanSingleton _ (D : F) with hI
  have hI0 : I ≠ 0 :=
    mul_ne_zero (inv_ne_zero hAF) (FractionalIdeal.spanSingleton_ne_zero_iff.2 hDF)
  have hPhiEq : Φ = ((A.absNorm : ℕ) : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hfin
  have hAbsNormEq3 : ((FractionalIdeal.absNorm I : ℚ) : ℝ) = (D : ℝ) ^ d * Φ := by
    rw [hI, map_mul, map_inv₀, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.absNorm_span_singleton,
      show (D : F) = algebraMap ℚ F (D : ℚ) by simp, Algebra.norm_algebraMap, hPhiEq]
    push_cast
    rw [abs_of_nonneg (by positivity), mul_comm]
  set placeBound : InfinitePlace F → ℝ := fun w => c * D / M w with hwAux
  have hGoodPos : ∀ w, 0 < placeBound w := fun w => div_pos (mul_pos (Real.exp_pos _) hDPosReal) (hMPos w)
  have hNormLe : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, placeBound w ^ w.mult := by
    have hP : 0 < ∏ w : InfinitePlace F, M w ^ w.mult := Finset.prod_pos fun w _ => pow_pos (hMPos w) _
    apply le_of_eq
    simp only [hwAux, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← hd, mul_pow,
      hcd, hHEq, hAbsNormEq3]
    field_simp
  obtain ⟨u, huMem, hu⟩ := small_ideal_element_of_approximation F I placeBound hI0 hGoodPos hNormLe
  have hIdealEq : I * (A : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton _ (D : F) := by
    rw [hI, mul_right_comm, inv_mul_cancel₀ hAF, one_mul]
  have hmem : ∀ j, ∃ z : 𝓞 F, (z : F) * D = u * ((t j : 𝓞 F) : F) := fun j => by
    have h1 : ((t j : 𝓞 F) : F) ∈ (A : FractionalIdeal (𝓞 F)⁰ F) :=
      (FractionalIdeal.mem_coeIdeal _).2 ⟨t j, Ideal.subset_span ⟨j, rfl⟩, rfl⟩
    have h2 := FractionalIdeal.mul_mem_mul huMem h1
    rw [hIdealEq, FractionalIdeal.mem_spanSingleton] at h2
    obtain ⟨z, hz⟩ := h2
    exact ⟨z, by rw [← hz, Algebra.smul_def]⟩
  set μ := idealApproximationConstant F with hμ
  have hu3 : ∀ w : InfinitePlace F, w u ≤ 3 * μ * c * D / M w := fun w => by
    have := (hu w).2
    simp only [hwAux] at this
    rw [mul_div_assoc] at this ⊢
    linarith [show 3 * μ * (c * D / M w) = 3 * μ * c * (D / M w) by ring]
  have hμ0 : 0 ≤ μ := by rw [hμ]; unfold idealApproximationConstant; positivity
  have hUTBound : ∀ j, ∀ w : InfinitePlace F, w (u * ((t j : 𝓞 F) : F)) ≤ 3 * μ * c * D := fun j w => by
    rw [map_mul]
    calc w u * w ((t j : 𝓞 F) : F) ≤ 3 * μ * c * D / M w * M w :=
          mul_le_mul (hu3 w) (hTLeM w j) (apply_nonneg _ _) ((apply_nonneg w u).trans (hu3 w))
      _ = 3 * μ * c * D := div_mul_cancel₀ _ (hMPos w).ne'
  obtain ⟨m, hm⟩ := hmem none
  rw [hTNone] at hm
  have hmEq : (m : F) = u := mul_right_cancel₀ hDF hm
  have hy : ∀ i ∈ s, ∃ z : 𝓞 F, (z : F) = (m : F) * x i := fun i hi => by
    obtain ⟨z, hz⟩ := hmem (some ⟨i, hi⟩)
    rw [hTSome] at hz
    exact ⟨z, mul_right_cancel₀ hDF (by rw [hz, hmEq]; ring)⟩
  choose! y hy using hy
  have hMulD : ∀ w : InfinitePlace F, ∀ z : F, w (z * D) = w z * D := fun w z => by
    rw [map_mul, infinite_place_nat_cast8]
  have hmBound : ∀ w : InfinitePlace F, w (m : F) ≤ 3 * μ * c := fun w => by
    have h := hUTBound none w
    rw [hTNone, ← hmEq, hMulD] at h
    exact le_of_mul_le_mul_right h hDPosReal
  have hyBound : ∀ i ∈ s, ∀ w : InfinitePlace F, w (y i : F) ≤ 3 * μ * c := fun i hi w => by
    have h := hUTBound (some ⟨i, hi⟩) w
    rw [hTSome, show u * ((D : F) * x i) = ((m : F) * x i) * D by rw [← hmEq]; ring, hMulD, ← hy i hi] at h
    exact le_of_mul_le_mul_right h hDPosReal
  have hMuPos : 0 < μ := by rw [hμ]; unfold idealApproximationConstant; positivity
  have hSumNonneg : 0 ≤ ∑ i ∈ s, StatementData.ht (x i) :=
    Finset.sum_nonneg fun i _ => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hFieldConstNonneg : 0 ≤ fieldConstant2 F := by
    have hOneLeFinrank : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    unfold fieldConstant2
    have := Real.log_nonneg hOneLeFinrank
    have := log_root_discriminant_nonneg F
    positivity
  have hB0 : 0 ≤ ∑ i ∈ s, StatementData.ht (x i) + 2 * fieldConstant2 F := by linarith
  have hConstLe : 3 * μ * c ≤ Real.exp (∑ i ∈ s, StatementData.ht (x i) + 2 * fieldConstant2 F) := by
    rw [hc, ← Real.exp_log (by positivity : (0 : ℝ) < 3 * μ), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [log_three_mul_approx_const_le_twice_field (F := F)])
  obtain ⟨somePlace⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine ⟨m, y, fun h0 => ?_, ?_, fun i hi => ⟨hy i hi, ?_⟩⟩
  · have h1 := (hu somePlace).1
    rw [← hmEq, h0] at h1
    simp only [map_zero] at h1
    linarith [mul_pos hMuPos (hGoodPos somePlace)]
  · exact log_house_le_of_house_le_exp6 m hB0 (house_le_of_forall_infinite_place2 _ fun w => (hmBound w).trans hConstLe)
  · exact log_house_le_of_house_le_exp6 (y i) hB0 (house_le_of_forall_infinite_place2 _ fun w => (hyBound i hi w).trans hConstLe)

end ArithmeticCore.NumberFields
