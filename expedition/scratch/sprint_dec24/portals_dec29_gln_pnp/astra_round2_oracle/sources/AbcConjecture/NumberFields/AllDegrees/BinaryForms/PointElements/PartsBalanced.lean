import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Statement
import AbcConjecture.NumberFields.FieldSide.PrimeClassSplitting
import AbcConjecture.NumberFields.FieldSide.HouseCalculus

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open NumberField Module AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcFoundations.WittJets.PrimeClasses (ex)
open scoped nonZeroDivisors

namespace PartsBalanced
variable {F : Type} [Field F] [NumberField F]

theorem logHouse_le_log_of_place_le (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    lh x ≤ Real.log B := by
  have hh : house (x : F) ≤ B := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  exact Real.log_le_log (by positivity) (max_le hB hh)

theorem place_le_exp_logHouse (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (lh x) := by
  rw [lh, Real.exp_log (by positivity), ← InfinitePlace.norm_embedding_eq]
  exact (AbcNumberFields.F.HouseCalculusAux.nle _ _).trans (le_max_right _ _)

theorem absNorm_le_of_places (x : 𝓞 F) {B : ℝ} (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ B ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (((Algebra.norm ℤ x : ℤ) : ℚ)) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← h1, Rat.cast_abs, Rat.cast_intCast]
  rw [h3, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => pow_le_pow_left₀ (by positivity) (h w) _

theorem exists_balanced (hB : BalancedElement) (hC : CoverFacts) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧ (∀ w : InfinitePlace F, 1 ≤ w (u : F)) ∧
      lh u ≤ coverLog F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * coverLog F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ coverRadius F := (hC F).2.1
  have hNI : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 hNI
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 hNI
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with ht_def
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have ht1 : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, hvI, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd]; simp)
  obtain ⟨u, huI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hvI
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have hup : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * coverRadius F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * coverRadius F * t := by nlinarith
  have hlog3 : Real.log (3 * coverRadius F * t) = coverLog F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', ht_def, Real.log_rpow hN, coverLog]
    ring
  have hsp : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 huI
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 hsp
  have hub : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact hub (by rw [hm, Ideal.mul_bot])
  have hNm : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, hw1, hlog3 ▸ logHouse_le_log_of_place_le u hB1 hup, hNm, ?_⟩
  have hnorm := absNorm_le_of_places u hup
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * coverRadius F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * coverRadius F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 hNm) hm'
    _ = finrank ℚ F * coverLog F := by rw [Real.log_pow, coverLog]

omit [NumberField F] in
theorem one_le_place_prod {ι : Type} [Fintype ι] (w : InfinitePlace F) (u : ι → 𝓞 F) (k : ι → ℕ)
    (h : ∀ j, 1 ≤ w (u j : F)) : 1 ≤ w ((∏ j, u j ^ k j : 𝓞 F) : F) := by
  push_cast
  rw [map_prod]
  exact Finset.one_le_prod₀ fun j _ => by rw [map_pow]; exact one_le_pow₀ (h j)

end PartsBalanced

open PartsBalanced in
theorem partsBalanced : BalancedElement → AbcNumberFields.F.Sorting → CoverFacts → LogNormLaws → PartsBalanced := by
  intro hB hS hC hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hℓ : 0 ≤ coverLog F := Real.log_nonneg (by linarith [(hC F).2.1])
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := hS F r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (AbcFoundations.WittJets.PrimeClasses.ex_mem (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := by
    intro j hj
    apply hyb
    have h : U j ^ ex r j ∣ Ideal.span {y} :=
      (Finset.dvd_prod_of_mem (fun i => U i ^ ex r i) (Finset.mem_univ j)).trans hdvd
    rw [hj, ← Ideal.zero_eq_bot, zero_pow (by have := hex j; omega), zero_dvd_iff] at h
    rw [h, Ideal.zero_eq_bot]
  have hUpos : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  have hUl : ∀ j, 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := fun j =>
    Real.log_nonneg (Nat.one_le_cast.2 (hUpos j))
  choose u m hu0 hum hw1 hlh hm0 hmd using fun j => exists_balanced hB hC (U j) (hU j)
  have hNy : Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ) = finrank ℚ F * logNorm y := by
    rw [← AbcNumberFields.F.lNm_eq]
    exact (hL F y y hy hy).2.2.2.2
  have hAy : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ finrank ℚ F * logNorm y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) :=
      Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j :=
      Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (hUpos j)) _
    rw [← hNy]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (hUpos j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  have hsum : ((∑ j, ex r j : ℕ) : ℝ) ≤ (r : ℝ) ^ 4 := by exact_mod_cast AbcNumberFields.F.sum_ex_le_pow_four hr
  set m' : Ideal (𝓞 F) := ∏ j, m j ^ ex r j with hm'_def
  have hm'pos : 0 < Ideal.absNorm m' := by
    rw [hm'_def, map_prod]
    exact Finset.prod_pos fun j _ => by rw [map_pow]; exact pow_pos (hm0 j) _
  have hm'b : m' ≠ ⊥ := by rw [ne_eq, ← Ideal.absNorm_eq_zero_iff]; omega
  have hm'l : Real.log (Ideal.absNorm m' : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F * coverLog F) := by
    have hlog : Real.log (Ideal.absNorm m' : ℝ) = ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [hm'_def, map_prod]
      push_cast
      rw [Real.log_prod (fun j _ => by rw [map_pow]; exact_mod_cast (pow_pos (hm0 j) _).ne')]
      simp only [map_pow, Nat.cast_pow, Real.log_pow]
    rw [hlog]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * coverLog F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmd j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * coverLog F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (mul_nonneg hd.le hℓ)
  obtain ⟨n₀, mm, hn0, hn0m, -, hlhn, -, -⟩ := exists_balanced hB hC m' hm'b
  have hlhn' : lh n₀ ≤ ((r : ℝ) ^ 4 + 1) * coverLog F := by
    have : Real.log (Ideal.absNorm m' : ℝ) / finrank ℚ F ≤ (r : ℝ) ^ 4 * coverLog F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  have hspan : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * m' := by
    rw [← Ideal.prod_span_singleton, hm'_def, ← Finset.prod_mul_distrib]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow]
  have hdvd' : (∏ j, u j ^ ex r j) ∣ n₀ * y := by
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd, hspan, ← Ideal.span_singleton_mul_span_singleton,
      mul_comm (Ideal.span {n₀})]
    exact mul_dvd_mul hdvd (by rw [hn0m]; exact dvd_mul_right _ _)
  obtain ⟨y', hy'⟩ := hdvd'
  have hwy' : ∀ w : InfinitePlace F, w (y' : F) ≤ Real.exp (lh n₀) * Real.exp (lh y) := by
    intro w
    have hP := one_le_place_prod w u (fun j => ex r j) fun j => hw1 j w
    have he : w (n₀ : F) * w (y : F) = w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := by
      calc w (n₀ : F) * w (y : F) = w ((n₀ * y : 𝓞 F) : F) := by rw [← map_mul w]; rfl
        _ = w (((∏ j, u j ^ ex r j) * y' : 𝓞 F) : F) := by rw [hy']
        _ = _ := by rw [← map_mul w]; rfl
    have hy0 : 0 ≤ w (y' : F) := apply_nonneg w _
    calc w (y' : F) ≤ w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := le_mul_of_one_le_left hy0 hP
      _ = w (n₀ : F) * w (y : F) := he.symm
      _ ≤ _ := mul_le_mul (place_le_exp_logHouse w n₀) (place_le_exp_logHouse w y) (apply_nonneg w _) (Real.exp_pos _).le
  have hlhy' : lh y' ≤ lh n₀ + lh y := by
    have h := logHouse_le_log_of_place_le y' (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (AbcNumberFields.F.houseCalculus F n₀ 0).2.2.2.1) (Real.one_le_exp (AbcNumberFields.F.houseCalculus F y 0).2.2.2.1)) hwy'
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
  have hUy : ∀ j, Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F ≤ logNorm y := by
    intro j
    rw [div_le_iff₀ hd, mul_comm]
    refine le_trans ?_ hAy
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hUl i)) (Finset.mem_univ j))
    exact le_mul_of_one_le_left (hUl j) (Nat.one_le_cast.2 (hex j))
  have hψ0 : (∏ j, u j ^ (ex r j - 1)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hu0 j)
  refine ⟨u, n₀, y', hn0, hu0, hy', hlhn', ?_, fun j => (hlh j).trans (by linarith [hUy j]), ?_, ?_, fun w j => hw1 j w⟩
  · linarith [(AbcNumberFields.F.houseCalculus F y 0).2.2.2.1]
  · refine (AbcNumberFields.F.logHouse_prod_pow_le AbcNumberFields.F.houseCalculus Finset.univ u (fun j => ex r j - 1)).trans ?_
    have hj : ∀ j, ((ex r j - 1 : ℕ) : ℝ) * lh (u j) ≤
        (ex r j : ℝ) * coverLog F + (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F := by
      intro j
      have hb : 0 ≤ coverLog F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F :=
        add_nonneg hℓ (div_nonneg (hUl j) hd.le)
      have hk : ((ex r j - 1 : ℕ) : ℝ) ≤ ex r j := by exact_mod_cast Nat.sub_le _ _
      calc ((ex r j - 1 : ℕ) : ℝ) * lh (u j)
          ≤ ((ex r j - 1 : ℕ) : ℝ) * (coverLog F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ (ex r j : ℝ) * (coverLog F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_right hk hb
        _ = _ := by ring
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    have h1 : (∑ j, (ex r j : ℝ)) * coverLog F ≤ (r : ℝ) ^ 4 * coverLog F :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) hℓ
    have h2 : (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F ≤ logNorm y := by
      rw [div_le_iff₀ hd, mul_comm]; exact hAy
    linarith
  · have hF : AbcNumberFields.F.logNorm (∏ j, u j ^ (ex r j - 1)) = finrank ℚ F * logNorm (∏ j, u j ^ (ex r j - 1)) :=
      (hL F _ _ hψ0 hψ0).2.2.2.2
    have hG : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ) ≤
        AbcNumberFields.F.logNorm (∏ j, u j ^ (ex r j - 1)) := by
      rw [AbcNumberFields.F.lNm_prod u (fun j => ex r j - 1) hu0]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Nat.cast_sub (hex j), Nat.cast_one]
      have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
      have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
      have hlu : Real.log (Ideal.absNorm (U j) : ℝ) ≤ AbcNumberFields.F.logNorm (u j) := by
        rw [AbcNumberFields.F.lNm_eq, hum j, map_mul, Nat.cast_mul,
          Real.log_mul (Nat.cast_pos.2 (hUpos j)).ne' (Nat.cast_pos.2 (hm0 j)).ne']
        linarith
      exact mul_le_mul_of_nonneg_left hlu (by linarith)
    have key := hineq.trans (hG.trans hF.le)
    rw [hNy] at key
    have e : (1 - 2 / (r : ℝ)) * logNorm y - AbcNumberFields.F.logRad (Ideal.span {y}) / finrank ℚ F =
        ((1 - 2 / (r : ℝ)) * (finrank ℚ F * logNorm y) - AbcNumberFields.F.logRad (Ideal.span {y})) / finrank ℚ F := by
      field_simp
    rw [e, div_le_iff₀ hd]
    linarith

end AbcNumberFields.DegreeFree.Form.Data
