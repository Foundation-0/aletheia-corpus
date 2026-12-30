import AbcConjecture.NumberFields.FieldSide.Statements
import AbcConjecture.NumberFields.UniformInequality.RelationBounds

noncomputable section
namespace AbcNumberFields.F
open NumberField Module AbcNumberFields.UniformInequality
open AbcFoundations.WittJets.PrimeClasses (ex)

section SplitAux
variable {F : Type} [Field F] [NumberField F]

theorem lNm_eq (x : 𝓞 F) : logNorm x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold logNorm
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem absNorm_prod {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]

theorem lNm_prod {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    logNorm (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * logNorm (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [lNm_eq, absNorm_prod]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, lNm_eq]

theorem sum_range_succ_mul_two (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem sum_ex_le_pow_four {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := sum_range_succ_mul_two (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have h6 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem logHouse_one_nonpos (hL : HouseCalculus) : lh (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [lp]

theorem logHouse_pow_le (hL : HouseCalculus) (x : 𝓞 F) (k : ℕ) : lh (x ^ k) ≤ k * lh x := by
  induction k with
  | zero => simpa using logHouse_one_nonpos hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]

theorem logHouse_prod_pow_le (hL : HouseCalculus) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    lh (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * lh (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using logHouse_one_nonpos hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, logHouse_pow_le hL (u a) (k a)]

theorem exists_prime_class_splitting_single (hM : MinkowskiUpper) (hL : HouseCalculus) (U : Ideal (𝓞 F)) (hU : U ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = U * m ∧
      lh u ≤ lD F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F ∧
      logNorm u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) ∧
      0 < Ideal.absNorm m ∧ Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * lD F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hlD : 0 ≤ lD F := by linarith [one_le_logDiscriminantSize F]
  have hNU : 0 < Ideal.absNorm U := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm U := Nat.cast_pos.2 hNU
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm U := Nat.one_le_cast.2 hNU
  let t : ℝ := (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / finrank ℚ F)
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have ht1 : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm U := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨u, huU, hu0, hw⟩ := hM F U hU (fun _ => t) (fun _ => ht) (by
    show (Ideal.absNorm U : ℝ) ≤ ∏ w : InfinitePlace F, t ^ w.mult
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd])
  have hh : house (u : F) ≤ Real.exp (lD F) * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have hlh : lh u ≤ lD F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
    unfold lh
    calc Real.log (max 1 (house (u : F))) ≤ Real.log (Real.exp (lD F) * t) :=
          Real.log_le_log (by positivity)
            (max_le (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hlD) ht1) hh)
      _ = lD F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
          rw [Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp, Real.log_rpow hN]
          ring
  have hsp : Ideal.span {u} ≤ U := (Ideal.span_singleton_le_iff_mem _).2 huU
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 hsp
  have hub : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact hub (by rw [hm, Ideal.mul_bot])
  have hNm : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hsplit : logNorm u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) := by
    rw [lNm_eq, hm, map_mul, Nat.cast_mul, Real.log_mul hN.ne' (Nat.cast_pos.2 hNm).ne']
  refine ⟨u, m, hu0, hm, hlh, hsplit, hNm, ?_⟩
  have h1 := ((hL F u 0).2.2.2.2.2.1 hu0).2
  have h2 : (finrank ℚ F : ℝ) * lh u ≤ finrank ℚ F * lD F + Real.log (Ideal.absNorm U : ℝ) := by
    calc (finrank ℚ F : ℝ) * lh u
        ≤ (finrank ℚ F : ℝ) * (lD F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F) :=
          mul_le_mul_of_nonneg_left hlh hd.le
      _ = _ := by field_simp
  linarith

end SplitAux

theorem splitOf : SplitOf := by
  intro hS hM hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hlD : 0 ≤ lD F := by linarith [one_le_logDiscriminantSize F]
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
  choose u m hu0 hum hlh hlN hm0 hmd using fun j => exists_prime_class_splitting_single hM hL (U j) (hU j)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ j, ((Ideal.absNorm (m j) : ℕ) : ℤ) ^ ex r j := ⟨_, rfl⟩
  have hspan : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * ∏ j, m j ^ ex r j := by
    rw [← Ideal.prod_span_singleton]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow, Finset.prod_mul_distrib]
  have hmem : (n : 𝓞 F) * y ∈ Ideal.span {∏ j, u j ^ ex r j} := by
    rw [hspan, mul_comm]
    apply Ideal.mul_mem_mul
    · rw [hn]
      push_cast
      exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
    · exact (Ideal.dvd_iff_le.1 hdvd) (Ideal.mem_span_singleton_self y)
  obtain ⟨y₂, hy₂⟩ := Ideal.mem_span_singleton'.1 hmem
  have hAy : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ logNorm y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) :=
      Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j :=
      Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (hUpos j)) _
    rw [lNm_eq]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (hUpos j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  refine ⟨u, n, y₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne')
  · have hlog : Real.log |(n : ℝ)| = ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [hn]
      push_cast
      rw [abs_of_nonneg (by positivity),
        Real.log_prod (fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne'))]
      simp only [Real.log_pow]
    rw [hlog]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * lD F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmd j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * lD F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * (finrank ℚ F * lD F) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast sum_ex_le_pow_four hr) (mul_nonneg hd.le hlD)
      _ = _ := by push_cast; ring
  · rw [← hy₂, mul_comm]
  · intro k hk
    have hyh : logNorm y ≤ finrank ℚ F * lh y := ((hL F y 0).2.2.2.2.2.1 hy).2
    refine (logHouse_prod_pow_le hL Finset.univ u k).trans ?_
    have hj : ∀ j, (k j : ℝ) * lh (u j) ≤
        (ex r j : ℝ) * (lD F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) := by
      intro j
      have hl0 : 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (hUpos j))
      calc (k j : ℝ) * lh (u j)
          ≤ k j * (lD F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk j) (add_nonneg hlD (div_nonneg hl0 hd.le))
    have hq : logNorm y / finrank ℚ F ≤ lh y := by rw [div_le_iff₀ hd]; linarith
    calc ∑ j, (k j : ℝ) * lh (u j)
        ≤ ∑ j, (ex r j : ℝ) * (lD F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = ((∑ j, ex r j : ℕ) : ℝ) * lD F +
            (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F := by
          push_cast
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * lD F + logNorm y / finrank ℚ F :=
          add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast sum_ex_le_pow_four hr) hlD)
            (div_le_div_of_nonneg_right hAy hd.le)
      _ ≤ lh y + (r : ℝ) ^ 4 * lD F := by push_cast; linarith
  · have hpr := lNm_prod u (fun j => ex r j - 1) hu0
    rw [hpr]
    rw [lNm_eq y]
    refine hineq.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Nat.cast_sub (hex j), Nat.cast_one]
    have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
    have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
    exact mul_le_mul_of_nonneg_left (by rw [hlN j]; linarith) (by linarith)

end AbcNumberFields.F
