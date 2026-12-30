import AbcConjecture.NumberFields.FieldSide.Statements

noncomputable section
namespace AbcNumberFields.F
open NumberField Module AbcNumberFields.UniformInequality

section aux
variable {F : Type} [Field F] [NumberField F]

theorem zero_le_logHouse (x : 𝓞 F) : 0 ≤ lh x := Real.log_nonneg (le_max_left _ _)

theorem one_le_lD₂ : 1 ≤ lD F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold lD
  linarith

theorem nu_place_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  simpa [house] using h

theorem logHouse_le_of_forall_le_exp {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) : lh x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have := h (InfinitePlace.mk φ)
    simpa using this
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold lh
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L

theorem log_infinitePlace_le_logHouse (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ lh x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 hx'
  unfold lh
  exact Real.log_le_log hpos ((nu_place_le_house w _).trans (le_max_right _ _))

theorem nu_sum_log (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = logNorm x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  push_cast at h1
  unfold logNorm
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem nu_sum_mult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem nu_one_le_mult (w : InfinitePlace F) : (1 : ℝ) ≤ w.mult := by
  unfold InfinitePlace.mult
  split_ifs <;> norm_num

theorem nu_w_nat (w : InfinitePlace F) (k : ℕ) : w (k : F) = k := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

end aux

theorem nearUnitOf : NearUnitOf := by
  classical
  intro hMinkowskiRankTwo _ F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have hN0 : 0 ≤ logNorm y := by
    unfold logNorm
    apply Real.log_nonneg
    have : Algebra.norm ℤ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
    exact_mod_cast Int.one_le_abs this
  have hlD : 1 ≤ lD F := one_le_lD₂
  set g : InfinitePlace F → ℝ := fun w => (logNorm y / finrank ℚ F - Real.log (w (y : F))) / r with hg_def
  have hrg : ∀ w : InfinitePlace F, (r : ℝ) * g w = logNorm y / finrank ℚ F - Real.log (w (y : F)) := by
    intro w
    simp only [hg_def]
    field_simp
  have hg : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * g w =
        ((w.mult : ℝ) * (logNorm y / finrank ℚ F) - (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      intro w; simp only [hg_def]; ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, nu_sum_mult, nu_sum_log y hy]
    have : (finrank ℚ F : ℝ) * (logNorm y / finrank ℚ F) = logNorm y := by field_simp
    rw [this, sub_self, zero_div]
  have hbase : ∑ w : InfinitePlace F, (w.mult : ℝ) * (lD F + g w) = finrank ℚ F * lD F := by
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (lD F + g w) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * lD F + ∑ w : InfinitePlace F, (w.mult : ℝ) * g w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [this, nu_sum_mult, hg, add_zero]
  have hprod : (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult := by
    have : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult =
        Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * g w) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← Real.exp_nat_mul]
    rw [this, hg, Real.exp_zero, Ideal.absNorm_top] <;> simp
  obtain ⟨ζ, -, hζ0, hζ⟩ := hMinkowskiRankTwo F ⊤ top_ne_bot (fun w => Real.exp (g w)) (fun w => Real.exp_pos _) hprod
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hζ0
  have hlogζ : ∀ w : InfinitePlace F, Real.log (w (ζ : F)) ≤ lD F + g w := by
    intro w
    have := hζ w
    rw [← Real.exp_add] at this
    exact (Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 hζ')).2 this
  have hρ : ∀ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (lD F + g w)) ≤ 0 :=
    fun w => mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hlogζ w])
  have hsplit : logNorm ζ = finrank ℚ F * lD F +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (lD F + g w)) := by
    rw [← nu_sum_log ζ hζ0, ← hbase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have hlogs : logNorm ζ ≤ finrank ℚ F * lD F := by
    have := Finset.sum_nonpos (s := Finset.univ) fun w _ => hρ w
    linarith
  have hsumρ : ∀ w : InfinitePlace F,
      ∑ w' : InfinitePlace F, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (lD F + g w')) ≤
        Real.log (w (ζ : F)) - (lD F + g w) := by
    intro w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (lD F + g w')) ≤ 0 :=
      Finset.sum_nonpos fun w' _ => hρ w'
    have hm := nu_one_le_mult w
    have hneg : Real.log (w (ζ : F)) - (lD F + g w) ≤ 0 := by linarith [hlogζ w]
    have h2 : (w.mult : ℝ) * (Real.log (w (ζ : F)) - (lD F + g w)) ≤ Real.log (w (ζ : F)) - (lD F + g w) := by
      nlinarith
    linarith
  have hn0 : Algebra.norm ℤ ζ ≠ 0 := Algebra.norm_ne_zero_iff.2 hζ0
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  have hk : (((Algebra.norm ℤ ζ).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
    simp [Nat.cast_natAbs, Int.cast_abs]
  have hkF : (((Algebra.norm ℤ ζ).natAbs : ℕ) : 𝓞 F) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.2 hn0
  have hα0 : α ≠ 0 := left_ne_zero_of_mul (hα ▸ hkF)
  have hα' : (α : F) ≠ 0 := by exact_mod_cast hα0
  refine ⟨ζ, α, ((Algebra.norm ℤ ζ).natAbs : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast Int.natAbs_ne_zero.2 hn0
  · rw [mul_comm, hα, Int.cast_natCast]
  · have hs : |((((Algebra.norm ℤ ζ).natAbs : ℤ)) : ℝ)| = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs, abs_abs]
    rw [hs]
    exact hlogs
  · refine logHouse_le_of_forall_le_exp (add_nonneg (div_nonneg hN0 hd.le) (mul_nonneg hr'.le (by linarith))) fun w => ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have hwζ : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e : w (((y * ζ ^ r : 𝓞 F)) : F) =
        Real.exp (Real.log (w (y : F)) + r * Real.log (w (ζ : F))) := by
      rw [Real.exp_add, Real.exp_log hwy, Real.exp_nat_mul, Real.exp_log hwζ]
      push_cast
      rw [map_mul, map_pow]
    rw [e]
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left (hlogζ w) hr'.le
    rw [mul_add, hrg w] at h1
    linarith
  · refine logHouse_le_of_forall_le_exp (add_nonneg (div_nonneg (zero_le_logHouse y) hr'.le) (mul_nonneg hd.le (by linarith)))
      fun w => ?_
    have hwα : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have hwζ : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : ((α * ζ : 𝓞 F) : F) = (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by
      rw [hα]
      simp
    have hprodw : w (α : F) * w (ζ : F) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      calc w (α : F) * w (ζ : F) = w ((α : F) * (ζ : F)) := (map_mul w _ _).symm
        _ = w ((α * ζ : 𝓞 F) : F) := by norm_cast
        _ = w (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by rw [e1]
        _ = _ := by rw [nu_w_nat, hk]
    have hlogα : Real.log (w (α : F)) = logNorm ζ - Real.log (w (ζ : F)) := by
      unfold logNorm
      rw [← hprodw, Real.log_mul hwα.ne' hwζ.ne']
      ring
    have hgw : -g w ≤ lh y / r := by
      have h1 : Real.log (w (y : F)) ≤ lh y := log_infinitePlace_le_logHouse y hy w
      have h2 : 0 ≤ logNorm y / finrank ℚ F := div_nonneg hN0 hd.le
      have h3 : -g w = (Real.log (w (y : F)) - logNorm y / finrank ℚ F) / r := by
        simp only [hg_def]
        ring
      rw [h3]
      gcongr
      linarith
    refine (Real.log_le_iff_le_exp hwα).1 ?_
    have := hsumρ w
    rw [hlogα, hsplit]
    linarith

end AbcNumberFields.F
