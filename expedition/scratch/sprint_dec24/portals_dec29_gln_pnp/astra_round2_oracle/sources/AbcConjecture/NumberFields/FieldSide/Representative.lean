import AbcConjecture.NumberFields.FieldSide.Statements

noncomputable section
namespace AbcNumberFields.F
open NumberField Module AbcNumberFields.UniformInequality

section
variable {F : Type} [Field F] [NumberField F]

lemma lD_nonneg : 0 ≤ lD F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold lD
  linarith

lemma logHouse_le_of_infinitePlace_le_exp (x : 𝓞 F) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : lh x ≤ s := by
  have h1 : house (x : F) ≤ Real.exp s := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos s).le).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have h2 := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h2
  unfold lh
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs) h1

lemma rep_log_absNorm_nonneg (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    0 ≤ Real.log (Ideal.absNorm I : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

end

theorem representativeOf : RepresentativeOf := by
  unfold RepresentativeOf Representative
  intro hMinkowskiRankTwo hFrac hCalc F _ _ X B hB hX
  have hdpos : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have hdne : (finrank ℚ F : ℝ) ≠ 0 := hdpos.ne'
  obtain ⟨a', c', hc'nz, hdiv⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hc'nz
  have hdiv' : (a' : F) / (c' : F) = X := hdiv
  have hc'F : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have hXa : (a' : F) = X * c' := by rw [← hdiv']; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, hJ⟩ := (Ideal.dvd_iff_le).2 hle
  have hc'ne : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hJne : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at hJ; exact hc'ne hJ
  have hDne : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hJ; exact hc'ne hJ
  have hJint : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = X * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [hJ]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ hc'F
    rw [hz', hXa]; ring
  have hNJpos : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => hJne (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hNDpos : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => hDne (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ rep_log_absNorm_nonneg J hJne
  have hexpL : Real.exp L = (Ideal.absNorm J : ℝ) := by rw [← hL, Real.exp_log hNJpos]
  have hnorm : logNorm c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [hJ, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold logNorm
    rw [← hL, ← Real.log_mul hNDpos.ne' hNJpos.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ (finrank ℚ F : ℝ) * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = (finrank ℚ F : ℝ) * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hF1 := hFrac F a' c' hc0
  rw [hdiv', hS, hnorm] at hF1
  have hht : (finrank ℚ F : ℝ) * AbcVojtaHyperbolicity.ht X = L + S := by linarith
  have hLd : L / (finrank ℚ F : ℝ) ≤ AbcVojtaHyperbolicity.ht X := by
    rw [div_le_iff₀ hdpos, mul_comm]; linarith
  have heL : (finrank ℚ F : ℝ) * (L / (finrank ℚ F : ℝ)) = L := by field_simp
  obtain ⟨c, hcJ, hc0c, hcw⟩ := hMinkowskiRankTwo F J hJne (fun _ => Real.exp (L / (finrank ℚ F : ℝ)))
    (fun _ => Real.exp_pos _) (by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, heL, hexpL])
  obtain ⟨a, ha⟩ := hJint c hcJ
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc0c
  have hsc : 0 ≤ lD F + L / (finrank ℚ F : ℝ) := by
    have := lD_nonneg (F := F); have := div_nonneg hL0 hdpos.le; linarith
  have hlhc : lh c ≤ lD F + L / (finrank ℚ F : ℝ) := by
    refine logHouse_le_of_infinitePlace_le_exp c _ hsc fun w => ?_
    rw [Real.exp_add]; exact hcw w
  have hlha : lh a ≤ B + (lD F + L / (finrank ℚ F : ℝ)) := by
    refine logHouse_le_of_infinitePlace_le_exp a _ (by linarith) fun w => ?_
    rw [ha, map_mul, Real.exp_add, Real.exp_add]
    exact mul_le_mul (hX w) (hcw w) (w.1.nonneg _) (Real.exp_pos _).le
  have hac : (a : F) / c = X := by rw [ha, mul_div_assoc, div_self hcF, mul_one]
  have hF2 := hFrac F a c hc0c
  rw [hac, hS] at hF2
  have hNac := rep_log_absNorm_nonneg (Ideal.span {a, c}) (by
    intro h; rw [Ideal.span_eq_bot] at h; exact hc0c (h c (by simp)))
  have hneg : lh (-a) = lh a := (hCalc F a a).2.2.1
  have hsub : lh (c + -a) ≤ max (lh c) (lh (-a)) + 1 := (hCalc F c (-a)).2.1
  have hNc : logNorm c ≤ (finrank ℚ F : ℝ) * lh c := ((hCalc F c c).2.2.2.2.2.1 hc0c).2
  have hdlhc := mul_le_mul_of_nonneg_left hlhc hdpos.le
  rw [mul_add, heL] at hdlhc
  refine ⟨a, c, hc0c, ha, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    rw [hneg] at hsub
    have : max (lh c) (lh a) ≤ AbcVojtaHyperbolicity.ht X + lD F + B := max_le (by linarith) (by linarith)
    linarith
  · rw [mul_sub]; linarith
  · linarith
