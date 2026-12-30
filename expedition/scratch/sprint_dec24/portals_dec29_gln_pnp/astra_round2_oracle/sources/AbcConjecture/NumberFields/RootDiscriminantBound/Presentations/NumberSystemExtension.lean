import AbcConjecture.NumberFields.RootDiscriminantBound.RemovalStages

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private lemma value_sub {r : ℕ} (s : Fin r → 𝓞 F) (a b : Finset (Fin r) → ℤ) :
    value s (a - b) = value s a - value s b := by
  simp only [value, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private lemma jetRow_empty {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    jetRow s ∅ J = ∏ i ∈ J, s i := by
  simp [jetRow]

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private def shiftCoeff {r r' : ℕ} (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (c : Finset (Fin r) → ℤ) :
    Finset (Fin r') → ℤ :=
  fun L => ∑ J, ∑ K ∈ J.powerset, if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0

omit [NumberField F] in
private lemma value_shiftCoeff {r r' : ℕ} (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F) (e : Fin r ↪ Fin r')
    (v : Fin r → ℤ) (hs : ∀ i, s' (e i) = s i + v i) (c : Finset (Fin r) → ℤ) :
    value s' (shiftCoeff e v c) = value s c := by
  have key : ∀ J : Finset (Fin r), ∏ i ∈ J, s i =
      ∑ K ∈ J.powerset, (∏ i ∈ K, s' (e i)) * ∏ i ∈ J \ K, ((-v i : ℤ) : 𝓞 F) := by
    intro J
    rw [← Finset.prod_add]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hs]
    push_cast
    ring
  simp only [value, jetRow_empty, shiftCoeff, key, Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [apply_ite (Int.cast : ℤ → 𝓞 F), Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.prod_map]
  push_cast
  ring

private lemma abs_shiftCoeff_le {r r' : ℕ} (e : Fin r ↪ Fin r') (v : Fin r → ℤ)
    (c : Finset (Fin r) → ℤ) (ℓ M : ℝ) (hℓ : 0 ≤ ℓ) (hv : ∀ i, |(v i : ℝ)| ≤ Real.exp ℓ)
    (hc : ∀ J, |(c J : ℝ)| ≤ M) (L : Finset (Fin r')) :
    |(shiftCoeff e v c L : ℝ)| ≤ 2 ^ r * (2 ^ r * (M * Real.exp (ℓ * r))) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc ∅)
  have hterm : ∀ J K, |((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| ≤
      M * Real.exp (ℓ * r) := by
    intro J K
    split_ifs
    · push_cast
      rw [abs_mul, Finset.abs_prod]
      refine mul_le_mul (hc J) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM
      calc ∏ i ∈ J \ K, |-(v i : ℝ)| ≤ ∏ _i ∈ J \ K, Real.exp ℓ :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by rw [abs_neg]; exact hv i
        _ = Real.exp ℓ ^ (J \ K).card := Finset.prod_const _
        _ ≤ Real.exp ℓ ^ r := by
            refine pow_le_pow_right₀ (Real.one_le_exp hℓ) ?_
            simpa using Finset.card_le_univ (J \ K)
        _ = Real.exp (ℓ * r) := by rw [← Real.exp_nat_mul, mul_comm]
    · simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg hM (Real.exp_pos _).le
  have hinner : ∀ J : Finset (Fin r), ∑ K ∈ J.powerset,
      |((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| ≤
      2 ^ r * (M * Real.exp (ℓ * r)) := by
    intro J
    refine (Finset.sum_le_card_nsmul _ _ _ fun K _ => hterm J K).trans ?_
    rw [Finset.card_powerset, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM (Real.exp_pos _).le)
    exact pow_le_pow_right₀ (by norm_num) (by simpa using Finset.card_le_univ J)
  unfold shiftCoeff
  push_cast
  calc _ ≤ ∑ J, |∑ K ∈ J.powerset,
        ((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| := by
        push_cast
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J : Finset (Fin r), 2 ^ r * (M * Real.exp (ℓ * r)) :=
        Finset.sum_le_sum fun J _ => (Finset.abs_sum_le_sum_abs _ _).trans (hinner J)
    _ = 2 ^ r * (2 ^ r * (M * Real.exp (ℓ * r))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private lemma lift_shift {r r' : ℕ} (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F) (e : Fin r ↪ Fin r')
    (v : Fin r → ℤ) (Λ ℓ : ℝ) (hsys : IsNumberSystem s Λ) (hs : ∀ i, s' (e i) = s i + v i)
    (hℓ : 1 ≤ ℓ) (hΛ : ℓ * r' ≤ Λ) (hv : ∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) (x : 𝓞 F) :
    ∃ c, value s' c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp (4 * Λ) * (1 + house (x : F)) := by
  obtain ⟨c, hcx, hc⟩ := hsys.lift x
  refine ⟨shiftCoeff e v c, by rw [value_shiftCoeff s s' e v hs, hcx], fun L => ?_⟩
  have hrr : (r : ℝ) ≤ r' := by
    have := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hr' : (r' : ℝ) ≤ ℓ * r' := le_mul_of_one_le_left (Nat.cast_nonneg _) hℓ
  have hℓr : ℓ * r ≤ ℓ * r' := mul_le_mul_of_nonneg_left hrr (by linarith)
  have hx : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
  refine (abs_shiftCoeff_le e v c ℓ _ (by linarith) hv hc L).trans ?_
  have h2 := two_pow_le_exp r
  have hE : Real.exp r * (Real.exp r * (Real.exp Λ * Real.exp (ℓ * r))) ≤ Real.exp (4 * Λ) := by
    simp only [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (2 : ℝ) ^ r * (2 ^ r * (Real.exp Λ * (1 + house (x : F)) * Real.exp (ℓ * r)))
      = 2 ^ r * (2 ^ r * (Real.exp Λ * Real.exp (ℓ * r))) * (1 + house (x : F)) := by ring
    _ ≤ Real.exp r * (Real.exp r * (Real.exp Λ * Real.exp (ℓ * r))) * (1 + house (x : F)) := by
        gcongr
    _ ≤ Real.exp (4 * Λ) * (1 + house (x : F)) := mul_le_mul_of_nonneg_right hE hx

theorem systemExtend_holds : SystemExtend := by
  intro F _ _ r r' s s' e v Λ ℓ hsys hs hℓ hΛ hv hs'
  have hr' : (r' : ℝ) ≤ ℓ * r' := le_mul_of_one_le_left (Nat.cast_nonneg _) hℓ
  have hΛ0 : 0 ≤ Λ := by linarith [(Nat.cast_nonneg r' : (0 : ℝ) ≤ r')]
  have hlift := lift_shift s s' e v Λ ℓ hsys hs hℓ hΛ hv
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hcx, hc⟩ := hlift x
    refine ⟨c, hcx, fun J => (hc J).trans ?_⟩
    have hx : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hx
  · set n : Finset (Fin r') → ℤ := fun J => round (x J)
    have hround : ∀ J, |x J - n J| ≤ 1 / 2 := fun J => abs_sub_round (x J)
    have hy : house ((value s' n : 𝓞 F) : F) ≤ Real.exp (2 * Λ) := by
      rw [house, canonicalEmbedding.norm_le_iff]
      intro φ
      have hval : φ ((value s' n : 𝓞 F) : F) =
          ∑ J, (((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F) := by
        have h0 := hx φ
        simp only [jetRow_empty] at h0
        simp only [value, jetRow_empty, map_sum, map_mul, map_intCast, map_prod,
          RingOfIntegers.coe_eq_algebraMap] at *
        push_cast
        simp only [sub_mul, Finset.sum_sub_distrib, h0, sub_zero]
      rw [hval]
      calc ‖∑ J, (((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F)‖
          ≤ ∑ J : Finset (Fin r'), ‖(((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _J : Finset (Fin r'), Real.exp (ℓ * r') := by
            refine Finset.sum_le_sum fun J _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
            have h1 : |(n J : ℝ) - x J| ≤ 1 := by
              rw [abs_sub_comm]; linarith [hround J]
            have h2 : ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ Real.exp (ℓ * r') := by
              calc ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ ∏ _i ∈ J, Real.exp ℓ :=
                    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                      fun i _ => (norm_embedding_le_house _ φ).trans (hs' i)
                _ = Real.exp ℓ ^ J.card := Finset.prod_const _
                _ ≤ Real.exp ℓ ^ r' := by
                    refine pow_le_pow_right₀ (Real.one_le_exp (by linarith)) ?_
                    simpa using Finset.card_le_univ J
                _ = Real.exp (ℓ * r') := by rw [← Real.exp_nat_mul, mul_comm]
            calc |(n J : ℝ) - x J| * ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ 1 * Real.exp (ℓ * r') :=
                  mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
              _ = Real.exp (ℓ * r') := one_mul _
        _ = 2 ^ r' * Real.exp (ℓ * r') := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
        _ ≤ Real.exp r' * Real.exp (ℓ * r') :=
            mul_le_mul_of_nonneg_right (two_pow_le_exp r') (Real.exp_pos _).le
        _ ≤ Real.exp (2 * Λ) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
    obtain ⟨c', hc'y, hc'⟩ := hlift (value s' n)
    refine ⟨n - c', by rw [value_sub, hc'y, sub_self], fun J => ?_⟩
    have hb := hc' J
    have hh : 1 + house ((value s' n : 𝓞 F) : F) ≤ 1 + Real.exp (2 * Λ) := by linarith
    have h4 : Real.exp (4 * Λ) * (1 + Real.exp (2 * Λ)) ≤ 2 * Real.exp (6 * Λ) := by
      rw [mul_add, mul_one, ← Real.exp_add, show 4 * Λ + 2 * Λ = 6 * Λ by ring]
      have : Real.exp (4 * Λ) ≤ Real.exp (6 * Λ) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have h6 : 1 ≤ Real.exp (6 * Λ) := Real.one_le_exp (by linarith)
    have h10 : 3 * Real.exp (6 * Λ) ≤ Real.exp (10 * Λ + 5) := by
      have : Real.exp (10 * Λ + 5) = Real.exp (6 * Λ) * Real.exp (4 * Λ + 5) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le |>.trans_eq' (mul_comm _ _)
      linarith [Real.add_one_le_exp (4 * Λ + 5)]
    have hmul : |(c' J : ℝ)| ≤ Real.exp (4 * Λ) * (1 + Real.exp (2 * Λ)) :=
      hb.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    calc |x J - ((n - c') J : ℤ)| = |(x J - n J) + c' J| := by
          congr 1; simp only [Pi.sub_apply, Int.cast_sub]; ring
      _ ≤ |x J - n J| + |(c' J : ℝ)| := abs_add_le _ _
      _ ≤ Real.exp (10 * Λ + 5) := by linarith [hround J]

end AbcNumberFields.DegreeFree
