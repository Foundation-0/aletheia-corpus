import AbelianVarieties.EffectiveTheta.Tangent.Basic

namespace ThetaBound

open AnalyticThetaSeries.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : ThetaIndex (Fin g) 2 → ThetaIndex (Fin g) M} {γ : Move (Fin g)}

private theorem card_level (g M : ℕ) : Fintype.card (ThetaIndex (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

theorem card_thetaIndex_two (g : ℕ) : Fintype.card (ThetaIndex (Fin g) 2) = 4 ^ g := by
  rw [card_level, pow_mul]; norm_num

theorem congruent_pt_zero (hM : M ≠ 0) (hN : N ∣ M) (b : ThetaIndex (Fin g) N) : Congruent M (pt b) 0 := by
  simpa using (congruent_add_pt 0 b).of_dvd hM hN

theorem family_congr {ρ ρ' : V (Fin g) → Option (Fin g) → ℂ} (h : ∀ b : ThetaIndex (Fin g) M, ρ (pt b) = ρ' (pt b))
    (h' : ∀ b : ThetaIndex (Fin g) N, ρ (a + pt b) = ρ' (a + pt b)) : family N M a χ ρ = family N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [family, h, h']

theorem Move.Carries.family_eq (hP : JetPeriodic) (hΩ : InSiegelHalfSpace₂ Ω) (hΩ' : InSiegelHalfSpace₂ Ω') (h : γ.Carries Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ family N M a χ (jet Ω) = c • family N M a χ (γ.jetRow Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : V (Fin g)) : jet Ω a none = c * γ.jetRow Ω' a none := by
    rw [(hP g Ω hΩ a).1, hT, Move.jetRow, (hP g Ω' hΩ' _).1, mul_assoc]
  refine ⟨c ^ familyDegree g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [family, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [family, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, card_thetaIndex_two, familyDegree, detPower]
    ring
  · have h₁ : (of fun i j => ex (sym (pt (I i)) a) * γ.jetRow Ω' (a + pt (I i)) j).det =
        (∏ i, ex (sym (pt (I i)) a)) * ((∏ i, γ.phase (a + pt (I i))) *
          wronskian Ω' fun i => γ.map (a + pt (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← det_mul_jet]
      simp only [Move.jetRow, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + pt (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [family, Pi.smul_apply, smul_eq_mul]
    rw [h₁, det_mul_jet Ω (fun i => ex (sym (pt (I i)) a)) fun i => a + pt (I i), h₀, familyDegree, detPower]
    simp only [mul_pow, h₂]
    ring

theorem Move.exists_row_eq (hP : JetPeriodic) (γ : Move (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (ha : Congruent M a 0) :
    ∃ (b : ThetaIndex (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, InSiegelHalfSpace₂ Ω → ∀ j, γ.jetRow Ω a j = η * jet Ω (pt b) j := by
  obtain ⟨l, rfl⟩ := congruent_zero_iff.1 ha
  obtain ⟨b, hb⟩ := (((γ.congruent _ _ _).2 ha).trans (γ.map_zero.of_dvd hM h₂.two_dvd)).exists_pt hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.exists_jet_eq hP
  refine ⟨b, γ.phase (torsion M l) * η, ?_, fun Ω hΩ j => by rw [Move.jetRow, h Ω hΩ, mul_assoc]⟩
  rw [mul_pow, γ.phase_pow M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (congruent_pt_zero hM dvd_rfl b), one_pow]

theorem exists_conjugates (hP : JetPeriodic) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (ha : Congruent M a 0)
    (χ : ThetaIndex (Fin g) 2 → ThetaIndex (Fin g) M) : ∃ (S : Type) (_ : Fintype S) (δ : S → Move (Fin g)),
      Fintype.card S ≤ conjugateBound g M ∧ (∀ s, (δ s).Modular) ∧ ∀ γ : Move (Fin g), γ.Modular → ∃ s, ∀ Ω, InSiegelHalfSpace₂ Ω →
        family N M a χ (γ.jetRow Ω) = family N M a χ ((δ s).jetRow Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : ThetaIndex (Fin g) M ⊕ ThetaIndex (Fin g) N → V (Fin g) := Sum.elim pt fun b => a + pt b
  have hp : ∀ x, Congruent M (p x) 0 := by
    rintro (b | b)
    · exact congruent_pt_zero hM dvd_rfl b
    · exact ((congruent_add_pt a b).of_dvd hM hN).trans ha
  let Codes (γ : Move (Fin g)) (κ : ThetaIndex (Fin g) M ⊕ ThetaIndex (Fin g) N → ThetaIndex (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, InSiegelHalfSpace₂ Ω → ∀ j, γ.jetRow Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * jet Ω (pt (κ x).1) j
  have hc (γ : Move (Fin g)) : ∃ κ, Codes γ κ := by
    choose b η hη h using fun x => γ.exists_row_eq hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω hΩ j => by rw [h x Ω hΩ, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : Move (Fin g), γ.Modular ∧ Codes γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, card_level, card_level, Fintype.card_fin, conjugateBound]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : Move (Fin g), γ.Modular ∧ Codes γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (hΩ : InSiegelHalfSpace₂ Ω) (x) : γ.jetRow Ω (p x) = he.choose.jetRow Ω (p x) :=
      funext fun j => (hκ x Ω hΩ j).trans (he.choose_spec.2 x Ω hΩ j).symm
    exact ⟨⟨κ, he⟩, fun Ω hΩ => family_congr (fun b => key Ω hΩ (.inl b)) fun b => key Ω hΩ (.inr b)⟩

theorem norm_family_le (hB : JetBound) (hM : M ≠ 0) (hR : R ≠ 0) (h : ImAtLeast (1 / R) Ω) :
    ‖family N M a χ (γ.jetRow Ω)‖ ≤ valueBound g M R := by
  set B : ℝ := (10 * R) ^ (g + 1) with hBdef
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hf : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hB₁ : 1 ≤ B := one_le_pow₀ (by linarith)
  have hrow (a j) : ‖γ.jetRow Ω a j‖ ≤ B := by
    rw [Move.jetRow, norm_mul, γ.norm_phase, one_mul]
    exact hB g R Ω hR h _ j
  set T : ℝ := (g + 1).factorial * (M * B) ^ (g + 1) with hT
  have hMB : 1 ≤ (M : ℝ) * B := one_le_mul_of_one_le_of_one_le hM₁ hB₁
  have hBT : B ≤ T :=
    ((le_mul_of_one_le_left (by linarith) hM₁).trans (le_self_pow₀ hMB (by omega))).trans
      (le_mul_of_one_le_left (by positivity) hf)
  have hv : (valueBound g M R : ℝ) = T ^ familyDegree g := by
    rw [valueBound, hT, hBdef]
    push_cast
    rfl
  rw [hv]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with b | b | ⟨I, b⟩
  · rw [family, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hrow _ _).trans hBT) _
  · have hp : ‖∏ c, γ.jetRow Ω (pt (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← card_thetaIndex_two, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (hrow _ _).trans hBT
    rw [family, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * detPower g + 1) := by
          gcongr
          exact (hrow _ _).trans hBT
      _ = _ := by rw [familyDegree, detPower]; ring
  · have hd : ‖(of fun i j => ex (sym (pt (I i)) a) * γ.jetRow Ω (a + pt (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => ex (sym (pt (I i)) a) * γ.jetRow Ω (a + pt (I i)) j) fun i j => by
          change ‖ex (sym (pt (I i)) a) * γ.jetRow Ω (a + pt (I i)) j‖ ≤ B
          rw [norm_mul, norm_ex_real, one_mul]
          exact hrow _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans hBT
    have hd' : ‖(M : ℂ) ^ g * (of fun i j => ex (sym (pt (I i)) a) * γ.jetRow Ω (a + pt (I i)) j).det‖ ≤ T := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, hT, mul_pow]
      calc _ ≤ (M : ℝ) ^ (g + 1) * ((g + 1).factorial * B ^ (g + 1)) := by
            gcongr
            omega
        _ = _ := by ring
    rw [family, norm_mul, norm_pow]
    calc _ ≤ T ^ detPower g * T := by
          gcongr
          exact (hrow _ _).trans hBT
      _ ≤ _ := by
          rw [← pow_succ, familyDegree]
          exact pow_le_pow_right₀ hT₁ (by nlinarith [Nat.zero_le (detPower g)])

theorem Estimates.exists_row (hP : JetPeriodic) (h : Estimates N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (hΩ : Ω ∈ F) (γ : Move (Fin g)) : ∃ b : ThetaIndex (Fin g) M, 1 / 2 ≤ ‖γ.jetRow Ω (pt b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω hΩ
  obtain ⟨b, hb⟩ := γ.exists_pt_zero hM h₂ (congruent_pt_zero hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.exists_jet_eq hP
  refine ⟨b, ?_⟩
  rwa [Move.jetRow, norm_mul, γ.norm_phase, one_mul, hj Ω (h.siegel Ω hΩ), norm_mul, hη, one_mul,
    (hP g Ω (h.siegel Ω hΩ) _).1]

theorem Estimates.le_norm_family (hP : JetPeriodic) (h : Estimates N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (hΩ : Ω ∈ F) : 1 ≤ 2 ^ familyDegree g * ‖family N M a χ (γ.jetRow Ω)‖ := by
  obtain ⟨b, hb⟩ := h.exists_row hP hM h₂ hN hΩ γ
  have h₁ := norm_le_pi_norm (family N M a χ (γ.jetRow Ω)) (.inl b)
  rw [family, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ familyDegree g * (1 / 2) ^ familyDegree g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end ThetaBound
