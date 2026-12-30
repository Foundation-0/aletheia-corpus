import AbcConjecture.NumberFields.Effective.FreeScale.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.FreeScale.FreeScaleData
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone

theorem lift_constantTerm_bound (t X Y J c L : ℝ) (t1 : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (hY0 : 0 ≤ Y) (hY : Y ≤ J)
    (hJ : 8 * t ^ 31 ≤ J) (hc0 : 0 ≤ c) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have tp : 0 < t := by linarith
  have t17 : 0 < t ^ 17 := pow_pos tp 17
  have X0 : 0 ≤ X := le_trans (by positivity) hX
  have J0 : 0 ≤ J := le_trans (by positivity) hJ
  rw [le_div_iff₀ t17]
  have a1 : 2 * t ^ 19 * X * Y ≤ X * X * J / 2 := by
    have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY hY0 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 X0]
  have a2 : 4 * c * t ^ 29 * X * X ≤ X * X * J / 2 := by
    have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
      have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : t ^ 2 * t ^ 29 = t ^ 31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg X0 X0)]
  have a3 : X * X ≤ L ^ 2 := by rw [sq]; exact mul_le_mul hL hL X0 (X0.trans hL)
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) * t ^ 17
        = 2 * t ^ 19 * X * Y + 4 * c * t ^ 29 * X * X := by ring
    _ ≤ X * X * J := by linarith
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right a3 J0

theorem lift_error_bound (t L : ℝ) (k : ℕ) (t20 : 20 ≤ t) (hk : 15 ≤ k) (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have tp : 0 < t := by linarith
  have q : 0 ≤ 4 / t ^ 3 + 1 / t ^ 5 := by positivity
  have e : t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) = 4 * t ^ 2 * t ^ k + t ^ k := by
    field_simp
  have tk : 6 * t ^ 2 ≤ t ^ k := by
    have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    have e3 : t ^ 3 = t * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right t20 (sq_nonneg t)]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by rw [e]; nlinarith
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := mul_le_mul_of_nonneg_right hL q

theorem existsLevOf : ExistsLevOf := by
  intro hWin hLi hCb hZ hK A d n W 𝔖 h𝔖 hc
  have hB := W.hBig
  have t20 : (20 : ℝ) ≤ W.t := by
    have h := hB.t_ge.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show (20 : ℝ) ≤ W.t
    linarith
  have t0 : 0 ≤ W.t := by linarith
  have t1 : 1 ≤ W.t := by linarith
  have tpos : 0 < W.t := by linarith
  have tb : W.t ^ (10 * (W.b + 30)) ≤ W.J := hB.pow_b
  have tJ : ∀ i : ℕ, i ≤ 500 → W.t ^ i ≤ W.J := fun i hi =>
    (pow_le_pow_right₀ t1 (by have := hB.b_ge; omega)).trans tb
  have Jpos : 0 < W.J := by have := hB.J_ge; linarith
  have hJ1 : 1 ≤ W.J := by have := hB.J_ge; linarith
  have h361 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) t20 4
    have := tJ 4 (by norm_num)
    norm_num at h4 ⊢
    linarith
  have t2J : W.t ^ 2 ≤ 2 * W.J := by have := tJ 2 (by norm_num); linarith
  have t3J : W.t ^ 3 ≤ W.J := tJ 3 (by norm_num)
  have F : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes), W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      (A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y W.ρLW ∧ d.D y ≤ (1 + W.hLW) * ((j : ℕ) + 1) * kap W.t W.Λ * z + W.aLW ∧
      (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * primes W.J + 2 * W.J ^ 4 ∧
      ∀ P ∈ windowPrimes W.J, P ∉ B → ∃ E, HatAt ((P : ℕ) ^ n) (fun _ : Unit => JetTheory.sized z 0) E (W.J⁻¹ ^ 4) ∧
        dist (A.reduceFiltration P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.eLW) := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := hLi W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := hLi W j (W.t ^ 2) le_rfl t2J
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B hyB using F
  set Ball : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j with hBall
  have hBallc : (Ball.card : ℝ) ≤ (primes W.J : ℝ) / 50 + W.J ^ 5 := by
    set X : ℝ := 2 * W.t⁻¹ ^ 3 * primes W.J + 2 * W.J ^ 4 with hX
    have h1 : Ball.card ≤ ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2 : (((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ)) : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hyB z j (h𝔖 z hz)).2.2.2.1
    have h3 : (∑ z ∈ 𝔖, ∑ _j : Fin n, X) = (𝔖.card : ℝ) * n * X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have ht3 : W.t ^ 3 * W.t⁻¹ ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have ti0 : 0 ≤ W.t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1 : (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ 1 / 100 := by
      calc (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ (W.t ^ 3 / 100) * W.t⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) ti0
        _ = (W.t ^ 3 * W.t⁻¹ ^ 3) / 100 := by ring
        _ = 1 / 100 := by rw [ht3]
    have hmJ : (n : ℝ) * 𝔖.card ≤ W.J / 100 := by linarith
    have e2 : (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) ≤ W.J / 100 * (2 * W.J ^ 4) :=
      mul_le_mul_of_nonneg_right hmJ (by positivity)
    have hP0 : (0 : ℝ) ≤ primes W.J := Nat.cast_nonneg _
    have e3 := mul_le_mul_of_nonneg_right e1 hP0
    have J5 : 0 ≤ W.J ^ 5 := by positivity
    calc (Ball.card : ℝ) ≤ (𝔖.card : ℝ) * n * X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2 * ((n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 * primes W.J) + (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) := by
          rw [hX]; ring
      _ ≤ (primes W.J : ℝ) / 50 + W.J ^ 5 := by nlinarith
  obtain ⟨hcard, hwin⟩ := hWin W.J h361 Ball hBallc
  have hsub : ∀ P ∈ windowPrimes W.J \ Ball, P ∈ windowPrimes W.J := fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl : ((lamOf W.b W.t : ℝ≥0) : ℝ) = ((lamOf W.b W.t : ℕ) : ℝ) := NNReal.coe_natCast _
  have hlam : W.t ^ W.b ≤ ((lamOf W.b W.t : ℕ) : ℝ) := Nat.le_ceil _
  have hKW := hK W
  have c0 : 0 ≤ W.c₀ := W.hA.nonneg
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := windowPrimes W.J \ Ball
    pmin := ⌈W.J ^ 10⌉₊
    lP := 11 * W.t
    hP := fun P hP => ⟨(hwin P (hsub P hP)).2.2.1, (hwin P (hsub P hP)).2.2.2.trans (by linarith [hB.log_le])⟩
    lam := (lamOf W.b W.t : ℝ≥0)
    κ := kap W.t W.Λ
    κ₁ := kap₁ W.t W.Λ
    κ' := WittJets.windowFirstMoment (eta W.t) W.Λ
    κ_nonneg := le_trans (by positivity) hKW.1
    eX := W.eXW
    ζ := W.ζ
    ζ' := W.ζ'
    isZeta := fun P hP => (hZ W P (hsub P hP)).1
    unit := by
      intro P hP
      exact (hZ W P (hsub P hP)).2.2.2
    exact := fun P hP => (hZ W P (hsub P hP)).2.1
    near := by
      intro P hP
      exact (hZ W P (hsub P hP)).2.2.1
    eCB := W.freeScaleCurveBoundError
    cb := by
      intro P hP
      exact (hCb W).1 P (hsub P hP)
    sizes := 𝔖
    sizes_nonneg := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    ρL := W.ρLW
    hL := W.hLW
    aL := W.aLW
    eL := W.eLW
    πL := W.J⁻¹ ^ 4
    lift := y
    liftConditions := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := hyB z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun hPB => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hPB⟩⟩
    Rm := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    Dm := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    η_pos := pow_pos (inv_pos.2 Jpos) 2 }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { card := hcard
      win := fun P hP => ⟨(hwin P (hsub P hP)).1, (hwin P (hsub P hP)).2.1⟩
      pmin := Nat.le_ceil _
      lP := rfl
      c₀ := hB.t_ge.2.2
      lam := ?_
      kap := ?_
      eX := ?_
      eCB := ?_
      ρL := Nat.floor_le (pow_nonneg t0 _)
      hL := rfl
      aL := ?_
      eL := ?_
      πL := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      Rm := rfl
      Dm := rfl
      η := rfl }
  · show ((lamOf W.b W.t : ℝ≥0) : ℝ) = ((⌈W.t ^ W.b⌉₊ : ℕ) : ℝ)
    rw [hl]
  · show ((lamOf W.b W.t : ℝ≥0) : ℝ) ^ 2 / 3 ≤ kap W.t W.Λ ∧ kap W.t W.Λ ≤ WittJets.windowFirstMoment (eta W.t) W.Λ ∧
      WittJets.windowFirstMoment (eta W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * kap W.t W.Λ ∧
      WittJets.windowFirstMoment (eta W.t) W.Λ ≤ 2 / 5 * ((lamOf W.b W.t : ℝ≥0) : ℝ) ^ 2
    rw [hl]
    exact hKW
  · show 0 ≤ W.eXW ∧ W.eXW ≤ √(2 * n) * ((lamOf W.b W.t : ℝ≥0) : ℝ) / W.t ^ 2
    rw [hl]
    unfold FreeScaleData.eXW eta
    refine ⟨by positivity, le_of_eq ?_⟩
    show √(2 * n) * W.t⁻¹ ^ 2 * ((lamOf W.b W.t : ℕ) : ℝ) =
      √(2 * n) * ((lamOf W.b W.t : ℕ) : ℝ) / W.t ^ 2
    ring
  · intro k s hk hs0 hs
    show 0 ≤ W.freeScaleCurveBoundError k s ∧ W.freeScaleCurveBoundError k s ≤ n * ((lamOf W.b W.t : ℝ≥0) : ℝ) ^ 2 / (2 * W.t ^ 2)
    rw [hl]
    exact (hCb W).2 k s hk hs0 hs
  · show 0 ≤ W.aLW ∧ W.aLW ≤ ((lamOf W.b W.t : ℝ≥0) : ℝ) ^ 2 * W.J / W.t ^ 17
    rw [hl]
    have eA : W.aLW = 2 * W.t ^ 2 * (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
      unfold FreeScaleData.aLW
      ring
    rw [eA]
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
      have h20 : W.t ^ 20 ≤ W.t ^ W.b := pow_le_pow_right₀ t1 (by have := hB.b_ge; omega)
      have h19 := pow_nonneg t0 19
      calc 4 * W.t ^ 19 ≤ 20 * W.t ^ 19 := by linarith
        _ ≤ W.t * W.t ^ 19 := mul_le_mul_of_nonneg_right t20 h19
        _ = W.t ^ 20 := by ring
        _ ≤ W.t ^ W.b := h20
    have hJ8 : 8 * W.t ^ 31 ≤ W.J := by
      have h32 := tJ 32 (by norm_num)
      have h31 := pow_nonneg t0 31
      calc 8 * W.t ^ 31 ≤ 20 * W.t ^ 31 := by linarith
        _ ≤ W.t * W.t ^ 31 := mul_le_mul_of_nonneg_right t20 h31
        _ = W.t ^ 32 := by ring
        _ ≤ W.J := h32
    exact lift_constantTerm_bound W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ t1 hX (pow_nonneg t0 _) hB.pow_C hJ8 c0 hB.t_ge.2.2 hlam
  · show W.eLW ≤ ((lamOf W.b W.t : ℝ≥0) : ℝ) * (4 / W.t ^ 3 + 1 / W.t ^ 5)
    rw [hl]
    unfold FreeScaleData.eLW
    have hb5 : 5 ≤ W.b := by have := hB.b_ge; omega
    refine lift_error_bound W.t _ (W.b - 5) t20 (by have := hB.b_ge; omega) ?_
    rw [← pow_add, Nat.sub_add_cancel hb5]
    exact hlam

end AbcNumberFields.E.FreeScale.FreeScaleData
