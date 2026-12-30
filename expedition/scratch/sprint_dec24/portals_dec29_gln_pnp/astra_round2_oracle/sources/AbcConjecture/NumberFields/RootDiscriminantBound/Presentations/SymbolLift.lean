import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.SymbolLiftJets
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.BalancedElement
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.SmallRemainder

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module MvPolynomial SymbolLiftJets

section Field
variable (F : Type) [Field F] [NumberField F]

private theorem logRootDisc_nonneg'' : 0 ≤ logRootDisc F := by
  unfold logRootDisc
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)

private theorem two_le_coverRadius : 2 ≤ coverRadius F := by
  unfold coverRadius
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDisc F) := Real.one_le_exp (logRootDisc_nonneg'' F)
  have hd2 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

private theorem one_le_differentSize : 1 ≤ differentSize F := by
  unfold differentSize
  have h6 : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h3 : Real.log 6 ≤ Real.log (3 * coverRadius F) :=
    Real.log_le_log (by norm_num) (by linarith [two_le_coverRadius F])
  linarith [logRootDisc_nonneg'' F]

private theorem eight_mul_sq_le_basisLoss : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ basisLoss F := by
  unfold basisLoss
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set L := Real.log (finrank ℚ F) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
  have h8 : (8 : ℝ) ≤ Real.exp 4 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hsq : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hd]
  calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp 4 * Real.exp (2 * L) := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
    _ = Real.exp (4 + 2 * L) := by rw [Real.exp_add]
    _ ≤ Real.exp (4 * (1 + L) ^ 2) := Real.exp_le_exp.2 (by nlinarith)

variable {F}

private theorem place_le_house' (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem house_le_of_forall' {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

variable (F)

private theorem exists_balanced_different : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ Real.exp (differentSize F) ∧ house ((δ : F)⁻¹) ≤ 1 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast this
    linarith
  have hne : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have hnorm : ((FractionalIdeal.absNorm
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (logRootDisc F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F), Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
    unfold logRootDisc
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
    exact le_of_eq (by simp [Nat.cast_natAbs])
  obtain ⟨u, hu, hbal⟩ := balancedElement F _ (fun _ => Real.exp (logRootDisc F)) hne
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ := two_le_coverRadius F
  have he : 1 ≤ Real.exp (logRootDisc F) := Real.one_le_exp (logRootDisc_nonneg'' F)
  have hlow : ∀ w : InfinitePlace F, 1 ≤ w (δ : F) := fun w => by
    have := (hbal w).1
    have h2 : 1 ≤ coverRadius F * Real.exp (logRootDisc F) := by nlinarith
    exact h2.trans this
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · rintro rfl
    have := hlow (InfinitePlace.mk σ)
    simp only [map_zero] at this
    norm_num at this
  · refine house_le_of_forall' fun w => (hbal w).2.trans (le_of_eq ?_)
    unfold differentSize
    rw [Real.exp_add, Real.exp_log (by linarith)]
  · refine house_le_of_forall' fun w => ?_
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (hlow w)

end Field

section Numerics

private theorem card_finsuppAntidiag_le (r a : ℕ) :
    ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card : ℝ) ≤ ((a : ℝ) + 1) ^ r := by
  classical
  have hle : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a, ∀ i, μ i < a + 1 := by
    intro μ hμ i
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := Finset.single_le_sum (f := (μ : Fin r → ℕ)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hμ.1] at h
    omega
  have hcard : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card ≤ (a + 1) ^ r := by
    calc _ ≤ (Finset.univ : Finset (Fin r → Fin (a + 1))).card := by
          refine Finset.card_le_card_of_injOn
            (fun μ i => if h : μ i < a + 1 then (⟨μ i, h⟩ : Fin (a + 1)) else 0) (by intro _ _; simp) ?_
          intro μ hμ ν hν hμν
          ext i
          have h := congrFun hμν i
          simpa [hle μ hμ i, hle ν hν i] using h
      _ = (a + 1) ^ r := by simp
  exact_mod_cast hcard

private theorem final_numeric (a r : ℕ) (Λ B D N : ℝ) (hΛ : 1 ≤ Λ) (hr : (r : ℝ) ≤ Λ) (hB : 1 ≤ B) (hD0 : 0 ≤ D)
    (hD : D ≤ Real.exp Λ) (hN : N ≤ ((a : ℝ) + 1) ^ r) :
    (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) +
      N * (Real.exp r * ((D * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) + Real.exp (2 * Λ)) *
        (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) ≤
    Real.exp (70 * (a + 1) ^ 2 * Λ) * B := by
  have hL0 : 0 ≤ Λ := by linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hB0 : 0 ≤ B := by linarith
  have h2L : 2 ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
  have h4e : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h4 : (4 : ℝ) ^ (r * a) ≤ Real.exp (2 * a * Λ) := by
    calc (4 : ℝ) ^ (r * a) ≤ Real.exp 2 ^ (r * a) := pow_le_pow_left₀ (by norm_num) h4e _
      _ = Real.exp (((r * a : ℕ) : ℝ) * 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * a * Λ) := Real.exp_le_exp.2 (by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hN' : N ≤ Real.exp (a * Λ) := by
    calc N ≤ ((a : ℝ) + 1) ^ r := hN
      _ ≤ Real.exp a ^ r := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (a : ℝ)]) _
      _ = Real.exp (r * a) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (a * Λ) := Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hr' : Real.exp r ≤ Real.exp Λ := Real.exp_le_exp.2 hr
  have h8 : Real.exp (8 * Λ) ^ a = Real.exp (a * (8 * Λ)) := (Real.exp_nat_mul _ _).symm
  have h40 : Real.exp (40 * Λ) ^ a = Real.exp (a * (40 * Λ)) := (Real.exp_nat_mul _ _).symm
  have h2ra : Real.exp (2 * r * a ^ 2) ≤ Real.exp (2 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have h4ra : Real.exp (2 * (a * 2) * r) ≤ Real.exp (4 * a * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have h4ra2 : Real.exp (4 * r * a ^ 2) ≤ Real.exp (4 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have two : ∀ E x y : ℝ, x ≤ B * Real.exp E → y ≤ B * Real.exp E → x + y ≤ B * Real.exp (E + Λ) := by
    intro E x y hx hy
    have := mul_le_mul_of_nonneg_right h2L (mul_nonneg hB0 (Real.exp_pos E).le)
    rw [Real.exp_add]
    nlinarith only [this, hx, hy]
  have one_le : ∀ E : ℝ, 0 ≤ E → ∀ x : ℝ, x ≤ Real.exp E → x ≤ B * Real.exp E := by
    intro E _ x hx
    nlinarith only [Real.exp_pos E, hx, hB]
  rw [h8, h40]
  have hin : D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ) ≤ Real.exp ((a + 3) * Λ) := by
    have e1 : Real.exp Λ * Real.exp ((a + 1) * Λ) = Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * Λ) ≤ Real.exp ((a + 2) * Λ) := Real.exp_le_exp.2 (by nlinarith only [mul_nonneg ha hL0, mul_nonneg (sq_nonneg (a : ℝ)) hL0, hL0])
    have e3 : Real.exp ((a + 3) * Λ) = Real.exp Λ * Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e4 := mul_le_mul_of_nonneg_right hD (Real.exp_pos ((a + 1) * Λ)).le
    have e5 := mul_le_mul_of_nonneg_right h2L (Real.exp_pos ((a + 2) * Λ)).le
    nlinarith only [e1, e2, e3, e4, e5]
  have hT1 : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
      (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul hr' (mul_le_mul hin (mul_le_mul_of_nonneg_left h2ra (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) = Real.exp ((2 * a ^ 2 + 11 * a + 4) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    refine one_le _ (by positivity) _ (hle.trans (heq.le.trans (Real.exp_le_exp.2 ?_)))
    nlinarith only [mul_nonneg ha hL0, mul_nonneg (sq_nonneg (a : ℝ)) hL0, hL0]
  have hEb : B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (mul_le_mul h4ra
        (mul_le_mul_of_nonneg_left h2ra (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
        Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    have hE : 0 ≤ (2 * a ^ 2 + 15 * a + 1) * Λ := by positivity
    refine two _ _ _ ?_ (one_le _ hE _ (hle.trans heq.le))
    exact le_mul_of_one_le_right hB0 (Real.one_le_exp hE)
  set Eb := B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) with hEbdef
  have hEb0 : 0 ≤ Eb := by positivity
  have hin2 : D * Eb + Real.exp (2 * Λ) ≤ B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) := by
    have hE3 : Real.exp Λ * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) =
        Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← Real.exp_add]; ring_nf
    refine two _ _ _ ?_ (one_le _ (by positivity) _ (Real.exp_le_exp.2 (by nlinarith only [mul_nonneg ha hL0, mul_nonneg (sq_nonneg (a : ℝ)) hL0, hL0])))
    calc D * Eb ≤ Real.exp Λ * (B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ)) :=
          mul_le_mul hD hEb hEb0 (Real.exp_pos _).le
      _ = B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← hE3]; ring
  have hT2 : N * (Real.exp r * ((D * Eb + Real.exp (2 * Λ)) *
      (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤ B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : N * (Real.exp r * ((D * Eb + Real.exp (2 * Λ)) *
        (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
        Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
      refine mul_le_mul hN' (mul_le_mul hr' (mul_le_mul hin2 (mul_le_mul_of_nonneg_left h4ra2 (Real.exp_pos _).le)
        (by positivity) (by positivity)) (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) = B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
      have : Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) = Real.exp (a * Λ) * (Real.exp Λ *
          (Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) * (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
        simp only [← Real.exp_add]; ring_nf
      rw [this]; ring
    exact hle.trans heq.le
  have hsum := two _ _ _ hT1 hT2
  refine hsum.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB0
  nlinarith only [mul_nonneg ha hL0, mul_nonneg (sq_nonneg (a : ℝ)) hL0, hL0]

end Numerics

theorem symbolLiftOf_holds : SymbolLiftOf := by
  intro hN hV hK hD hPow F _ _ r a s ℓ Λ B hP hB P hjet hle
  classical
  obtain ⟨hℓ0, hℓr, hΛ⟩ := hP.size
  have hs := hP.house_le
  have hlog : 0 ≤ Real.log (basisLoss F) := by unfold basisLoss; rw [Real.log_exp]; positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hdΛ : differentSize F ≤ Λ := by linarith
  have hΛ1 : 1 ≤ Λ := (one_le_differentSize F).trans hdΛ
  have hrΛ : (r : ℝ) ≤ Λ := by linarith [one_le_differentSize F]
  have hbl : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ := by
    refine (eight_mul_sq_le_basisLoss F).trans ?_
    calc basisLoss F = Real.exp (Real.log (basisLoss F)) := (Real.exp_log (by unfold basisLoss; positivity)).symm
      _ ≤ Real.exp Λ := Real.exp_le_exp.2 (by linarith [one_le_differentSize F])
  obtain ⟨δ, hδmem, hδne, hδh, hδi⟩ := exists_balanced_different F
  have hδΛ : house (δ : F) ≤ Real.exp Λ := hδh.trans (Real.exp_le_exp.2 hdΛ)
  choose Pd hPdjet hPdle using hD F r s ℓ Λ δ hP hδmem hδΛ
  have hsurj : Function.Surjective (value s) := fun x => (hP.system.lift x).imp fun c hc => hc.1
  have hmem := hPow F r a s δ hδne hsurj (fun i => ⟨Pd i, hPdjet i⟩) P hjet
  obtain ⟨κ, hκspan, hκle⟩ := hK F r s ℓ Λ hP
  have hκ0 : ∀ j, aeval s (κ j) = 0 := fun j => by
    have h : κ j ∈ relations s := hκspan ▸ Ideal.subset_span ⟨j, rfl⟩
    exact RingHom.mem_ker.1 h
  rw [← hκspan] at hmem
  obtain ⟨q, hq⟩ := exists_jetEq_of_mem_pow s κ hκ0 a P hmem
  have hδa : δ ^ a ≠ 0 := pow_ne_zero _ hδne
  choose c hc using fun f => smallRemainder F (q f) (δ ^ a) hδa
  obtain ⟨xr, hxr⟩ : ∃ xr : (Fin a → Fin (4 ^ r)) → 𝓞 F, ∀ f, xr f = q f - c f * δ ^ a := ⟨_, fun _ => rfl⟩
  have hμΛ : coverRadius F ≤ Real.exp Λ := by
    refine le_trans ?_ (Real.exp_le_exp.2 hdΛ)
    unfold differentSize
    rw [Real.exp_add, Real.exp_log (by linarith [two_le_coverRadius F])]
    have := Real.one_le_exp (logRootDisc_nonneg'' F)
    nlinarith [two_le_coverRadius F]
  have hxrh : ∀ f, house ((xr f : 𝓞 F) : F) ≤ Real.exp ((a + 1) * Λ) := by
    intro f
    have hδa' : house (((δ ^ a : 𝓞 F)) : F) ≤ Real.exp (a * Λ) := by
      push_cast
      calc house ((δ : F) ^ a) ≤ house (δ : F) ^ a := (house_pow _ _).le
        _ ≤ Real.exp Λ ^ a := pow_le_pow_left₀ (house_nonneg _) hδΛ a
        _ = Real.exp (a * Λ) := (Real.exp_nat_mul Λ a).symm
    apply house_le_of_forall'
    intro w
    rw [hxr f]
    calc w ((q f - c f * δ ^ a : 𝓞 F) : F) ≤ coverRadius F * w ((δ ^ a : 𝓞 F) : F) := hc f w
      _ ≤ Real.exp Λ * Real.exp (a * Λ) :=
          mul_le_mul hμΛ ((place_le_house' w _).trans hδa') (by positivity) (by positivity)
      _ = Real.exp ((a + 1) * Λ) := by rw [← Real.exp_add]; ring_nf
  have hκT : ∀ j, JetEq 1 (taylorAt s (κ j)) 0 := fun j => by
    simpa [hκ0 j] using jetEq_taylorAt_one s (κ j)
  have hKT : ∀ f : Fin a → Fin (4 ^ r), JetEq a (taylorAt s (∏ k, κ (f k))) 0 := fun f => by
    have h := (JetEq.prod_pow Finset.univ (α := fun k => taylorAt s (κ (f k)))
      (β := fun k => taylorAt s (κ (f k))) (fun _ => 1) (fun k _ => fun _ _ => rfl) (fun k _ => hκT (f k))).2
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    rwa [taylorAt_prod]
  obtain ⟨η₀, hη₀⟩ : ∃ η : MvPolynomial (Fin r) (𝓞 F), η = ∑ f, C (c f) * taylorAt s (∏ k, κ (f k)) :=
    ⟨_, rfl⟩
  have hη0 : JetEq a η₀ 0 := by
    have h := JetEq.sum Finset.univ (fun f _ => JetEq.C_mul (c f) (hKT f))
    simpa [← hη₀] using h
  have hsplit : (∑ f, C (q f) * taylorAt s (∏ k, κ (f k))) =
      ∑ f, C (xr f) * taylorAt s (∏ k, κ (f k)) + C (δ ^ a) * η₀ := by
    rw [hη₀, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hxr f]
    simp only [map_sub, map_mul]
    ring
  have hmain : JetEq (a + 1) (taylorAt s P) (∑ f, C (xr f) * taylorAt s (∏ k, κ (f k)) + C (δ ^ a) * η₀) :=
    hsplit ▸ hq
  have hhom := jetEq_homogeneousPart hη0
  have hPdJetZero : ∀ i, JetEq 1 (taylorAt s (Pd i)) 0 := fun i => by
    refine JetEq.trans' (JetEq.mono (hPdjet i) (by norm_num)) ?_
    intro μ hμ
    have : μ = 0 := by rwa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    subst this
    simp [coeff_C_mul, coeff_X]
  have hPi : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
      JetEq (a + 1) (taylorAt s (∏ i, Pd i ^ μ i)) (C (δ ^ a) * monomial μ 1) ∧
      JetEq a (taylorAt s (∏ i, Pd i ^ μ i)) 0 := by
    intro μ hμ
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := JetEq.prod_pow Finset.univ (α := fun i => taylorAt s (Pd i)) (β := fun i => C δ * X i)
      (fun i => μ i) (fun i _ => hPdjet i) (fun i _ => hPdJetZero i)
    simp only [hμ.1] at h
    have e2 : (∏ i, (C δ * X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) = C (δ ^ a) * monomial μ 1 := by
      have hm : (monomial μ (1 : 𝓞 F)) = ∏ i, (X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
        intro i; simp
      rw [hm, ← hμ.1, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow]
    rw [taylorAt_prod_pow, ← e2]
    exact h
  have hlift : ∀ x : 𝓞 F, ∃ Q : MvPolynomial (Fin r) ℤ,
      PolyLe ℓ 1 Q (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧ aeval s Q = x := by
    intro x
    obtain ⟨cx, hcx, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨Q, hQ, hQs⟩ := (hN F r 1 1 1 s ℓ _ 0 hs).2.2 cx hw
    exact ⟨Q, hQ, hQs.trans hcx⟩
  choose Lx hLx hLxs using fun f => hlift (xr f)
  choose Le hLe hLes using fun μ : Fin r →₀ ℕ => hlift (η₀.coeff μ)
  have hmulN : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), PolyLe ℓ k P B → PolyLe ℓ k' P' B' →
      PolyLe ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) :=
    fun k k' P P' B B' => (hN F r k k' 0 s ℓ B B' hs).2.1 P P'
  have hKle : ∀ f : Fin a → Fin (4 ^ r), PolyLe ℓ (a * 2) (∏ k, κ (f k))
      (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := fun f => by
    have h := PolyLe.prod_pow hmulN Finset.univ (fun k => κ (f k)) (fun _ => 1) (k := 2)
      (Real.exp_pos _).le (fun k _ => hκle (f k))
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    convert h using 2
  refine ⟨∑ f, Lx f * ∏ k, κ (f k) +
    ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, Pd i ^ μ i, ?_, ?_⟩
  · have h1 : JetEq (a + 1) (taylorAt s (∑ f, Lx f * ∏ k, κ (f k)))
        (∑ f, C (xr f) * taylorAt s (∏ k, κ (f k))) := by
      rw [taylorAt_sum]
      refine JetEq.sum _ fun f _ => ?_
      rw [taylorAt_mul]
      have h := JetEq.mul (m := 0) (k := a) (α := taylorAt s (Lx f)) (β := C (xr f))
        (by simpa [hLxs f] using jetEq_taylorAt_one s (Lx f)) (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (fun _ _ => rfl) (hKT f)
      rwa [zero_add] at h
    have h2 : JetEq (a + 1) (taylorAt s (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, Pd i ^ μ i))
        (C (δ ^ a) * ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (η₀.coeff μ)) := by
      rw [taylorAt_sum, Finset.mul_sum]
      refine JetEq.sum _ fun μ hμ => ?_
      rw [taylorAt_mul]
      have h := JetEq.mul (m := 0) (k := a) (α := taylorAt s (Le μ)) (β := C (η₀.coeff μ))
        (by simpa [hLes μ] using jetEq_taylorAt_one s (Le μ)) (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (hPi μ hμ).1 (hPi μ hμ).2
      rw [zero_add] at h
      convert h using 1
      rw [C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_comm]
    have h3 := JetEq.C_mul (δ ^ a) (JetEq.symm' hhom)
    have h4 := JetEq.add h1 (JetEq.trans' h2 h3)
    rw [← taylorAt_add] at h4
    exact JetEq.trans' h4 (JetEq.symm' hmain)
  · have hT1 : ∀ f : Fin a → Fin (4 ^ r), PolyLe ℓ (4 * a + 1) (Lx f * ∏ k, κ (f k))
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
          (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := fun f => by
      have h := hmulN 1 (a * 2) _ _ _ _ (hLx f) (hKle f)
      refine PolyLe.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hxrh f
    have hS1 := PolyLe.sum Finset.univ (fun f _ => hT1 f)
    have hcoef : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        house ((η₀.coeff μ : 𝓞 F) : F) ≤ B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
      intro μ hμ
      have hdeg : μ.degree = a := by
        rw [Finset.mem_finsuppAntidiag] at hμ; rw [Finsupp.degree_eq_sum]; exact hμ.1
      have hc := hmain μ (by omega)
      have hc' : (taylorAt s P).coeff μ =
          ∑ f, xr f * (taylorAt s (∏ k, κ (f k))).coeff μ + δ ^ a * η₀.coeff μ := by
        rw [hc, show ∀ p q : MvPolynomial (Fin r) (𝓞 F), (p + q).coeff μ = p.coeff μ + q.coeff μ from
          fun p q => by simp, coeff_sum, coeff_C_mul]
        simp only [coeff_C_mul]
      have hδF : (δ : F) ≠ 0 := by exact_mod_cast hδne
      have he : ((η₀.coeff μ : 𝓞 F) : F) = ((δ : F)⁻¹) ^ a *
          (((taylorAt s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((xr f : 𝓞 F) : F) *
            (((taylorAt s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) := by
        have hinv : (δ : F) ^ a * ((δ : F)⁻¹) ^ a = 1 := by rw [← mul_pow, mul_inv_cancel₀ hδF, one_pow]
        rw [hc']; push_cast; linear_combination (-((η₀.coeff μ : 𝓞 F) : F)) * hinv
      have hA : house (((taylorAt s P).coeff μ : 𝓞 F) : F) ≤ B := by
        have h := hle μ (by omega)
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hKc : ∀ f : Fin a → Fin (4 ^ r), house ((((taylorAt s (∏ k, κ (f k))).coeff μ : 𝓞 F)) : F) ≤
          Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := by
        intro f
        have h := (hN F r (a * 2) 0 (a + 1) s ℓ _ 0 hs).1 _ (hKle f) μ (by omega)
        push_cast at h
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hS : house (∑ f, ((xr f : 𝓞 F) : F) * (((taylorAt s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) ≤
          (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
        refine (house_sum_le_sum_house _ _).trans ?_
        refine (Finset.sum_le_sum fun f _ => (house_mul_le _ _).trans
          (mul_le_mul (hxrh f) (hKc f) (house_nonneg _) (by positivity))).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [← pow_mul]
      rw [he]
      calc house (((δ : F)⁻¹) ^ a * (((taylorAt s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((xr f : 𝓞 F) : F) *
            (((taylorAt s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)))
          ≤ house ((δ : F)⁻¹) ^ a * (house (((taylorAt s P).coeff μ : 𝓞 F) : F) + house (((-1 : ℤ) : F)) *
            house (∑ f, ((xr f : 𝓞 F) : F) * (((taylorAt s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F))) := by
            refine (house_mul_le _ _).trans ?_
            rw [← house_pow]
            exact mul_le_mul_of_nonneg_left ((house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _)))
              (house_nonneg _)
        _ ≤ 1 ^ a * (B + 1 * ((4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))))) := by
            simp only [house_intCast, abs_neg, abs_one, Int.cast_one, one_mul]
            exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) hδi a) (by linarith [hA, hS])
              (add_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
        _ = _ := by ring
    have hT2 : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        PolyLe ℓ (4 * a + 1) (Le μ * ∏ i, Pd i ^ μ i)
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
          Real.exp (2 * Λ)) * (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) := fun μ hμ => by
      have hsum : ∑ i, μ i = a := (Finset.mem_finsuppAntidiag.1 hμ).1
      have hPile := PolyLe.prod_pow hmulN Finset.univ Pd (fun i => μ i) (k := 4) (Real.exp_pos _).le
        (fun i _ => hPdle i)
      simp only [hsum, Nat.cast_ofNat] at hPile
      have h := hmulN 1 (a * 4) _ _ _ _ (hLe μ) hPile
      refine PolyLe.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hcoef μ hμ
    have htot := PolyLe.add hS1 (PolyLe.sum _ hT2)
    refine PolyLe.mono htot le_rfl ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← pow_mul]
    exact final_numeric a r Λ B _ _ hΛ1 hrΛ hB (by positivity) hbl (card_finsuppAntidiag_le r a)

end AbcNumberFields.DegreeFree
