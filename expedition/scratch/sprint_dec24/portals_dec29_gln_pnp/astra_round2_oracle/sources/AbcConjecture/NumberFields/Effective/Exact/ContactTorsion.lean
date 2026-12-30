import AbcConjecture.NumberFields.Effective.Exact.StatementCurveLemma

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations AbcFoundations.Arith HCone

variable {A : Arith} (d : Degree A) {k : ℕ} (E : IntegerNodeData A k)

theorem sum_range_deg_step_eq (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

theorem sum_tauAt_ev_le (h₀ : E.Off (0, 1)) (s : Finset Nat.Primes) (e : ℕ) :
    ∑ ℓ ∈ s, A.tauAt ℓ (Contact.ev 0 (e + 1)) (E.Gam (e + 1)) * Real.log ℓ ≤
      d.deg (E.Gam e) - d.deg (E.Gam (e + 1)) + d.deg ((E.fib (0, 1)).step ((E.RR : ℝ) - e)) +
        4 * mg (2 * e + 2) := by
  have word := word_Gam E.toData E.fin
  have part : ∑ ℓ ∈ s, Real.log ℓ * A.tauAt ℓ (Contact.ev 0 (e + 1)) (E.Gam (e + 1)) ≤
      A.tau (Contact.ev 0 (e + 1)) (E.Gam (e + 1)) :=
    (summable_tau (d.summable (Contact.ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : qq (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [qq]
  have im : img (Contact.ev 0 (e + 1)) (E.Gam (e + 1)) = (E.fib (0, 1)).step ((E.RR : ℝ) - e) := by
    have h := PointEval.img_evRow (p := (0, 1)) E (by rw [hq]; exact h₀) e
    rw [hq] at h
    exact h
  have h₁ := Contact.vol_ev_le d (word (e + 1))
  have h₂ := Contact.deg_img_mulFirstVarMatrix_le d (word e)
  have h₄ : mg (e + 1 + 1) ≤ mg (2 * e + 2) := margin_mono₂ (by omega)
  have h₅ : mg (2 * e + 1) ≤ mg (2 * e + 2) := margin_mono₂ (by omega)
  rw [Degree.vol, Contact.ker_ev_Gam E h₀, im] at h₁
  simp only [mul_comm _ (Real.log _)]
  linarith

theorem sum_contactTorsion_mul_log_le : C1 := by
  intro A d k E h₀ s
  have word := word_Gam E.toData E.fin
  have hq : qq (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [qq]
  have lab : HarderNarasimhan.IsIntegerLabel (E.fib (0, 1)) E.RR := by
    have h := PointEval.intLab_fib (p := (0, 1)) E (by rw [hq]; exact h₀)
    rw [hq] at h
    exact h
  have hD := d.Dnu_eq_sum (Twist.triv A) (fin_fib E.toData E.fin (0, 1)) lab
  simp only [d.Dnu_triv, d.degTw_triv] at hD
  have lhs : ∑ ℓ ∈ s, Contact.evalZeroTorsion E ℓ * Real.log ℓ =
      ∑ e ∈ Finset.range (2 * E.RR), ∑ ℓ ∈ s, A.tauAt ℓ (Contact.ev 0 (e + 1)) (E.Gam (e + 1)) * Real.log ℓ := by
    simp only [Contact.evalZeroTorsion, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.D_nonneg (E.fin v)
  unfold Tot
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.RR with hR | hR
  · have exists_place_above₆ : d.D (E.fib (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [exists_place_above₆, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.RR),
        ∑ ℓ ∈ s, A.tauAt ℓ (Contact.ev 0 (e + 1)) (E.Gam (e + 1)) * Real.log ℓ ≤
          (d.deg (E.Gam e) - d.deg (E.Gam (e + 1))) + d.deg ((E.fib (0, 1)).step ((E.RR : ℝ) - e)) +
            4 * mg (4 * E.RR) := fun e he => by
      have step := sum_tauAt_ev_le d E h₀ s e
      have margin : mg (2 * e + 2) ≤ mg (4 * E.RR) := margin_mono₂ (by have := Finset.mem_range.1 he; omega)
      linarith
    have tele : ∑ e ∈ Finset.range (2 * E.RR), (d.deg (E.Gam e) - d.deg (E.Gam (e + 1))) =
        d.deg (E.Gam 0) - d.deg (E.Gam (2 * E.RR)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.RR), d.deg ((E.fib (0, 1)).step ((E.RR : ℝ) - e)) =
        -d.D (E.fib (0, 1)) := by
      rw [sum_range_deg_step_eq, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, tele, steps, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have gam := SectionHeight.gam_small E d hR (e := 2 * E.RR) (by omega) ∅
    simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at gam
    have top := d.nonpos _ (word 0)
    have margin := Contact.margin_le hR (Contact.one_le_H E hR)
    linarith

end AbcNumberFields.E.Exact
