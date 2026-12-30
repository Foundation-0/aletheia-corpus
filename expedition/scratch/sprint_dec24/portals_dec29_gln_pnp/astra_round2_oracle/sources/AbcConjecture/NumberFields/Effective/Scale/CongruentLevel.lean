import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep

theorem mul_exp_le_rpow_neg_half {J t k x : ℝ} (hJ : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (hexp : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ
  have hi0 : 0 ≤ J⁻¹ := inv_nonneg.2 hJ0.le
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)
  have e0 := (Real.exp_pos (-t)).le
  calc k * Real.exp x ≤ t * Real.exp x := mul_le_mul_of_nonneg_right hk (Real.exp_pos x).le
    _ ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul hexp hexp e0 hi0) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

theorem ht_neg_le_rpow {J : ℝ} (hJ : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  rw [e]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hJ0, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  rw [h32]
  nlinarith

theorem sq_mul_log_le {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (h30 : t ^ 30 ≤ J ^ (1 / 10 : ℝ)) (hexp : Real.exp (-t) ≤ J⁻¹)
    (hJ : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have hJ0 : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have hJw : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    norm_num
  have ht1 : 1 ≤ t := by linarith
  have ht2 : t ^ 2 ≤ w := (pow_le_pow_right₀ ht1 (by norm_num)).trans h30
  have hw1 : 1 ≤ w := (one_le_pow₀ ht1).trans ht2
  have hlogJ : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp hJ0]
    rw [Real.exp_neg] at hexp
    exact (inv_le_inv₀ (Real.exp_pos t) hJ0).1 hexp
  rcases Nat.eq_zero_or_pos X with hX0 | hXpos
  · subst hX0
    have e : (186 : ℝ) * ((0 : ℕ) : ℝ) ^ 2 * Real.log (2 * k * ((0 : ℕ) : ℝ)) = 0 := by simp
    linarith
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hXpos
  have harg1 : (1 : ℝ) ≤ 2 * k * X := by nlinarith
  have a1 : 2 * (k : ℝ) ≤ t * t := by nlinarith
  have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul a1 hX (Nat.cast_nonneg _) (by positivity)
  have a3 : t * t * w ≤ w * w := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have a4 : w * w ≤ w ^ 10 := by
    rw [← pow_two]
    exact pow_le_pow_right₀ hw1 (by norm_num)
  have hlog : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by linarith) (by rw [hJw]; linarith)).trans hlogJ
  have hlog0 : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg harg1
  have hXw2 : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ 186 * w ^ 2 * t :=
        mul_le_mul (by linarith) hlog hlog0 (by positivity)
    _ ≤ t * w ^ 2 * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg w)) (by linarith)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg w)
    _ ≤ w ^ 10 := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hw1 (by norm_num)
    _ = J := hJw.symm


namespace Ctx
variable {A : Arith} {d : Degree A} {n : ℕ} {K : Ctx d n}

theorem error_add_sqrt_le_two_mul (h : K.Nums) (hlam : (K.Q : ℝ) ^ 61 ≤ K.lam) (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.er 60 + 1 + K.S.lam * √(n / K.k) ≤ 2 * K.er 60 := by
  have e61 : 1 ≤ K.er 61 := (one_le_div (h.pow_pos' 61)).2 hlam
  have m := h.hundred_mul_er_le_of_lt (i := 60) (j := 61) (by norm_num)
  have hQ := h.pow_pos' 120
  have h60 : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) := div_pos one_pos (mul_pos (by norm_num) (h.pow_pos' 60))
  have hsq : (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) := by ring
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [hsq, hk, div_le_div_iff₀ (h.pow_pos' 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.n_le' (mul_le_mul_of_nonneg_right h.Q_ge' hQ.le) (mul_pos (by norm_num) hQ).le h.Q_pos.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq h60.le)
  have hl : K.S.lam * √((n : ℝ) / K.k) ≤ K.er 60 / 10 := by
    calc K.S.lam * √((n : ℝ) / K.k) ≤ K.S.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.lam_pos.le
      _ = K.er 60 / 10 := by simp only [Ctx.er]; ring
  linarith

end Ctx

theorem hasConOfPreOf : HasConOfPreOf := by
  intro kits hPB hNP A d n S b C J t Q hpre
  have hED : Fiber.ExistsDatum := by have k := kits.fib; unfold Fiber.FiberLemmas at k; casesm* _ ∧ _; assumption
  have hOff : Fiber.OffNodesOfAdmissible := by have k := kits.fib; unfold Fiber.FiberLemmas at k; casesm* _ ∧ _; assumption
  have hFin : Fiber.FibFin := by have k := kits.fib; unfold Fiber.FiberLemmas at k; casesm* _ ∧ _; assumption
  have hMono : TrackingMono := by have k := kits.rep; unfold RepresentativeLaws at k; casesm* _ ∧ _; assumption
  have hSmul : RepSmul := by have k := kits.rep; unfold RepresentativeLaws at k; casesm* _ ∧ _; assumption
  have hNF : Fiber.NumFib := kits.fibNum
  have hC6 : Exact.C6 := kits.exact.c6
  have hN := hNP S b C J t Q hpre
  obtain ⟨hyp494, htlam, -, htJ, hexp⟩ := hPB S b C J t Q hpre
  set K := mkCtx S b J t Q with hK
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) hpre.Q_ge : 1 ≤ Q)
  have hQt : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi => (pow_le_pow_right₀ hQ1 hi).trans hpre.t_ge
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hkR : (K.k : ℝ) = (Q : ℝ) ^ 122 := by show ((Q ^ 122 : ℕ) : ℝ) = _; push_cast; rfl
  have hkt : (K.k : ℝ) ≤ t := hkR ▸ hQt 122 (by norm_num)
  have hk2 : 2 ≤ K.k := hN.nodes.1
  have hkpos : 0 < K.k := by omega
  have hJQ : (Q : ℝ) ^ 60 ≤ J := hN.J_ge
  have hJ1 : (1 : ℝ) ≤ J := (one_le_pow₀ hQ1).trans hJQ
  have hJ9 : (9 : ℝ) ≤ J := by
    have h100 : (100 : ℝ) ≤ Q := by exact_mod_cast hpre.Q_ge
    have := pow_le_pow_right₀ hQ1 (by norm_num : 1 ≤ 60)
    rw [pow_one] at this
    linarith
  have hlam61 : (K.Q : ℝ) ^ 61 ≤ K.lam :=
    (hQt 61 (by norm_num)).trans ((le_self_pow₀ ht1 (by norm_num)).trans htlam)
  intro σ _ _ Z z α γ a y hin
  have hfin : A.Fin' y := hin.rp.1.1
  obtain ⟨F⟩ := hED Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 hin.conf hin.ne
    (fun v w e => Fin.ext (by simpa using e))
    (fun v => by
      have := v.isLt
      rw [abs_of_nonneg (by positivity)]
      omega)
    hkpos hfin hin.slim.1
  have hok : ∀ s : ℕ, F.IsAdmissibleFiberPoint (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.fib (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := by
      have hgap : z γ + t ^ 2 ≤ z α := hin.gap
      exact mul_exp_le_rpow_neg_half hJ1 (by linarith) hkt hexp (by linarith)
    have hht : ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := ht_neg_le_rpow hJ9 s hs
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      hin.sum.trans ((hQt 28 (by norm_num)).trans (le_self_pow₀ ht1 (by norm_num)))
    have hk9 : (K.k : ℝ) ≤ t ^ 9 := hkt.trans (le_self_pow₀ ht1 (by norm_num))
    have hk10 : (K.k : ℝ) ≤ t ^ 10 := hkt.trans (le_self_pow₀ ht1 (by norm_num))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    obtain ⟨-, hD, -, hrep⟩ := hNF F S b C J t a _ _ _ (-(s : ℤ), 1) hpre.num hpre.big hpre.n_pos hin.ne
      hin.conf.1 hfin hin.rp.2 hsum hin.il ⟨hkpos, hk9⟩ hk10 hρ hin.slim.2 (hok s) hht
    have fib := hFin F S (-(s : ℤ), 1) hfin (hok s)
    have h2 := hSmul S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast hkpos.ne' : (K.k : ℝ≥0) ≠ 0)] at h2
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · show J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      have := sq_nonneg J
      push_cast
      linarith
    · refine hMono S _ _ _ _ _ _ _ _ _ h2 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left (Ctx.error_add_sqrt_le_two_mul hN hlam61 hkR) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · have h56 : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        show ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith
  · have o0 : F.E.Off (0, 1) := by simpa [qq] using hOff F (0, 1) (by simpa using hok 0)
    have os : F.E.Off (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [qq] using hOff F _ (hok s)
    obtain ⟨c, hc1, hc2, hc3⟩ := hC6 A d K.k F.E (-(s : ℤ)) u G L a₀ hk2 (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2 hu)) o0 os hL
    refine ⟨c, hc1, hc2, ?_⟩
    have e0 : F.fib (-((0 : ℕ) : ℤ), 1) = F.E.fib (0, 1) := by simp [Fiber.Datum.fib, qq]
    have es : F.fib (-(s : ℤ), 1) = F.E.fib (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [Fiber.Datum.fib, qq, Int.cast_one]
    show (L : ℝ) * Steps.lenAt A u G ((F.fib (-((0 : ℕ) : ℤ), 1)).step c)
        ((F.fib (-(s : ℤ), 1)).step ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (F.fib (-((0 : ℕ) : ℤ), 1)) + K.J
    rw [e0, es]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.lab v]
      exact d.D_mv (F.g v) hfin
    have hRR : F.E.RR = K.k * K.ρ₀ := by
      simp only [HarderNarasimhan.Data.RR, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by
      have h1 : K.k * K.ρ₀ ≤ K.ρ := hN.nodes.2.1
      have h2 : (K.ρ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      exact (Nat.cast_le.2 h1).trans h2
    have h30 : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ ht1 (by omega)).trans htJ
    have htail := sq_mul_log_le (by linarith) hkpos hkt hX h30 hexp hJ1
    have hKJ : K.J = J := rfl
    unfold Exact.Tot
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hRR, F.H_eq, hKJ]
    linarith

end AbcNumberFields.E.Scale
