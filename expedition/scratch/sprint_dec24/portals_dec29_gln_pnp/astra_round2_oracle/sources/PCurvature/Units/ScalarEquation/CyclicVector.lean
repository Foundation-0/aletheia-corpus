import PCurvature.Units.ScalarEquation.Fuchs

noncomputable section
namespace PCurvatureTheory.Diag.Scalar
open Polynomial Matrix
open scoped PowerSeries
variable {K : Type*} [Field K] [CharZero K] {k : ℕ} (S : Sys K (Fin k))

theorem exists_chain (n : ℕ) (h : Fin k → K[X]) : ∃ w, Chain S n w ∧ ∀ j, w 0 j = S.q ^ n * h j := by
  induction n generalizing h with
  | zero => exact ⟨fun _ => h, by simp [Chain]⟩
  | succ n ih =>
    obtain ⟨w, hw, h0⟩ := ih fun j => C (n + 1 : K) * derivative S.q * h j + S.q * derivative (h j) + ∑ l, h l * S.A l j
    refine ⟨fun | 0 => fun j => S.q ^ (n + 1) * h j | i + 1 => w i, ?_, fun _ => rfl⟩
    rintro (_ | i) hi j
    · simp only [h0, derivative_mul, derivative_pow_succ, mul_assoc, ← Finset.mul_sum]; ring
    · exact hw i (by omega) j

theorem exists_cyclic : ∃ w, Chain S k w ∧ (Matrix.of fun n : Fin k => w n).det.coeff 0 ≠ 0 := by
  obtain ⟨Z, hZ⟩ := S.isUnit_fund.exists_left_inv
  obtain ⟨u, hu⟩ := (S.isUnit_coe_q.pow k).exists_right_inv
  let y : Fin k → K⟦X⟧ := fun j => .X ^ j.1
  obtain ⟨w, hw, h0⟩ := exists_chain S k fun j => PowerSeries.trunc k (u * (y ᵥ* Z) j)
  let z (n : ℕ) (j) := ∑ l, (w n l : K⟦X⟧) * S.fund l j
  have hz (j n) (hn : n ≤ k) : (PowerSeries.derivative (R := K))^[n] (z 0 j) = z n j := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      apply S.isUnit_coe_q.mul_left_cancel
      trans ∑ l, ((S.q : K⟦X⟧) * (derivative (w n l) : K[X]) * S.fund l j + w n l * (S.q * PowerSeries.derivative (S.fund l j)))
      · simp only [z, map_sum, Derivation.leibniz, PowerSeries.derivative_coe, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have this (l) := congr_arg coeToPowerSeries.ringHom (hw n hn l)
      simp only [map_mul, map_add, map_sum, coeToPowerSeries.ringHom_apply] at this
      simp only [z, Sys.solves_iff.1 S.solves_fund, Finset.mul_sum, ← mul_assoc, this, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
  have hy (j) : .X ^ k ∣ z 0 j - y j := by
    have : y j = ∑ l, (y ᵥ* Z) l * S.fund l j := congr_fun (show y = y ᵥ* Z ᵥ* S.fund by simp [hZ]) j
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l _ => ?_
    obtain ⟨t, ht⟩ : .X ^ k ∣ (PowerSeries.trunc k (u * (y ᵥ* Z) l) : K⟦X⟧) - u * (y ᵥ* Z) l :=
      PowerSeries.X_pow_dvd_iff.2 fun m hm => by simp [PowerSeries.coeff_trunc, hm]
    refine ⟨(S.q : K⟦X⟧) ^ k * t * S.fund l j, ?_⟩
    rw [h0, coe_mul, coe_pow]
    linear_combination (S.q : K⟦X⟧) ^ k * S.fund l j * ht + (y ᵥ* Z) l * S.fund l j * hu
  have : constantCoeff.mapMatrix (Matrix.of fun n : Fin k => w n) = diagonal fun n : Fin k => (n.1.factorial : K) := by
    ext n j
    have := PowerSeries.constantCoeff_iterate_derivative (z 0 j) n
    have h := PowerSeries.X_pow_dvd_iff.1 (hy j) n n.2
    rw [map_sub, sub_eq_zero] at h
    rw [hz j n n.2.le, h] at this
    simpa [z, y, S.constantCoeff_fund_apply, one_apply, PowerSeries.coeff_X_pow, diagonal_apply, Fin.val_inj] using this
  refine ⟨w, hw, ?_⟩
  rw [← constantCoeff_apply, RingHom.map_det, this]
  simp [Finset.prod_eq_zero_iff, Nat.factorial_ne_zero]

structure Cyclic (W : Matrix (Fin k) (Fin k) K[X]) (d : K[X]) (a : Fin k → K[X]) : Prop where
  monic : d.Monic
  pos : 0 < d.natDegree
  zero : d.eval 0 ≠ 0
  dvd : S.q * W.det ∣ d
  degree (n) : (a n).natDegree < d.natDegree
  eq : d • (S.q • W.map derivative + W * S.A) =
    S.q • ((Matrix.of fun i n : Fin k => if i.1 + 1 = k then a n else if n.1 = i + 1 then d else 0) * W)

theorem exists_equation (hS : S.Tame) : ∃ W d a, Cyclic S W d a := by
  obtain ⟨w, hw, h0⟩ := exists_cyclic S
  set W := Matrix.of fun n : Fin k => w n
  have hW : W.det ≠ 0 := fun h => h0 (by simp [h])
  have hq := mul_ne_zero S.q_ne_zero hW
  let c := C (S.q * W.det).leadingCoeff⁻¹
  have hm : (S.q * W.det * c).Monic := monic_mul_leadingCoeff_inv hq
  set d := S.q * W.det * c * (X + C 1) with hd
  have monic : d.Monic := hm.mul (monic_X_add_C 1)
  have pos : 0 < d.natDegree := by rw [hm.natDegree_mul (monic_X_add_C 1), natDegree_X_add_C]; omega
  obtain ⟨a, ha⟩ : ∃ a, a ᵥ* W = d • w k := ⟨(S.q * c * (X + C 1)) • (w k ᵥ* W.adjugate), by
    rw [smul_vecMul, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, smul_smul, hd]; congr 1; ring⟩
  have ha (j) : ∑ n, a n * w n j = d * w k j := congr_fun ha j
  refine ⟨W, d, a, monic, pos, ?_, ⟨_, mul_assoc ..⟩, fun n => ?_, ?_⟩
  · simp [hd, c, ← coeff_zero_eq_eval_zero, h0, hW, S.unit.ne_zero, S.q_ne_zero]
  · have : Nonempty (Fin k) := ⟨n⟩
    obtain ⟨m, hm⟩ := Finite.exists_max fun n => (a n).natDegree
    refine (hm n).trans_lt (not_le.1 fun h => ?_)
    have := fuchs hS hw hW (a := Fin.snoc a (-d)) (fun j => by simp [Fin.sum_univ_castSucc, ha]) (d := (a m).natDegree)
      (Fin.lastCases (by simpa) (by simpa)) m.castSucc m.2
    rw [show a m = 0 by simpa using this, natDegree_zero] at h
    omega
  · refine Matrix.ext fun i j => ?_
    simp only [Matrix.smul_apply, Matrix.add_apply, map_apply, mul_apply, of_apply, smul_eq_mul, W, ← hw i i.2]
    split_ifs with h
    · rw [ha, h]; ring
    · have hi : i.1 + 1 < k := by omega
      rw [Fintype.sum_eq_single (⟨i + 1, hi⟩ : Fin k) fun n hn => ?_]
      · simp [mul_left_comm]
      · have : n.1 ≠ i.1 + 1 := Fin.val_ne_of_ne hn
        simp [this]

end PCurvatureTheory.Diag.Scalar
