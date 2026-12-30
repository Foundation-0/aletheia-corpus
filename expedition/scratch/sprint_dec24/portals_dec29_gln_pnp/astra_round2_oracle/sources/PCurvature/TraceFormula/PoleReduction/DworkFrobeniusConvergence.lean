import PCurvature.TraceFormula.PoleReduction.GaussNormBounds
import PCurvature.Basic.FundamentalMatrix
import Mathlib.RingTheory.PowerSeries.Expand

namespace PCurvatureTheory.Trace.Poles
open Polynomial Finset
open scoped PowerSeries Nat
variable {K ι : Type*} [NormedField K] [IsUltrametricDist K] [Fintype ι] {a b : ℝ} {F G Y : Matrix ι ι K⟦X⟧}

def UpTo (k : ℕ) (b : ℝ) (F : Matrix ι ι K⟦X⟧) : Prop := ∀ i j, ∀ l ≤ k, ‖PowerSeries.coeff l (F i j)‖ ≤ b

theorem UpTo.mul {k : ℕ} (hF : UpTo k a F) (hG : UpTo k b G) : UpTo k (a * b) (F * G) := fun i j l hl => by
  rw [Matrix.mul_apply, map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨i, mem_univ _⟩ fun m _ =>
    coeff_mul_le (fun _ h => hF _ _ _ (h.trans hl)) fun _ h => hG _ _ _ (h.trans hl)

theorem exists_upTo {Q : ℕ} (hQ : 1 < Q) (hF : ∀ i j, GaussNormLe₃ a (F i j)) (hG : ∀ i j, GaussNormLe₃ b (G i j)) (h : Y = F * Y.map (stretch Q) * G)
    {ε : ℝ} (hε : 0 < ε) : ∃ C, ∀ k : ℕ, UpTo k (C * Real.exp (ε * k)) Y := by
  obtain ⟨N, hN⟩ := exists_nat_ge (a * b / ε)
  obtain ⟨C, hC⟩ := Finite.exists_le fun x : ι × ι × Fin (2 * N + 1) => ‖PowerSeries.coeff x.2.2 (Y x.1 x.2.1)‖
  refine ⟨|C|, fun k => ?_⟩
  induction k using Nat.strong_induction_on with | _ k ih =>
  by_cases hk : k ≤ 2 * N
  · exact fun i j l hl => (hC (i, j, ⟨l, by omega⟩)).trans ((le_abs_self C).trans
      (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))))
  have h1 : UpTo k (|C| * Real.exp (ε * (k / 2 : ℕ))) (Y.map (stretch Q)) := fun i j l hl => by
    simp only [Matrix.map_apply, stretch, PowerSeries.coeff_mk]
    split_ifs
    · exact ih (k / 2) (by omega) i j _ (Nat.div_le_div hl hQ (by simp))
    · rw [norm_zero]; positivity
  have h2 := (UpTo.mul (fun i j l _ => hF i j l) h1).mul fun i j l _ => hG i j l
  rw [← h] at h2
  refine fun i j l hl => (h2 i j l hl).trans ?_
  have : a * b ≤ Real.exp (ε * N) := by linarith [Real.add_one_le_exp (ε * N), (div_le_iff₀ hε).1 hN]
  calc _ = |C| * (a * b * Real.exp (ε * (k / 2 : ℕ))) := by ring
    _ ≤ |C| * (Real.exp (ε * N) * Real.exp (ε * (k / 2 : ℕ))) := by gcongr
    _ ≤ _ := by rw [← Real.exp_add, ← mul_add, ← Nat.cast_add]; gcongr; omega

variable [CharZero K] [DecidableEq ι] {S : Sys K ι}

theorem solvable_of_upTo (hq : Unital S.q) (inv : S.fund * Y = 1) (h : ∀ ε > 0, ∃ C, ∀ k : ℕ, UpTo k (C * Real.exp (ε * k)) S.fund)
    (h' : ∀ ε > 0, ∃ C, ∀ k : ℕ, UpTo k (C * Real.exp (ε * k)) Y) : Solvable S := fun ε hε => by
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ > 0, ε = δ * (2 * S.deg + 1) := ⟨ε / (2 * S.deg + 1), by positivity, by field_simp⟩
  obtain ⟨C, hC⟩ := h δ hδ
  obtain ⟨D, hD⟩ := h' δ hδ
  refine ⟨C * D, fun n i j k => ?_⟩
  have h1 : UpTo (n * S.deg) (1 * (‖(n ! : K)‖ * (C * Real.exp (δ * (n * S.deg + n : ℕ)))))
      ((S.q : K⟦X⟧) ^ n • S.fund.map (PowerSeries.derivative (R := K))^[n]) := fun i j l hl => by
    refine coeff_mul_le (fun m _ => (le_unital hq).pow n m) fun m hm => ?_
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_ascFactorial (m + 1) n
    rw [Matrix.map_apply, coeff_iterate, hc, Nat.cast_mul, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)) (hC _ _ _ _ (by omega))
      (norm_nonneg _) (norm_nonneg _)
  have h2 := h1.mul (hD _) i j
  rw [S.solves_fund.higher, Matrix.mul_assoc, inv, Matrix.mul_one] at h2
  have h3 (l) (hl : l ≤ n * S.deg) : ‖(higher S.q S.A n i j).coeff l‖ ≤ C * D * Real.exp (δ * (2 * S.deg + 1) * n) * ‖(n ! : K)‖ := by
    convert h2 l hl using 1
    · simp
    rw [show δ * (2 * S.deg + 1) * n = δ * (n * S.deg + n : ℕ) + δ * (n * S.deg : ℕ) by push_cast; ring, Real.exp_add]
    ring
  by_cases hk : k ≤ n * S.deg
  · exact h3 k hk
  rw [coeff_eq_zero_of_natDegree_lt ((natDegree_higher_le S.natDegree_q_lt.le (fun i j => (S.natDegree_A_lt i j).le) n i j).trans_lt
    (not_le.1 hk)), norm_zero]
  exact (norm_nonneg _).trans (h3 _ le_rfl)

theorem solvable_of_frobenius {Q : ℕ} {g g' : Matrix ι ι K⟦X⟧} (h : IsFrobenius S Q g) (inv : g * g' = 1) (hg' : ∀ i j, GaussNormLe₃ b (g' i j)) :
    Solvable S := by
  have hQ := h.stable.one_lt
  obtain ⟨a, hg⟩ : ∃ a, ∀ i j, GaussNormLe₃ a (g i j) := by
    choose ε _ c hc using h.isOver
    obtain ⟨a, ha⟩ := Finite.exists_le fun x : ι × ι => c x.1 x.2
    exact ⟨a, fun i j k => le_trans (by simpa using hc i j 0 k) (ha (i, j))⟩
  obtain ⟨Y, hY⟩ := S.isUnit_fund.exists_right_inv
  let z : K⟦X⟧ →+* K⟦X⟧ := PowerSeries.C.comp PowerSeries.constantCoeff
  have hz {c f} (hf : GaussNormLe₃ c f) : GaussNormLe₃ c (z f) := fun k => by
    simp only [z, RingHom.comp_apply, PowerSeries.coeff_C]
    split_ifs
    · simpa using hf 0
    · simpa using hf.nonneg
  have h0 : g.map z * g'.map z = 1 := by rw [← Matrix.map_mul, inv]; simp
  have hs : S.fund.map (stretch Q) * Y.map (stretch Q) = 1 := by
    have : stretch Q = ⇑(PowerSeries.expand (R := K) Q (by omega)).toRingHom := by
      funext f; ext k; simp [stretch, PowerSeries.coeff_expand]
    rw [this, ← Matrix.map_mul, hY]; simp
  have e : S.fund * g.map z = g * S.fund.map (stretch Q) := h.eq
  refine solvable_of_upTo h.stable.toUnital hY (fun ε hε => ?_) fun ε hε => ?_
  · exact exists_upTo (G := g'.map z) hQ hg (fun i j => hz (hg' i j)) (by rw [← e, mul_assoc, h0, mul_one]) hε
  · refine exists_upTo (F := g.map z) hQ (fun i j => hz (hg i j)) hg' (S.isUnit_fund.mul_left_cancel ?_) hε
    rw [hY, ← mul_assoc, ← mul_assoc, e, mul_assoc g, hs, mul_one, inv]

end PCurvatureTheory.Trace.Poles
