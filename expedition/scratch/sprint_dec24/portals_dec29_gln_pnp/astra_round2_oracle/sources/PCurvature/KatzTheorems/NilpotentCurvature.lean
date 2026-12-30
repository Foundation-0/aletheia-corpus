import PCurvature.KatzTheorems.HigherDerivatives
import PCurvature.Basic.FundamentalMatrix
namespace PCurvatureTheory.Katz
open Polynomial Filter
open scoped Nat
variable {K ι : Type*} [Field K] [CharZero K] {q : K[X]} {A : Matrix ι ι K[X]} {s : K}

theorem Arith.root (h : Arith q A) (hq : q ≠ 0) (hs : q.eval s = 0) : IsAlgebraic ℤ s := by
  obtain ⟨r, rfl⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap (Subalgebra.algebraicClosure ℤ K) K) q).2
    fun k => ⟨⟨_, (h k).1⟩, rfl⟩)
  exact IsAlgebraic.restrictScalars ℤ ⟨r, by rintro rfl; simp at hq, by simpa using hs⟩

theorem Arith.taylor (h : Arith q A) (hs : IsAlgebraic ℤ s) : Arith (taylor s q) (A.map (taylor s)) := by
  have {a : K[X]} (h : ∀ k, IsAlgebraic ℤ (a.coeff k)) k : (Polynomial.taylor s a).coeff k ∈ Subalgebra.algebraicClosure ℤ K := by
    simp only [taylor_coeff, eval_eq_sum_range, hasseDeriv_coeff]
    exact sum_mem fun _ _ => mul_mem (mul_mem (natCast_mem _ _) (h _)) (pow_mem hs _)
  exact fun k => ⟨this (fun k => (h k).1) k, fun i j => this (fun k => (h k).2 i j) k⟩

variable [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
theorem Vanishes.taylor {v : ValuationSubring K} {n : ℕ} (h : Vanishes v q A n) (hs : s ∈ v) :
    Vanishes v (taylor s q) (A.map (taylor s)) n := fun i j k => by
  simp only [higher_taylor, Matrix.map_apply, taylor_coeff, eval_eq_sum_range, hasseDeriv_coeff]
  refine v.valuation.map_sum_lt one_ne_zero fun l _ => ?_
  rw [mul_right_comm, map_mul]
  exact (mul_le_of_le_one_left' ((v.valuation_le_one_iff _).2 (mul_mem (natCast_mem _ _) (pow_mem hs _)))).trans_lt (h i j _)

theorem frequently_vanishes
    (h : ∃ C : ℕ, ∀ n, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ n ∧ ∀ m < n, ∀ i j k, IsIntegral ℤ (D * (higher q A m i j).coeff k / m !)) :
    ∃ᶠ v in large K, ∃ n, Vanishes v q A n := fun hv => by
  obtain ⟨C, h⟩ := h
  obtain ⟨P, hP⟩ := eventually_atTop.1 (eventually_comap.1 hv)
  obtain ⟨n, hn⟩ := (Nat.eventually_mul_pow_lt_factorial_sub C (C * P !) 0).exists
  obtain ⟨D, h0, hD, h⟩ := h (n + 1)
  refine hn.not_ge ((Nat.le_of_dvd (n := D * P ! ^ n) (by positivity) ?_).trans ((Nat.mul_le_mul_right _ hD).trans_eq (by ring)))
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p k hp hk => ?_
  rcases le_total p P with hle | hle
  · exact (pow_dvd_pow_of_dvd_of_le (Nat.dvd_factorial hp.pos hle) (((hp.pow_dvd_iff_le_factorization n.factorial_ne_zero).1 hk).trans
      ((Nat.factorization_factorial_le_div_pred hp n).trans (Nat.div_le_self _ _)))).mul_left _
  obtain ⟨v, rfl⟩ := exists_char (K := K) hp
  obtain ⟨i, j, l, h1⟩ : ∃ i j l, 1 ≤ v.valuation ((higher q A n i j).coeff l) := by
    simpa [Vanishes] using not_exists.1 (hP _ hle v rfl) n
  have h2 := (v.valuation_le_one_iff _).2 (mem_of_isIntegral (h n n.lt_succ_self i j l) v)
  rw [map_div₀, div_le_one₀ (v.valuation.pos_iff.2 (Nat.cast_ne_zero.2 n.factorial_ne_zero)), map_mul] at h2
  obtain ⟨e, D, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0.ne' _ hp.ne_one
  obtain ⟨c, hc : n ! = _⟩ := hk
  have h3 := (le_mul_of_one_le_right' h1).trans h2
  simp only [hc, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, natCast_eq_one hd, mul_one] at h3
  exact ((pow_dvd_pow (char v) ((pow_le_pow_iff_right_of_lt_one₀ (v.valuation.pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)) (natCast_lt_one.2 dvd_rfl)).1
    (h3.trans (mul_le_of_le_one_right' ((v.valuation_le_one_iff _).2 (natCast_mem _ _)))))).mul_right _).mul_right _

end PCurvatureTheory.Katz
