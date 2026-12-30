import PCurvature.Basic.BaseChange
import PCurvature.Basic.Operations
import PCurvature.Basic.Tame.LaurentCriterion

noncomputable section
namespace PCurvatureTheory.Sys
open Polynomial Matrix Tameness
open scoped PowerSeries
variable {K ι κ : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {S : Sys K ι} {T : Sys K κ}

theorem Tame.reindex (h : S.Tame) (e : κ ≃ ι) : (S.reindex e).Tame := tame_of_loc h.1 fun x _ => (loc_of_tame h x).reindex e

theorem Tame.scale (h : S.Tame) {c : K[X]} (hc : c.Splits) (h0) : (S.scale c h0).Tame := by
  refine tame_of_loc (hc.mul h.1) fun x hx => ?_
  convert loc_of_tame h x using 1
  have := hx c (by rintro rfl; simp at h0)
  ext i j
  simp [pull_apply, Sys.scale]
  field_simp

theorem Tame.sum (h : S.Tame) (hT : T.Tame) : (S.sum T).Tame := by
  refine tame_of_loc (h.1.mul hT.1) fun x hx => ?_
  convert (loc_of_tame h x).sum (loc_of_tame hT x) using 1
  have := hx _ S.q_ne_zero
  have := hx _ T.q_ne_zero
  ext (i | i) (j | j) <;> simp [pull_apply, Sys.sum] <;> field_simp

theorem Tame.dual (h : S.Tame) : S.dual.Tame := by
  refine tame_of_loc h.1 fun x _ => ?_
  convert (loc_of_tame h x).dual using 1
  ext i j
  simp [pull_apply, Sys.dual]

theorem Tame.tensor (h : S.Tame) (hT : T.Tame) : (S.tensor T).Tame := by
  refine tame_of_loc (h.1.mul hT.1) fun x hx => ?_
  convert (loc_of_tame h x).tensor (loc_of_tame hT x) using 1
  have := hx _ S.q_ne_zero
  have := hx _ T.q_ne_zero
  ext i j
  by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;> simp [pull_apply, Sys.tensor, one_apply, h1, h2] <;> field_simp

theorem Tame.shift (h : S.Tame) (a hq) : (S.shift a hq).Tame := by
  refine tame_of_loc (h.1.taylor a) fun x _ => ?_
  convert loc_of_tame h (x + algebraMap K _ a) using 1
  ext i j
  simp [pull_apply, Sys.shift, taylor_apply, aeval_comp]

theorem Tame.expand (h : S.Tame) (n hn) (hs : (Polynomial.expand K n S.q).Splits) : (S.expand n hn).Tame := by
  refine tame_of_loc hs fun x _ => ?_
  convert loc_of_tame h (x ^ n) using 1
  ext i j
  simp [pull_apply, Sys.expand, expand_aeval, Derivation.leibniz_pow]
  ring

theorem _root_.PCurvatureTheory.Tameness.coeff_mul_expand {n : ℕ} (hn : n ≠ 0) (p : K[X]) (y : K⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k ((contract n p : K⟦X⟧) * y) = PowerSeries.coeff (n * k) ((p : K⟦X⟧) * PowerSeries.expand n hn y) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_of_injOn (fun a => (n * a.1, n * a.2)) (fun a _ b _ h => by simpa [hn, Prod.ext_iff] using h)
    (fun a h => by simpa [← mul_add, hn] using h) ?_ fun a _ => by simp [coeff_contract hn, mul_comm a.1]
  rintro ⟨a, b⟩ h h'
  rw [PowerSeries.coeff_expand_of_not_dvd, mul_zero]
  rintro ⟨b, rfl : _ = n * b⟩
  have h : a + n * b = n * k := by simpa using h
  obtain ⟨a, rfl⟩ : n ∣ a := (Nat.dvd_add_left (dvd_mul_right n b)).1 ⟨k, h⟩
  exact h' ⟨(a, b), by simpa [← mul_add, hn] using h, rfl⟩

theorem Irred.expand (h : S.Irred) (n hn) : (S.expand n hn).Irred := by
  intro c hc
  ext i j m
  have h1 := h (c.map fun p => contract n (X ^ (m * (n - 1)) * p)) (PowerSeries.ext fun k => by
    have := congrArg (fun y => PowerSeries.coeff (n * k) (PowerSeries.X ^ (m * (n - 1)) * y)) hc
    simpa [coeff_mul_expand hn _ _ k, fund_expand, Finset.mul_sum, mul_assoc] using this)
  have h2 : m * n = m + m * (n - 1) := by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn; simp; ring
  simpa [coeff_contract hn, h2, coeff_X_pow_mul] using congrArg (fun M => (M i j).coeff m) h1

end PCurvatureTheory.Sys
