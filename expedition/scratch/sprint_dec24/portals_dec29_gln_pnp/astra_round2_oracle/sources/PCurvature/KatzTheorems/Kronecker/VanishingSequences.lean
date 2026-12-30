import Mathlib
import PCurvature.KatzTheorems.LargePrimes

namespace PCurvatureTheory.Katz.Kronecker
open Filter IsLocalRing Polynomial
variable {K L : Type*} [Field K] [Field L] {f g : ℕ → K} {x y : K}

def Small (f : ℕ → K) : Prop := ∀ᶠ v in large K, v.valuation (f (char v)) < 1

theorem Small.congr (h : Small f) (e : ∀ p, f p = g p) : Small g := funext e ▸ h

theorem Small.add (hf : Small f) (hg : Small g) : Small fun p => f p + g p := by
  filter_upwards [hf, hg] with v using v.valuation.map_add_lt

theorem Small.mul (hg : Small g) (hf : ∀ᶠ v in large K, f (char v) ∈ v) : Small fun p => f p * g p := by
  filter_upwards [hf, hg] with v h1 h2
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((v.valuation_le_one_iff _).2 h1)).trans_lt h2

theorem Small.const_mul (hg : Small g) (hx : IsAlgebraic ℤ x) : Small fun p => x * g p :=
  hg.mul (f := fun _ => x) (eventually_mem hx)

theorem Small.pow_mul (hg : Small g) (hx : IsAlgebraic ℤ x) (k : ℕ → ℕ) : Small fun p => x ^ k p * g p :=
  hg.mul (f := fun p => x ^ k p) ((eventually_mem hx).mono fun _ h => pow_mem h _)

theorem small_natCast : Small fun p => (p : K) := .of_forall fun _ => natCast_lt_one.2 dvd_rfl

theorem Small.map (h : Small f) (φ : K →+* L) : Small fun p => φ (f p) := by
  have e (v : ValuationSubring L) (x : K) : (v.comap φ).valuation x < 1 ↔ v.valuation (φ x) < 1 := by
    simp [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  have c (v : ValuationSubring L) : char (v.comap φ) = char v :=
    Nat.dvd_right_iff_eq.1 fun n => by rw [← natCast_lt_one, e, map_natCast, natCast_lt_one]
  have : Tendsto (·.comap φ) (large L) (large K) := tendsto_comap_iff.2 (tendsto_comap.congr fun v => (c v).symm)
  filter_upwards [this.eventually h] with v hv
  rwa [e, c] at hv

def Fixed (x : K) : Prop := Small fun p => x ^ p - x

theorem fixed_iff (hx : IsAlgebraic ℤ x) : Fixed x ↔ ∀ᶠ v in large K, ∃ r : ℤ, v.valuation (r - x) < 1 := by
  refine eventually_congr ?_
  filter_upwards [eventually_mem hx, eventually_prime] with v h hp
  have := Fact.mk hp
  lift x to v using h
  have e (r : ℤ) : v.valuation ((r : K) - x) < 1 ↔ r = residue v x := by
    simpa [sub_eq_zero] using (residue_eq_zero ((r : v) - x)).symm
  simp only [e]
  rw [← mem_bot_iff_intCast (char v), Subfield.mem_bot_iff_pow_eq_self _ (char v)]
  simpa [sub_eq_zero] using (residue_eq_zero (x ^ char v - x)).symm

theorem fixed_intCast (n : ℤ) : Fixed (n : K) :=
  (fixed_iff (isAlgebraic_algebraMap n |> (eq_intCast (algebraMap ℤ K) n ▸ ·))).2 (.of_forall fun _ => ⟨n, by simp⟩)

theorem Fixed.mul (h : Fixed x) (k : Fixed y) (hx : IsAlgebraic ℤ x) (hy : IsAlgebraic ℤ y) : Fixed (x * y) :=
  ((k.pow_mul hx id).add (h.const_mul hy)).congr fun p => by simp only [id]; ring

theorem Fixed.inv (h : Fixed x) (hx : IsAlgebraic ℤ x) : Fixed x⁻¹ := by
  obtain rfl | h0 := eq_or_ne x 0
  · simpa using h
  exact ((h.pow_mul hx.inv id).const_mul hx.inv.neg).congr fun p => by simp only [id, inv_pow]; field_simp; ring

theorem fixed_ratCast (q : ℚ) : Fixed (q : K) := by
  have a (n : ℤ) : IsAlgebraic ℤ (n : K) := by simpa using isAlgebraic_algebraMap (A := K) n
  simpa [Rat.cast_def, div_eq_mul_inv] using (fixed_intCast q.num).mul ((fixed_intCast q.den).inv (a _)) (a _) (a _).inv

theorem Fixed.near [CharZero K] (h : Fixed x) (hi : IsIntegral ℤ x) :
    ∀ᶠ v in large K, ∃ r : ℤ, v.valuation (r - x) ≤ v.valuation (char v) := by
  have h0 : aeval x (derivative (minpoly ℤ x)) ≠ 0 := by
    simpa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, -algebraMap_int_eq] using
      (minpoly.irreducible (hi.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ x)
  have h1 := (adjoin_le_integralClosure hi (aeval_mem_adjoin_singleton ℤ x (p := derivative (minpoly ℤ x)))).isAlgebraic
  filter_upwards [(fixed_iff hi.isAlgebraic).1 h, eventually_eq_one h1 h0] with v ⟨r, hr⟩ hv
  obtain ⟨k, hk⟩ := binomExpansion ((minpoly ℤ x).map (algebraMap ℤ v)) ⟨x, mem_of_isIntegral hi v⟩ (r - ⟨x, mem_of_isIntegral hi v⟩)
  have hk := congrArg (algebraMap v K) hk
  simp only [add_sub_cancel, derivative_map, eval_map_algebraMap, map_add, map_mul, ← aeval_algebraMap_apply] at hk
  have e : (((minpoly ℤ x).eval r : ℤ) : K) = (aeval x (derivative (minpoly ℤ x)) + k * (r - x)) * (r - x) := by
    have := aeval_algebraMap_apply_eq_algebraMap_eval (A := K) r (minpoly ℤ x)
    simp at hk this
    linear_combination hk - this
  have e := congrArg v.valuation e
  rw [map_mul, v.valuation.map_add_eq_of_lt_left, hv, one_mul] at e
  · refine ⟨r, ?_⟩
    generalize (minpoly ℤ x).eval r = n at e
    obtain ⟨m, rfl⟩ : (char v : ℤ) ∣ n := by
      rw [← CharP.intCast_eq_zero_iff (ResidueField v), ← map_intCast (residue v), residue_eq_zero]
      simpa [e] using hr
    rw [← e, Int.cast_mul, map_mul, Int.cast_natCast]
    exact mul_le_of_le_one_right' ((v.valuation_le_one_iff _).2 (intCast_mem v m))
  · rw [hv, map_mul]; exact (mul_le_of_le_one_left' (v.valuation_le_one k)).trans_lt hr

end PCurvatureTheory.Katz.Kronecker
