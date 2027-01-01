import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Inspection intervals and singular orbits

Geometry and time estimates in the paper on eventual regularity. The
placement of a singularity in a time window, the compactness argument and
the analytic packing bound are separate results in the written proof.
-/

namespace SingularOrbits
open scoped BigOperators

/-- Sum the lengths of a finite family of disjoint projected intervals.
The hypothesis uses the order of the centers. Endpoints may touch. -/
theorem projected {ι : Type*} (s : Finset ι) (z d : ι → ℝ) (a b : ℝ)
    (hab : a ≤ b) (ha : ∀ i ∈ s, a ≤ z i - d i)
    (hb : ∀ i ∈ s, z i + d i ≤ b)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → z i ≤ z j → z i + d i ≤ z j - d j) :
    2 * ∑ i ∈ s, d i ≤ b - a := by
  classical
  induction s using Finset.induction_on_max_value z generalizing b with
  | h0 => simp; exact hab
  | step i s hi top ih =>
    have sub : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have mem : i ∈ insert i s := Finset.mem_insert_self i s
    have prev : 2 * ∑ j ∈ s, d j ≤ z i - d i - a := by
      apply ih (z i - d i) (ha i mem) (fun j hj => ha j (sub j hj))
      · intro j hj
        exact sep j (sub j hj) i mem (by rintro rfl; exact hi hj) (top j hj)
      · exact fun j hj k hk => sep j (sub j hj) k (sub k hk)
    rw [Finset.sum_insert hi]
    linarith only [prev, hb i mem]

/-- Morrey cost for the small copies and the single large one.
E is a bound on the large copy's energy inside the ball. -/
theorem energy {ι : Type*} (s : Finset ι) (d cost : ι → ℝ)
    (B R C E : ℝ) (hC : 0 ≤ C) (small : ∀ i ∈ s, cost i ≤ C * d i)
    (width : 2 * ∑ i ∈ s, d i ≤ 2 * (B+2) * R) (large : E ≤ C*R) :
    (∑ i ∈ s, cost i) + E ≤ C*(B+3)*R := by
  have t := Finset.sum_le_sum small
  rw [← Finset.mul_sum] at t
  linarith only [t, mul_le_mul_of_nonneg_left width hC, large]

/-- Separation holds for an infinite train of scaled inspection balls in
both directions, even when the period is very short. -/
theorem clearance (q H P : ℝ) (hq : 1 < q) (hH : 0 < H)
    (pos : H < P) (scale : P*(q-1) = 2*H*(1+q)) (i j : ℤ) (hij : i < j) :
    P*q^i + H*q^i < P*q^j - H*q^j := by
  have qpos : 0 < q := by linarith
  have s : P+H < (P-H)*q := by
    linarith only [scale, hH, mul_pos hH qpos]
  have step : q^i*q ≤ q^j := by
    rw [← zpow_add_one₀ qpos.ne']
    exact zpow_le_zpow_right₀ hq.le (Int.add_one_le_of_lt hij)
  have e := mul_le_mul_of_nonneg_left step (sub_nonneg.mpr pos.le)
  have l := mul_lt_mul_of_pos_right s (zpow_pos qpos i)
  linarith only [e, l]

/-- A spatial segment is approximated when the orbit starts far from
the origin and its first spatial displacement tends to zero. -/
theorem spatial_mesh (q x h : ℝ) (hq : 1 < q) (hx : 0 < x)
    (hh : 0 ≤ h) (h1 : h ≤ 1) :
    ∃ k : ℕ, q^k ≤ 1+h/x ∧
      0 ≤ h-(q^k-1)*x ∧ h-(q^k-1)*x ≤ (q-1)*(x+1) := by
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near
    (le_add_of_nonneg_right (div_nonneg hh hx.le) : 1 ≤ 1+h/x) hq
  have eq : (1+h/x)*x = x+h := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hx.ne']
  have a := mul_le_mul_of_nonneg_right lo hx.le
  rw [eq] at a
  have b := mul_lt_mul_of_pos_right hi hx
  rw [eq, pow_succ] at b
  refine ⟨k, lo, by linarith only [a], ?_⟩
  have c : q^k*x ≤ x+1 := by linarith
  linarith only [b, mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hq.le)]

/-- Approximation for bounded centers, before multiplication by the
center and squaring the time coordinate. -/
theorem dilation_mesh (q x : ℝ) (hq : 1 < q) (hx : 1 ≤ x) (hx' : x ≤ 3/2) :
    ∃ k : ℕ, q^k ≤ x ∧ x-q^k ≤ (3/2)*(q-1) := by
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near hx hq
  rw [pow_succ] at hi
  exact ⟨k,lo, by linarith only [hi,
    mul_le_mul_of_nonneg_right (lo.trans hx') (sub_nonneg.mpr hq.le)]⟩

/-- Every gap on the positive orbit is at least the first one. -/
theorem gaps (q x c : ℝ) (hq : 1 < q) (hc : 0 ≤ c) (first : c ≤ (q-1)*x)
    (k : ℕ) : c ≤ q^(k+1)*x - q^k*x := by
  calc
    c ≤ q^k * c := le_mul_of_one_le_left hc (one_le_pow₀ hq.le)
    _ ≤ q^k * ((q-1)*x) := mul_le_mul_of_nonneg_left first (by positivity)
    _ = _ := by ring

/-- A packing bound on the number of separated points gives a lower
bound for the cube W of the weak norm. C includes the separation cost. -/
theorem orbit_cost (q C W : ℝ) (hq : 1 < q)
    (count : ∀ n : ℕ, (q^n)^2 ≤ 2 → (n:ℝ)+1 ≤ C*W) :
    1 ≤ 4 * (q-1) * C * W := by
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near (by norm_num : (1:ℝ) ≤ 4/3) hq
  have s : (q^n)^2 ≤ 2 := by
    have r := pow_le_pow_left₀ (by positivity) lo 2
    linarith
  have bound : ∀ k : ℕ, k ≤ n+1 →
      q^k ≤ 1 + k * ((4/3)*(q-1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have kn := Nat.le_of_succ_le_succ hk
      have small := (pow_le_pow_right₀ hq.le kn).trans lo
      rw [pow_succ, Nat.cast_succ]
      linarith only [ih (kn.trans (Nat.le_succ n)),
        mul_le_mul_of_nonneg_right small (sub_nonneg.mpr hq.le)]
  have b := bound (n+1) le_rfl
  rw [Nat.cast_succ] at b
  linarith only [hi, b, mul_le_mul_of_nonneg_left (count n s) (sub_nonneg.mpr hq.le)]

/-- Hits in every sufficiently late geometric window preclude eventual
regularity. The proof covers every real observation time. -/
theorem all_late (singular : ℝ → Prop) (q D B : ℝ) (k₀ : ℕ)
    (hq : 1 < q) (hD : 0 < D) (tight : D*q < B)
    (hit : ∀ k : ℕ, k₀ ≤ k → ∃ s, singular s ∧ q^k < s ∧ s < D*q^k) :
    ∀ t : ℝ, q^k₀ ≤ t → ∃ s, singular s ∧ t < s ∧ s < B*t := by
  intro t ht
  have h1 : 1 ≤ t := (one_le_pow₀ hq.le).trans ht
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near h1 hq
  have kn : k₀ ≤ n+1 := by
    by_contra! h
    exact (not_le_of_gt hi) ((pow_le_pow_right₀ hq.le h.le).trans ht)
  obtain ⟨s, hs, left, right⟩ := hit _ kn
  refine ⟨s, hs, hi.trans left, right.trans ?_⟩
  rw [pow_succ, mul_comm (q^n), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ D*q)).trans_lt
    (mul_lt_mul_of_pos_right tight (by linarith))

#print axioms projected
#print axioms energy
#print axioms clearance
#print axioms spatial_mesh
#print axioms dilation_mesh
#print axioms gaps
#print axioms orbit_cost
#print axioms all_late

end SingularOrbits
