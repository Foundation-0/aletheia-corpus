import Erdos1183.CleanClass
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.GCongr

/-!
A finite field line count. The cubic-square phase will use this instead
of a Fourier estimate. Distinct input coordinates determine the entire line.
-/
namespace Erdos1183.Fast
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def hit (U : Finset K) (x : K) : ℝ := if x ∈ U then 1 else 0

omit [Field K] in
theorem sum_hit (U : Finset K) : ∑ x, hit U x = (U.card : ℝ) := by
  rw [show (∑ x, hit U x) = (∑ x, if x ∈ U then (1:ℝ) else 0) from rfl, sum_boole]
  simp

def point (l : K × K) (x : K) : K := l.1*x + l.2

def shear (x : K) : K × K ≃ K × K where
  toFun l := (l.1, point l x)
  invFun l := (l.1, l.2 - l.1 * x)
  left_inv l := by simp [point]
  right_inv l := by simp [point]

theorem sum_hit_at (U : Finset K) (x : K) :
    ∑ l : K × K, hit U (point l x) = (Fintype.card K : ℝ) * U.card := by
  calc
    _ = ∑ l : K × K, hit U l.2 :=
      Fintype.sum_equiv (shear x) _ _ (fun _ => rfl)
    _ = _ := by simp [Fintype.sum_prod_type, sum_hit]

omit [Fintype K] [DecidableEq K] in
theorem point_pair_inj {x y : K} (hne : x ≠ y) :
    Function.Injective (fun l : K × K => (point l x, point l y)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change (a*x+b,a*y+b) = (c*x+d,c*y+d) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have hac : a = c := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [mul_sub, mul_sub, ← add_sub_add_right_eq_sub _ _ b, h₁, h₂, add_sub_add_right_eq_sub]
  subst c
  exact Prod.ext rfl (add_left_cancel h₁)

theorem sum_two_hits (U : Finset K) {x y : K} (hne : x ≠ y) :
    ∑ l : K × K, hit U (point l x) * hit U (point l y) = (U.card : ℝ)^2 := by
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (point_pair_inj hne))
  calc
    _ = ∑ l : K × K, hit U l.1 * hit U l.2 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, ← sum_mul_sum, sum_hit, sq]

def lineHits (I U : Finset K) (l : K × K) : ℝ :=
  ∑ x ∈ I, hit U (point l x)

theorem sum_lineHits (I U : Finset K) :
    ∑ l, lineHits I U l = (Fintype.card K : ℝ) * I.card * U.card := by
  unfold lineHits
  rw [sum_comm]
  simp only [sum_hit_at, sum_const, nsmul_eq_mul]
  ring

theorem sum_lineHits_sq (I U : Finset K) :
    ∑ l, lineHits I U l ^ 2 ≤
      (Fintype.card K : ℝ) * I.card * U.card + ((I.card : ℝ) * U.card)^2 := by
  calc
    _ = ∑ x ∈ I, ∑ y ∈ I, ∑ l : K × K, hit U (point l x) * hit U (point l y) := by
      simp only [lineHits, sq, sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      exact sum_comm
    _ ≤ ∑ x ∈ I, ∑ y ∈ I, ((if y = x then (Fintype.card K : ℝ)*U.card else 0)
           + (U.card : ℝ)^2) := by
      apply sum_le_sum
      intro x hx
      apply sum_le_sum
      intro y hy
      by_cases h : y = x
      · subst y
        rw [ite_eq_left rfl]
        refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
        rw [← sum_hit_at U x]
        apply sum_le_sum
        intro l _
        unfold hit
        split <;> simp
      · rw [ite_eq_right h, zero_add, sum_two_hits U (Ne.symm h)]
    _ = _ := by
      simp [sum_add_distrib]
      ring

def discrepancy (I U : Finset K) (l : K × K) : ℝ :=
  (Fintype.card K : ℝ) * lineHits I U l - I.card * (U.card : ℝ)

theorem variance (I U : Finset K) :
    ∑ l, discrepancy I U l ^ 2 ≤
      (Fintype.card K : ℝ)^3 * I.card * U.card := by
  let q : ℝ := Fintype.card K
  let a : ℝ := I.card
  let b : ℝ := U.card
  have h (l : K × K) : discrepancy I U l ^ 2 =
      q^2 * lineHits I U l ^ 2 - 2*q*a*b * lineHits I U l + (a*b)^2 := by
    change (q * lineHits I U l - a*b)^2 = _
    ring
  calc
    _ = q^2 * (∑ l, lineHits I U l ^ 2) - 2*q*a*b * (q*a*b) + (q*q)*(a*b)^2 := by
      simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_lineHits,
        sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul, a,b,q]
    _ ≤ q^2 * (q*a*b + (a*b)^2) - 2*q*a*b * (q*a*b) + (q*q)*(a*b)^2 := by
      gcongr
      exact sum_lineHits_sq I U
    _ = _ := by
      change _ = q^3 * a * b
      ring

end
end Erdos1183.Fast
