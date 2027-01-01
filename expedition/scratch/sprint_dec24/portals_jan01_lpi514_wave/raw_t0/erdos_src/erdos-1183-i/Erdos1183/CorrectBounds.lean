import Erdos1183.CorrectLinear
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The budget N controls absolute values before and after projection. -/
namespace Erdos1183.Terminal.Correction
open Finset
open scoped Classical
noncomputable section

variable {S : Finset ℕ} {k N : ℕ} {f g : ℕ → ℤ} {x y : ℕ} {c : ℕ → Fin k → ℤ}
    {M W : ℤ} {Q : Quad} {P : Correction S k N}


theorem eval_bound (hQ : Q.In S) (hf : ∀ x ∈ S, |f x| ≤ W) :
    |Q.eval f| ≤ 4*W := by
  have h1 := abs_le.mp (hf _ hQ.1)
  have h2 := abs_le.mp (hf _ hQ.2.1)
  have h3 := abs_le.mp (hf _ hQ.2.2.1)
  have h4 := abs_le.mp (hf _ hQ.2.2.2.1)
  rw [Quad.eval,abs_le]
  constructor <;> omega

theorem error_bound (P : Correction S k N) (hx : x ∈ S) (hw : 0 ≤ W)
    (hf : ∀ i, |(P.rel i).eval f| ≤ 4*W) :
    |P.d*f x-P.apply f x| ≤ ((N:ℤ)-P.d)*W := by
  rw [apply_eq,sub_sub_cancel]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, |P.coeff x i| *(4*W) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
    _ = (∑ i, |P.coeff x i|)*(4*W) := (sum_mul _ _ _).symm
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (P.cost_int hx) hw]

theorem bounded (P : Correction S k N) (hf : ∀ x ∈ S, |f x| ≤ W)
    (x : ℕ) (hx : x ∈ S) : |P.apply f x| ≤ (N:ℤ)*W := by
  have hw := (abs_nonneg _).trans (hf x hx)
  have he := P.error_bound hx hw (fun i => eval_bound (P.valid i) hf)
  have hd : |(P.d:ℤ)*f x| ≤ (P.d:ℤ)*W := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hf x hx) (Int.natCast_nonneg _)
  rw [abs_le] at he hd ⊢
  constructor <;> linarith only [he.1,he.2,hd.1,hd.2]

theorem eval_floor {D : ℤ} (hd : 0 < D) (hQ : Q.In S) :
    |Q.eval (fun x => (x:ℤ)/D)| ≤ 2 := by
  have hx (x : ℕ) : 0 ≤ (x:ℤ)-D*((x:ℤ)/D) ∧ (x:ℤ)-D*((x:ℤ)/D) < D := by
    rw [← Int.emod_def]
    exact ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩
  have hh : (Q.x:ℤ)+Q.t = (Q.y:ℤ)+Q.z := by exact_mod_cast hQ.2.2.2.2
  rw [Quad.eval,abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hd <;>
    linarith only [hh,(hx Q.x).1,(hx Q.y).1,(hx Q.z).1,(hx Q.t).1,
      (hx Q.x).2,(hx Q.y).2,(hx Q.z).2,(hx Q.t).2]

end
end Erdos1183.Terminal.Correction
