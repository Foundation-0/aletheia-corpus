import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
Four or five observations of a coefficient vector, without hypotheses that
the primes exceed the row length. A short quotient tag repairs nonunits.
-/
namespace Erdos1183.Fast
open Finset Matrix

variable {Q k s : ℕ}

/-- The Vandermonde determinant lifted to the natural numbers. -/
def spacing (t : Fin k → ℕ) : ℕ := ∏ i, ∏ j > i, (t j - t i)

theorem spacing_pos {t : Fin k → ℕ} (ht : StrictMono t) : 0 < spacing t := by
  apply prod_pos
  intro i _
  apply prod_pos
  intro j hj
  exact Nat.sub_pos_of_lt (ht (mem_Ioi.mp hj))

theorem spacing_le {t : Fin k → ℕ} (hs : 1 ≤ s) (ht : ∀ i, t i ≤ s) :
    spacing t ≤ (s^k)^k := by
  unfold spacing
  calc
    _ ≤ ∏ _ : Fin k, s^k := by
      apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro i _
      calc
        _ ≤ ∏ _j ∈ Ioi i, s := by
          apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
          exact fun j _ => (Nat.sub_le (t j) (t i)).trans (ht j)
        _ ≤ s^k := by
          rw [prod_const]
          apply Nat.pow_le_pow_right hs
          simpa using (Ioi i).card_le_univ
    _ = _ := by simp

def observe (t : Fin k → ℕ) (x : Fin k → ZMod Q) : Fin k → ZMod Q :=
  vandermonde (fun i => (t i : ZMod Q)) *ᵥ x

theorem observe_eq_sum (t : Fin k → ℕ) (x : Fin k → ZMod Q) (i : Fin k) :
    observe t x i = ∑ j, (t i : ZMod Q)^j.val * x j := by
  simp [observe, Matrix.mulVec, dotProduct]

theorem det_eq_spacing {t : Fin k → ℕ} (ht : StrictMono t) :
    (vandermonde (fun i => (t i : ZMod Q))).det = (spacing t : ZMod Q) := by
  rw [det_vandermonde, spacing, Nat.cast_prod]
  apply prod_congr rfl
  intro i _
  rw [Nat.cast_prod]
  apply prod_congr rfl
  intro j hj
  rw [Nat.cast_sub (ht (mem_Ioi.mp hj)).le]

theorem observe_cancel {t : Fin k → ℕ} (ht : StrictMono t)
    {x y : Fin k → ZMod Q} (h : observe t x = observe t y) (j : Fin k) :
    (spacing t : ZMod Q) * x j = (spacing t : ZMod Q) * y j := by
  unfold observe at h
  have h' := congrArg (fun u => (vandermonde (fun i => (t i : ZMod Q))).adjugate *ᵥ u) h
  rw [mulVec_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, smul_mulVec,
    one_mulVec, one_mulVec, det_eq_spacing ht] at h'
  exact congrFun h' j

section
variable [NeZero Q]

def quotientTag {d : ℕ} (hd : 0 < d) (x : ZMod Q) : Fin d :=
  ⟨d * x.val / Q, (Nat.div_lt_iff_lt_mul (NeZero.pos Q)).2
    (Nat.mul_lt_mul_of_pos_left x.val_lt hd)⟩

theorem unique_of_tag {d : ℕ} (hd : 0 < d) {x y : ZMod Q}
    (he : (d : ZMod Q) * x = (d : ZMod Q) * y)
    (hc : quotientTag hd x = quotientTag hd y) : x = y := by
  have he' : d * x.val % Q = d * y.val % Q := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simpa using he
  have hc' : d * x.val / Q = d * y.val / Q := congrArg Fin.val hc
  have hu : d * x.val = d * y.val := by
    calc
      _ = Q * (d * x.val / Q) + d * x.val % Q := (Nat.div_add_mod _ _).symm
      _ = Q * (d * y.val / Q) + d * y.val % Q := by rw [hc', he']
      _ = _ := Nat.div_add_mod _ _
  have hv := Nat.eq_of_mul_eq_mul_left hd hu
  simpa using congrArg (fun a : ℕ => (a : ZMod Q)) hv

def vectorTag {t : Fin k → ℕ} (ht : StrictMono t) (x : Fin k → ZMod Q) :
    Fin k → Fin (spacing t) := fun j => quotientTag (spacing_pos ht) (x j)

theorem observe_inj {t : Fin k → ℕ} (ht : StrictMono t) {x y : Fin k → ZMod Q}
    (he : observe t x = observe t y) (hc : vectorTag ht x = vectorTag ht y) : x = y := by
  funext j
  exact unique_of_tag (spacing_pos ht) (observe_cancel ht he j) (congrFun hc j)

theorem interpolate_count {t : Fin k → ℕ} (ht : StrictMono t)
    (hs : 1 ≤ s) (hb : ∀ j, t j ≤ s)
    (v : Fin k → ZMod Q) (candidates : Finset (Fin k → ZMod Q))
    (h : ∀ x ∈ candidates, observe t x = v) :
    candidates.card ≤ ((s^k)^k)^k := by
  have hi : Set.InjOn (vectorTag (Q := Q) ht) ↑candidates := by
    intro x hx y hy he
    exact observe_inj ht ((h x hx).trans (h y hy).symm) he
  calc
    _ ≤ (univ : Finset (Fin k → Fin (spacing t))).card :=
      card_le_card_of_injOn (vectorTag ht) (by intro x _; exact mem_univ _) hi
    _ = (spacing t)^k := by simp
    _ ≤ _ := Nat.pow_le_pow_left (spacing_le hs hb) k

end
end Erdos1183.Fast
