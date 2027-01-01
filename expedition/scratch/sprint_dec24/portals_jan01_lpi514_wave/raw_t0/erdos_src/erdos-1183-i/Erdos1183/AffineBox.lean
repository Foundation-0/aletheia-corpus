import Erdos1183.DivideBin

/-! Counting modular words after the coefficient bins have been given. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} {s r : Finset α} {k l : ℕ} {F : α → β} {G : α → γ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {w : κ → ι → ℤ} {u f : α → ι → ℤ}


variable {P : ℕ} {W : ℤ} {c : ℕ} {a : α → κ → ℤ}

def affineLift (P : ℕ) (w : κ → ι → ℤ) (e : ι → ℤ)
    (a : α → κ → ℤ) (x : α) (i : ι) :=
  e i + ∑ j, w j i*(a x j % P)

omit [Fintype ι] in
theorem affine_lift_cast (P : ℕ) (w : κ → ι → ℤ) (e : ι → ℤ)
    (a : α → κ → ℤ) (x : α) (i : ι) :
    (affineLift P w e a x i : ZMod P) = ((e i + ∑ j, w j i*a x j : ℤ) : ZMod P) := by
  simp only [affineLift,Int.cast_add,Int.cast_sum,Int.cast_mul,emod_cast]

theorem affine_box (hw : 0 < W) (hl : W ≤ P)
    (hwt : ∀ j i, |w j i| ≤ c) (e : ι → ℤ)
    (ha : ∀ j, Fixed s (fun x => modBin P W (a x j)))
    (he : ∀ x ∈ s, ∀ i, (u x i : ZMod P) = ((e i + ∑ j, w j i*a x j : ℤ) : ZMod P)) :
    Few s (fun x i => modBin P W (u x i))
      (binCost (Fintype.card ι) c (Fintype.card κ)) := by
  have h : Varies s w (affineLift P w e a) := by
    intro x _ y _
    refine ⟨fun j => (a x j % P) - (a y j % P), fun i => ?_⟩
    simp only [affineLift,add_sub_add_left_eq_sub,mul_sub,sum_sub_distrib]
  have hs (x : α) (hx : x ∈ s) (y : α) (hy : y ∈ s) (i : ι) :
      affineLift P w e a x i - affineLift P w e a y i ≤
        ((Fintype.card κ*c:ℕ):ℤ)*W := by
    unfold affineLift
    rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
    calc
      _ ≤ ∑ _j : κ, (c:ℤ)*W := by
        apply sum_le_sum
        intro j _
        rw [← mul_sub]
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact mul_le_mul (hwt j i) (delta_bound hw (ha j x hx y hy)) (abs_nonneg _) (by positivity)
      _ = _ := by simp [mul_assoc]
  refine (h.binned hw hl hwt hs).of_fibers ?_
  intro x hx y hy hxy
  funext i
  have hb : ∀ z ∈ s, modBin P W (u z i) = modBin P W (affineLift P w e a z i) := by
    intro z hz
    exact bin_eq_of_cast ((he z hz i).trans (affine_lift_cast P w e a z i).symm) _
  rw [hb x hx,hb y hy]
  exact congrFun hxy i

end
end Erdos1183.Row
