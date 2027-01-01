import Erdos1183.SignedPhase

/-! Counting all branches of division by a nonzero integer. Its
interaction with the modulus is unrestricted. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} {s r : Finset α} {k l : ℕ} {F : α → β} {G : α → γ}


variable {P : ℕ} {W d : ℤ} {f : α → ℤ} {D : ℕ}

def branch (P : ℕ) (d v : ℤ) := d*(v%P)/(P:ℤ)

theorem branch_bound (hp : (0:ℤ) < P) (hd : |d| ≤ D) (v : ℤ) :
    -(D:ℤ)-1 ≤ branch P d v ∧ branch P d v ≤ (D:ℤ) := by
  have hz := Int.emod_nonneg v hp.ne'
  have hu := Int.emod_lt_of_pos v hp
  have ht : |d*(v%(P:ℤ))| ≤ (D:ℤ)*P := by
    rw [abs_mul,abs_of_nonneg hz]
    exact mul_le_mul hd hu.le hz (by positivity)
  have hh := Int.emod_add_mul_ediv (d*(v%P)) (P:ℤ)
  have hre := Int.emod_nonneg (d*(v%P)) hp.ne'
  have hr := Int.emod_lt_of_pos (d*(v%P)) hp
  unfold branch
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith only [hh,hre,hr,(abs_le.mp ht).1,(abs_le.mp ht).2]

theorem few_branch (hp : (0:ℤ) < P) (hd : |d| ≤ D) :
    Few s (fun x => branch P d (f x)) (2*D+1+1) := by
  apply few_int
  intro x _ y _
  have hx := (branch_bound hp hd (f x)).2
  have hy := (branch_bound hp hd (f y)).1
  omega

theorem difference_at_branch {x y : ℤ} (hw : 0 < W) (h : d ≠ 0)
    (he : branch P d x = branch P d y)
    (hf : modBin P W (d*x) = modBin P W (d*y)) : |delta P x y| ≤ W := by
  have hx := Int.emod_add_mul_ediv (d*(x%P)) (P:ℤ)
  have hy := Int.emod_add_mul_ediv (d*(y%P)) (P:ℤ)
  unfold branch at he
  rw [he] at hx
  have hb (u : ℤ) : modBin P W (d*u) = modBin P W (d*(u%P)) := by
    apply bin_eq_of_cast
    rw [Int.cast_mul,Int.cast_mul,emod_cast]
  rw [hb x,hb y] at hf
  have hh : d*delta P x y = delta P (d*(x%P)) (d*(y%P)) := by
    unfold delta
    linarith only [hx,hy]
  have hu := delta_bound hw hf
  rw [← hh,abs_mul] at hu
  exact (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ |d| by
    have := abs_pos.mpr h
    omega)).trans hu

theorem few_small_delta (hw : 0 < W) (hf : ∀ x ∈ s, ∀ y ∈ s, |delta P (f x) (f y)| ≤ W) :
    Few s (fun x => modBin P W (f x)) 3 := by
  apply few_int (k := 2)
  intro x hx y hy
  have hh := (abs_le.mp (hf x hx y hy)).2
  unfold delta at hh
  unfold modBin
  apply le_of_mul_le_mul_left _ hw
  push_cast
  linarith only [hh,Int.emod_add_mul_ediv (f x%P) W,Int.emod_add_mul_ediv (f y%P) W,
    Int.emod_nonneg (f x%P) hw.ne',Int.emod_lt_of_pos (f y%P) hw]

def divCost (D k : ℕ) := ((2*D+1+1)*(2*(2*k)+2+1))*3

theorem few_divide (hw : 0 < W) (hp : W ≤ P)
    (h : d ≠ 0) (hd : |d| ≤ D)
    (hf : ∀ x ∈ s, ∀ y ∈ s, ShortMod P (k*W) (d*(f x-f y))) :
    Few s (fun x => modBin P W (f x)) (divCost D k) := by
  have hh := few_near_bins (f := fun x => d*f x) (k := k) hw hp
    (fun x hx y hy => by rw [← mul_sub]; exact hf x hx y hy)
  refine ((few_branch (f := f) (hw.trans_le hp) hd).pair hh).after ?_
  intro r _ he
  apply few_small_delta hw
  intro x hx y hy
  exact difference_at_branch hw h (congrArg Prod.fst (he x hx y hy))
    (congrArg Prod.snd (he x hx y hy))

end
end Erdos1183.Row
