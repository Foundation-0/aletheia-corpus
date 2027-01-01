import Erdos1183.Paired

/-! Two local raw gaps flanking a digit. These conditions are meaningful
on arbitrary signed integers and allow carries across the whole radix. -/
namespace Erdos1183.Digits
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row

variable {D r E R : ℕ} {x y : ℤ}


def read (D r : ℕ) (x : ℤ) := (x/(D:ℤ))%(r:ℤ)

def change (D r : ℕ) (x y : ℤ) := read D r x-read D r y

def below (D : ℕ) (x y : ℤ) := x%(D:ℤ)-y%(D:ℤ)

def high (D r R : ℕ) (x y : ℤ) :=
  x/((D*r:ℕ):ℤ)/(R:ℤ)-y/((D*r:ℕ):ℤ)/(R:ℤ)

theorem low_bound (hD : 0 < D) (x y : ℤ) : |below D x y| ≤ (D:ℤ) := by
  have hd : (0:ℤ) < D := by exact_mod_cast hD
  have h1 := Int.emod_nonneg x hd.ne'
  have h2 := Int.emod_nonneg y hd.ne'
  have h3 := Int.emod_lt_of_pos x hd
  have h4 := Int.emod_lt_of_pos y hd
  rw [below,abs_le]; constructor <;> omega

theorem change_bound (hr : 0 < r) (D : ℕ) (x y : ℤ) :
    |change D r x y| < (r:ℤ) := by
  have h : (0:ℤ) < r := by exact_mod_cast hr
  have h1 := Int.emod_nonneg (x/D) h.ne'
  have h2 := Int.emod_nonneg (y/D) h.ne'
  have h3 := Int.emod_lt_of_pos (x/D) h
  have h4 := Int.emod_lt_of_pos (y/D) h
  unfold change read
  rw [abs_lt]; constructor <;> omega

theorem digit_decompose (x : ℤ) (D r : ℕ) :
    x = x%(D:ℤ)+(D:ℤ)*(read D r x+(r:ℤ)*(x/((D*r:ℕ):ℤ))) := by
  rw [read,Nat.cast_mul,← Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _),
    Int.emod_add_mul_ediv,Int.emod_add_mul_ediv]

theorem raw_low (hD : D = E*R) (he : read E R x = read E R y) :
    below D x y = below E x y := by
  have hh := digit_decompose x E R
  have hg := digit_decompose y E R
  rw [he] at hh
  unfold below
  rw [Int.emod_def,Int.emod_def,hD]
  push_cast at *
  linarith only [hh,hg]

theorem gap_split (he : read (D*r) R x = read (D*r) R y) :
    x-y = below D x y + D*(change D r x y+((r:ℤ)*R)*high D r R x y) := by
  have h1 := digit_decompose x D r
  have h2 := digit_decompose y D r
  have hu := Int.emod_add_mul_ediv (x/((D*r:ℕ):ℤ)) (R:ℤ)
  have hv := Int.emod_add_mul_ediv (y/((D*r:ℕ):ℤ)) (R:ℤ)
  unfold read at he
  rw [he] at hu
  have hh := congrArg (fun z : ℤ => (D:ℤ)*r*z) hu
  have hh' := congrArg (fun z : ℤ => (D:ℤ)*r*z) hv
  unfold below change high
  linarith only [h1,h2,hh,hh']

end
end Erdos1183.Digits
