import Erdos1183.AngleStarts
import Erdos1183.AngleUnion

/-! A deterministic small exceptional set for JOINT, defined before
the random signs or the accepted support have been selected. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {d X N H Z : ℤ}

open Erdos1183.Terminal
variable {U : Frame ι M key} {u v : RunRow} {j : ℕ}


variable {n a b c w : ℕ}

def thin (key : ℤ → β) (u v : RunRow) (n a b w : ℕ) :=
  (range (n+1)).filter fun j =>
    a ≤ (letters key u j).card ∧ b ≤ (letters key v j).card ∧
    (letters key u j ∪ letters key v j).card < w

theorem thin_count (hu : (u.gaps:ℤ) ≤ M) (hv : (v.gaps:ℤ) ≤ M)
    (hm : u.gaps*u.step < (c+1)*v.step) (hw : w+2+c ≤ a+b)
    (hh : 0 ≤ H) (hd : (u.step:ℤ) ≤ H*n) (hz : ∀ i, Z ≤ (U.data i).Z) :
    ((thin key u v n a b w).card : ℤ)*Z ≤
      ((u.gaps:ℤ)+1)*(v.gaps+1:ℤ)*Fintype.card ι*((16+112*H)*n) := by
  apply row_exceptions (U := U) hh hd hz
  · exact fun _ hj => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  · intro j hj hs
    obtain ⟨h1,h2,h3⟩ := (mem_filter.mp hj).2
    have := overlap_union hu hv hs hm h1 h2
    omega

theorem shifted_mem {t : ℕ} (_ht : t ≤ u.gaps) :
    (point u j t:ℤ) = (j:ℤ)+point u 0 t := by
  unfold point
  push_cast; omega

theorem menu_safe {t i : ℕ} (ht : t ≤ u.gaps) (hi : i ≤ v.gaps)
    (hs : U.safe d (menu u v) j) : U.ok d (columns u v j t i) := by
  have hh : ((point u 0 t:ℤ),(point v 0 i:ℤ)) ∈ menu u v := mem_image.mpr
    ⟨(t,i),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht),
      mem_range.mpr (Nat.lt_succ_of_le hi)⟩,rfl⟩
  unfold columns
  rw [shifted_mem ht,shifted_mem hi]
  exact hs _ hh

theorem distant (hd : 0 ≤ d)
    (hs : U.safe d (menu u v) j)
    {x y : ℕ} (hx : x ∈ u.sites j) (hy : y ∈ v.sites j)
    (he : key x = key y) (hn : x ≠ y) :
    3*M^2*d < |(y:ℤ)-x| ∧ ∃ i, (U.data i).weight ⟨x,y⟩ ≠ 0 := by
  obtain ⟨t,ht,rfl⟩ := RunRow.mem_sites.mp hx
  obtain ⟨i,hi,rfl⟩ := RunRow.mem_sites.mp hy
  let z := columns u v j t i
  have hh : key z.u = key z.v := he
  have hz : z.u ≠ z.v := by
    change (point u j t:ℤ) ≠ point v j i
    exact_mod_cast hn
  change 3*M^2*d < |z.offset| ∧ ∃ a, (U.data a).weight z ≠ 0
  constructor
  · apply lt_of_not_ge
    intro he'
    exact hz (U.close hd hh (menu_safe ht hi hs)
      (by simpa only [Pair.offset,columns,point] using he'))
  · by_contra! hf
    have h := U.sum z hh
    rw [sum_eq_zero (fun a _ => hf a)] at h
    exact hz (sub_eq_zero.mp h).symm

end
end Erdos1183.Angle
