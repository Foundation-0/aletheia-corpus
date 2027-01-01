import SieveInventory
import TransportDetermination

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

open Forcing Cutoffs Limit.Packing
variable {α β γ δ ν κ τ : Ord}
local notation "C" => CountableIn

theorem bases_iff (m : ModelsZF W) (dc : DC W) (ta : Weak.Universal W)
    (hx : X ∈ W) (hy : Y ∈ W) :
    Sieve.comparesBases (Sieve.inside W) X Y ↔ Compares W X Y := by
  unfold Sieve.comparesBases
  simp only [quasi_iff m dc ta hx,quasi_iff m dc ta hy]
  have h := compare_iff m (quasi_ultra m dc ta hx).measure (quasi_ultra m dc ta hy).measure
  exact ⟨fun ⟨_,_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,a⟩ => h.mp a,
    fun a => ⟨_,_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,h.mpr a⟩⟩

theorem two_iff (m : ModelsZF W) :
    Sieve.two (Sieve.inside W) X ↔ X = (2 : Ord).toZFSet :=
  ⟨fun h => num_iff.mp h.2,by rintro rfl; exact ⟨two_mem m,num_iff.mpr rfl⟩⟩

theorem le_iff : Sieve.leOrd α.toZFSet β.toZFSet ↔ α ≤ β := by
  rw [Sieve.leOrd,Ordinal.toZFSet_injective.eq_iff,Ordinal.toZFSet_mem_toZFSet_iff,
    or_comm,le_iff_lt_or_eq]

theorem theta_iff (m : ModelsZF W) :
    Sieve.theta (Sieve.inside W) X ↔ Theta W X := by
  have e : Sieve.theta (Sieve.inside W) X ↔ Cutoff W (sequences W (2 : Ord).toZFSet) X := by
    unfold Sieve.theta
    simp only [two_iff m,ord_iff,image_iff]
    constructor
    · rintro ⟨_,B,rfl,h,⟨a,b⟩,c⟩
      obtain rfl := (words_iff m (two_mem m)).mp h
      exact ⟨a,b,c⟩
    · exact fun ⟨a,b,c⟩ => ⟨_,_,rfl,(words_iff m (two_mem m)).mpr rfl,⟨a,b⟩,c⟩
  obtain ⟨Y,hY,_⟩ := theta_exists m
  have k := cutoff_exists m (sequences_in m (two_mem m))
  exact e.trans ⟨fun h => (k.unique (binary_cutoff m hY) h) ▸ hY,binary_cutoff m⟩

theorem words (W : Z) : Sieve.Words (Sieve.inside W) := by
  intro z d a t g l ht hg hl lo hi
  have m := zf_iff.mp z
  have dc := (dc_iff m).mp d
  have ta := (ta_iff m).mp a
  obtain rfl := (two_iff m).mp ht
  obtain ⟨gW,o⟩ := ord_iff.mp hg
  obtain ⟨lW,p⟩ := ord_iff.mp hl
  obtain ⟨γ,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp o
  obtain ⟨ν,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp p
  have r := results m dc ta
  refine ⟨_,_,(words_iff m gW).mpr rfl,(words_iff m lW).mpr rfl,?_⟩
  rw [bases_iff m dc ta (sequences_in m gW) (sequences_in m lW),image_iff]
  refine ⟨r.words lW (le_iff.mp lo) (le_iff.mp hi),?_⟩
  intro eq
  obtain rfl := Ordinal.toZFSet_injective eq
  obtain ⟨δ,h,_⟩ := r.theta
  exact ⟨_,(theta_iff m).mpr h,r.binary lW (le_iff.mp hi) h⟩


end
end SieveTransport
