import Erdos1183.TreeTable

/-! The auxiliary list contains every short signed multiplier and the
integer shifts induced by known heavy defining weights. -/

namespace Erdos1183.Tree.Remote
open Finset Erdos1183.Angle Terminal.Giant
open scoped Classical BigOperators
noncomputable section

variable {M b c a : ℤ} {V : Channel M} {H Y A Q d j : ℕ} {D : Finset ℕ}

def coeffs (H : ℕ) := Icc (-(H:ℤ)) (H:ℤ)
def scaled (H : ℕ) := ((coeffs H).erase 0).image fun b => (b, (0:ℤ))
def shifts (H Q : ℕ) (D : Finset ℕ) :=
  (coeffs H ×ˢ D).image fun t => ((1:ℤ),t.1*t.2/(Q:ℤ))
def extra (H Q : ℕ) (D : Finset ℕ) := scaled H ∪ shifts H Q D

theorem coeffs_iff : b ∈ coeffs H ↔ |b| ≤ H := by rw [coeffs,mem_Icc,abs_le]

theorem extra_card (H Q : ℕ) (D : Finset ℕ) : (extra H Q D).card ≤ (2*H+1)*(D.card+1) := by
  have hc : (coeffs H).card = 2*H+1 := by rw [coeffs,Int.card_Icc];omega
  have hs : (scaled H).card ≤ 2*H+1 :=
    card_image_le.trans (card_erase_le.trans_eq hc)
  have hh : (shifts H Q D).card ≤ (2*H+1)*D.card := by
    refine card_image_le.trans ?_
    rw [card_product,hc]
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
  exact (card_union_le _ _).trans (Nat.add_le_add hs hh)

theorem extra_bound (hh : 0 < H) {a : ℤ × ℤ} (ha : a ∈ extra H Q D) :
    a.1 ≠ 0 ∧ |a.1| ≤ H := by
  rcases mem_union.mp ha with hs|hs
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    exact ⟨(mem_erase.mp hb).1,coeffs_iff.mp (mem_erase.mp hb).2⟩
  · obtain ⟨_,_,rfl⟩ := mem_image.mp hs
    exact ⟨one_ne_zero,by simp;omega⟩

theorem extra_scaled (hb : b ≠ 0) (hc : |b| ≤ H) : (b,0) ∈ extra H Q D :=
  mem_union_left _ (mem_image.mpr ⟨b,mem_erase.mpr ⟨hb,coeffs_iff.mpr hc⟩,rfl⟩)

theorem extra_shift (hQ : 0 < Q) (hd : d ∈ D) (hc : |c| ≤ H) (he : (Q:ℤ)*a = c*d) :
    (1,a) ∈ extra H Q D := by
  refine mem_union_right _ (mem_image.mpr ⟨(c,d),mem_product.mpr ⟨coeffs_iff.mpr hc,hd⟩,?_⟩)
  dsimp
  rw [← he,Int.mul_ediv_cancel_left _ (by omega : (Q:ℤ) ≠ 0)]

def Focus.table (f : Focus V Y H A) (Q : ℕ) (names known : ℕ → Finset ℕ) : Table V Y H A where
  focus := f
  names := names
  aux := fun j => extra H Q (known j)
  coeff := fun _ _ ha => extra_bound f.positive ha

end
end Erdos1183.Tree.Remote


