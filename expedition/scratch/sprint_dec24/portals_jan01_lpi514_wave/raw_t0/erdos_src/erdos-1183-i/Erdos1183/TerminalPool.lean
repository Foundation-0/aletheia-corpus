import Erdos1183.TerminalRemoteBox

/-! A common offset pool controls all exclusions in a greedy
packing, even if the sites used depend on the proposed start. -/

namespace Erdos1183.Terminal.Run
open Finset Word
open scoped Classical
noncomputable section

variable {γ : Type*} {K : ℤ → γ} {M f H a c l : ℕ} {U : Layout}
variable {P : Finset ℤ} {S : Finset ℕ} {B : Finset γ}

def Occupancy (K : ℤ → γ) (M f : ℕ) :=
  ∀ (p : ℤ) (z : γ), ((range (M+1)).filter fun j : ℕ => K (j+p) = z).card ≤ f

theorem occupancy_of_alias {E : Finset ℤ}
    (h : ∀ x y : ℤ, (x-y).natAbs ≤ M → K x = K y → x-y ∈ E) :
    Occupancy K M E.card := by
  intro p z
  let J := (range (M+1)).filter fun j : ℕ => K (j+p) = z
  by_cases hj : J.Nonempty
  · obtain ⟨i,hi⟩ := hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    refine card_le_card_of_injOn (fun j : ℕ => (j:ℤ)-i) ?_ ?_
    · intro j hj
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      have hd : (((j:ℤ)+p)-(i+p)).natAbs ≤ M := by
        have := mem_range.mp hi
        have := mem_range.mp hj
        omega
      simpa using h _ _ hd (hj'.trans hi'.symm)
    exact fun _ _ _ _ he => Int.ofNat_injective (sub_left_inj.mp he)
  have hz : J.card = 0 := by rw [not_nonempty_iff_eq_empty.mp hj,card_empty]
  exact hz.le.trans (Nat.zero_le _)

theorem plus_occupancy (ha : a ≤ c) (hc : c ≤ H) (hm : M ≤ U.D c) :
    Occupancy (U.plus H a l) M ((U.remoteBox a c 0 0).sets 1).card := by
  apply occupancy_of_alias
  intro x y hd he
  have hh := (Layout.key_eq (U := U) (H := H) (a := a) (b := l) (e := 0)).mp he
  exact Layout.Agree.remote (b := l) (e := 0) (d := 0) ha hc (le_refl 0) (le_refl 0)
    (hd.trans hm) (by simpa using hh)

def offsetKeys (K : ℤ → γ) (P : Finset ℤ) (j : ℕ) :=
  P.image fun p => K (j+p)

def blocked (K : ℤ → γ) (P : Finset ℤ) (B : Finset γ) (M : ℕ) :=
  (range (M+1)).filter fun j => ¬ Disjoint (offsetKeys K P j) B

theorem Occupancy.blocked (h : Occupancy K M f) (P : Finset ℤ) (B : Finset γ) :
    (Run.blocked K P B M).card ≤ P.card*B.card*f := by
  let R (x : ℤ × γ) := (range (M+1)).filter fun j : ℕ => K (j+x.1) = x.2
  have hs : Run.blocked K P B M ⊆ (P ×ˢ B).biUnion R := by
    intro j hj
    obtain ⟨hj,hb⟩ := mem_filter.mp hj
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_biUnion.mpr ⟨(p,_),mem_product.mpr ⟨hp,hz'⟩,mem_filter.mpr ⟨hj,rfl⟩⟩
  rw [← card_product]
  exact (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ (fun p _ => h p.1 p.2))

end
end Erdos1183.Terminal.Run
