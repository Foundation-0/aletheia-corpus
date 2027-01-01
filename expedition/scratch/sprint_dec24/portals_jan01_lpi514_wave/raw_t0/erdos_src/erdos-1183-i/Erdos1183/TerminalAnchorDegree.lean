import Erdos1183.TerminalAnchorLabel
import Erdos1183.TerminalPruneReveal

/-! A region of the contact graph contains few successful starts
if each primary key has a small class and the region contains
no large disjoint sample of primary readings. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset
open scoped Classical
noncomputable section

variable {β : Type*} {G : ℤ → β} {v : RunRow} {M k b j : ℕ}
variable {S J : Finset ℕ} {D : Finset ℤ}

def degree (v : RunRow) (b : ℕ) := (v.gaps+1)^2*b

theorem key_mem {z : β} :
    z ∈ offsetKeys G (offsets v) j ↔ ∃ t ≤ v.gaps, label G v t j = z := by
  constructor
  · intro hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact ⟨t,Nat.le_of_lt_succ (mem_range.mp ht),by unfold label;congr 1;omega⟩
  rintro ⟨t,ht,rfl⟩
  exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le ht)),
    by unfold label;congr 1;omega⟩

theorem noCrowd.neighbors (h : noCrowd G v M b S) (hs : J ⊆ success S M [v]) (x : ℕ) :
    (J.filter fun y => ¬ Disjoint (offsetKeys G (offsets v) y)
      (offsetKeys G (offsets v) x)).card ≤ degree v b := by
  let T := range (v.gaps+1) ×ˢ range (v.gaps+1)
  let F (p : ℕ × ℕ) := classAt G v M S p.1 (label G v p.2 x)
  have hh : degree v b = T.card*b := by simp [degree,T,sq]
  rw [hh]
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul T F b ?_)
  · intro y hy
    obtain ⟨hy,hz⟩ := mem_filter.mp hy
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hz
    obtain ⟨r,hr,he⟩ := key_mem.mp hz
    obtain ⟨s,hs',he'⟩ := key_mem.mp hz'
    exact mem_biUnion.mpr ⟨(r,s),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hr),mem_range.mpr (Nat.lt_succ_of_le hs')⟩,
      mem_filter.mpr ⟨hs hy,he.trans he'.symm⟩⟩
  exact fun _ ht => h _ (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp ht).1)) _

def neighbours (G : ℤ → β) (D : Finset ℤ) (v : RunRow) (M : ℕ)
    (S : Finset ℕ) (j : ℕ) := contacts G D M j ∩ success S M [v]

def noPack (G : ℤ → β) (D : Finset ℤ) (v : RunRow) (M k : ℕ) (S : Finset ℕ) :=
  ∀ x ≤ M, records (offsetKeys G (offsets v)) (neighbours G D v M S x) k = ∅

theorem noPack.contacts (h : noPack G D v M k S) (hc : noCrowd G v M b S)
    (hs : J ⊆ success S M [v]) (x : ℕ) (hx : x ∈ J) :
    (J.filter fun y => ¬ Disjoint (offsetKeys G D y) (offsetKeys G D x)).card ≤
      k*degree v b := by
  have hd : neighbours G D v M S x ⊆ success S M [v] := inter_subset_right
  have hr := records_lower (L := offsetKeys G (offsets v))
    (V := neighbours G D v M S x) (fun y _ => hc.neighbors hd y) k
  rw [h x (mem_success.mp (hs hx)).1,card_empty] at hr
  have ht : (neighbours G D v M S x).card ≤ k*degree v b := by
    by_contra! hu
    exact (Nat.pow_pos (Nat.sub_pos_of_lt hu)).not_ge hr
  refine (card_le_card ?_).trans ht
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_inter.mpr ⟨mem_contacts.mpr ⟨(mem_success.mp (hs hy)).1,he⟩,hs hy⟩

end
end Erdos1183.Terminal.Run.Anchor
