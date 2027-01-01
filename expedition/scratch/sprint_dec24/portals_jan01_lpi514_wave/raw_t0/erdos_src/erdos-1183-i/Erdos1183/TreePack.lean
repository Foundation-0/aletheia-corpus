import Erdos1183.TreeStarts
import Erdos1183.TreeExtract
import Erdos1183.TerminalBinomial

/-! Extraction of independent requests from many AP starts at a
common step. Window multiplicities may be much larger than the
within-row multiplicities. -/

namespace Erdos1183.Tree.Many
open Finset Terminal
open scoped Classical BigOperators

variable {β : Type*} [DecidableEq β] {key : ℕ → β}
    {W X I P : Finset ℕ} {a d e h s R D N k l m : ℕ}

def keys (key : ℕ → β) (e h a : ℕ) := (row a e h).image key

def sites (e h : ℕ) (P : Finset ℕ) := P.biUnion fun a => row a e h

def width (h D : ℕ) := (h+1)*((h+1)*D)

def Loads (key : ℕ → β) (W : Finset ℕ) (D : ℕ) : Prop :=
  ∀ b, (W.filter fun x => key x = b).card ≤ D

theorem Loads.card (h : Loads key W D) : W.card ≤ (W.image key).card * D := by
  have := union_cost (W.image key) (fun b => W.filter fun x => key x = b) (fun b _ => h b)
  rwa [image_biUnion_filter_eq] at this

theorem row_keys (he : 0 < e) (hd : 6*d ≤ h+1)
    (hload : Loads key (row a e h) 2) : 3*d ≤ (keys key e h a).card := by
  have hc := hload.card
  rw [row_card he] at hc
  unfold keys
  omega

theorem row_contact (hW : ∀ a ∈ I, row a e h ⊆ W) (hload : Loads key W D) (b : β) :
    (contact I (fun a => {a}) (keys key e h) b).card ≤ (h+1)*D := by
  let Z := W.filter fun x => key x = b
  have hs : contact I (fun a => {a}) (keys key e h) b ⊆
      (range (h+1)).biUnion fun j => Z.image (fun x => x - j*e) := by
    intro a ha
    obtain ⟨a',ha',hb,hEq⟩ := mem_contact.mp ha
    obtain rfl := mem_singleton.mp hEq
    obtain ⟨x,hx,hb⟩ := mem_image.mp hb
    have hz : x ∈ Z := mem_filter.mpr ⟨hW _ ha' hx,hb⟩
    obtain ⟨j,hj,rfl⟩ := mem_row.mp hx
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_image.mpr ⟨_,hz,by simp⟩⟩
  exact (card_le_card hs).trans ((union_cost _ _ fun _ _ => card_image_le.trans (hload b)).trans
    (by rw [card_range]))

theorem pack (he : 0 < e) (hW : ∀ a ∈ I, row a e h ⊆ W) (hload : Loads key W D) :
    ∃ P ⊆ I, (P : Set ℕ).PairwiseDisjoint (keys key e h) ∧
      I.card ≤ P.card * width h D := by
  obtain ⟨P,hp,hd,hc⟩ := extract (T := fun a => {a})
    (fun a _ => ⟨key a,mem_image_of_mem _ row_first⟩)
    (fun _ _ => card_image_le.trans (row_card he).le) (row_contact hW hload)
  refine ⟨P,hp,hd,?_⟩
  simpa [width,Nat.mul_assoc] using hc

theorem sites_subset :
    sites e h P ⊆ X ↔ ∀ a ∈ P, row a e h ⊆ X := by
  simp [sites,biUnion_subset_iff_forall_subset]

theorem support_size (hsep : (P : Set ℕ).PairwiseDisjoint (keys key e h))
    (hmin : ∀ a ∈ P, 3*d ≤ (keys key e h a).card) :
    3*(d*P.card) ≤ ((sites e h P).image key).card := by
  rw [sites,biUnion_image]
  change 3*(d*P.card) ≤ (P.biUnion (keys key e h)).card
  rw [card_biUnion hsep]
  calc
    _ = ∑ _ ∈ P, 3*d := by simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    _ ≤ _ := sum_le_sum hmin


def SmallFree (X : Finset ℕ) (h e₀ : ℕ) : Prop :=
  ∀ e, 0 < e → ∀ a, row a e h ⊆ X → e₀ ≤ e

variable {e₀ : ℕ}

structure Conditions (key : ℕ → β) (W : Finset ℕ) (N e₀ h d D : ℕ) : Prop where
  diameter : ∀ x ∈ W, ∀ y ∈ W, x ≤ y+N
  length : 0 < h
  rates : 6*d ≤ h+1
  loads : Loads key W D
  rows : ∀ e, 0 < e → e₀ ≤ e → ∀ a, row a e h ⊆ W → Loads key (row a e h) 2

def starts (a R F k : ℕ) := (range (R*F*k)).image (a+·)

def listings (key : ℕ → β) (W : Finset ℕ) (e h d a R F k : ℕ) :=
  ((starts a R F k).powersetCard k).filter fun P =>
    sites e h P ⊆ W ∧ 3*(d*k) ≤ ((sites e h P).image key).card

def labels (W : Finset ℕ) (N s F : ℕ) :=
  ((range (N+1)) ×ˢ W ×ˢ range (W.card+1)).filter fun z => s < z.2.2*F

theorem labels_card (W : Finset ℕ) (N s F : ℕ) :
    (labels W N s F).card ≤ (N+1) * (W.card * (W.card+1)) :=
  card_filter_le _ _ |>.trans (by simp)

theorem translation (hU : I ⊆ range (m+1)) (hp : 0 < I.card) (l : ℕ) :
    ∃ a ∈ I.image (l+·), ∀ x ∈ I.image (l+·), a ≤ x ∧ x ≤ a+m := by
  let S := I.image (l+·)
  have hn : S.Nonempty := (card_pos.mp hp).image _
  refine ⟨_,S.min'_mem hn,?_⟩
  have hs := S.min'_mem hn
  obtain ⟨i,_,hi⟩ := mem_image.mp hs
  intro x hx
  refine ⟨S.min'_le _ hx,?_⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have := mem_range.mp (hU hj)
  change l+i = S.min' hn at hi
  omega

theorem encode (c : Conditions key W N e₀ h d D) (hx : X ⊆ W) (hs : SmallFree X h e₀)
    (he : 0 < e) (hU : I ⊆ range (m+1)) (hi : s < I.card)
    (hX : ∀ u ∈ I, row (l+u) e h ⊆ X) (hR : m+1 < I.card*R) :
    ∃ z ∈ labels W N s (width h D),
      ∃ P ∈ listings key W z.1 h d z.2.1 R (width h D) z.2.2, sites z.1 h P ⊆ X := by
  let J := I.image (l+·)
  have hl : J.card = I.card := card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have hj : ∀ a ∈ J, row a e h ⊆ X := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact hX u hu
  have hw : J ⊆ W := fun a ha => hx (hj a ha row_first)
  obtain ⟨a,ha,hlen⟩ := translation hU (by omega) l
  have hbase := hj a ha
  have h₀ := hs e he a hbase
  have hen : e ≤ N := by
    have hb := c.diameter _ (hx (hbase row_last)) a (hw ha)
    exact (Nat.le_mul_of_pos_left e c.length).trans (Nat.le_of_add_le_add_left hb)
  obtain ⟨P,hp,hsep,hpack⟩ := pack he (fun a ha => (hj a ha).trans hx) c.loads
  have hk := card_le_card (hp.trans hw)
  rw [hl] at hpack
  refine ⟨(e,a,P.card),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by exact Nat.lt_succ_of_le hen),
    mem_product.mpr ⟨hw ha,mem_range.mpr (by exact Nat.lt_succ_of_le hk)⟩⟩,hi.trans_le hpack⟩,
    P,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,rfl⟩,
      sites_subset.mpr (fun x hx' => (hj x (hp hx')).trans hx),
      support_size hsep (fun x hx' => row_keys he c.rates
        (c.rows e he h₀ x ((hj x (hp hx')).trans hx)))⟩,
    sites_subset.mpr (fun x hx' => hj x (hp hx'))⟩
  intro x hx'
  obtain ⟨hl',hu⟩ := hlen x (hp hx')
  have htop : m+1 < R * width h D * P.card := by
    rw [Nat.mul_assoc,Nat.mul_comm R,Nat.mul_comm (width h D)]
    exact hR.trans_le (Nat.mul_le_mul_right _ hpack)
  exact mem_image.mpr ⟨x-a,mem_range.mpr (by dsimp;omega),Nat.add_sub_of_le hl'⟩

end Erdos1183.Tree.Many


