import Erdos1183.TreeClockPacket

/-! Polynomially many names for a large distinct sum rectangle.
Fix one side, then separate translates of that side greedily.
No independence is used in this extraction. -/

namespace Erdos1183.Tree.Rect
open Finset Word Terminal
open scoped Classical BigOperators
noncomputable section

variable {S W U V Y Z P : Finset ℕ} {a t b K k d i : ℕ}

def column (a : ℕ) (U : Finset ℕ) (x : ℕ) := U.image fun u => a+u+x

theorem column_size (a : ℕ) (U : Finset ℕ) (x : ℕ) : (column a U x).card = U.card :=
  card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel (Nat.add_right_cancel he))

theorem apart (a : ℕ) (hb : 0 < b) (hu : U.card = b) (hv : b^3 ≤ V.card) :
    ∃ P ⊆ V, P.card = b ∧ (P : Set ℕ).PairwiseDisjoint (column a U) := by
  have hx (x : ℕ) : (contact V (fun i => {i}) (column a U) x).card ≤ b := by
    have ht : contact V (fun i => {i}) (column a U) x ⊆ U.image (fun u => x-(a+u)) := by
      intro i hi
      obtain ⟨v,_,hx,he⟩ := mem_contact.mp hi
      obtain rfl := mem_singleton.mp he
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨u,hu,by omega⟩
    exact (card_le_card ht).trans (card_image_le.trans hu.le)
  obtain ⟨Q,hq,hs,hc⟩ := Tree.extract (T := fun i => {i}) (L := b)
    (fun i _ => card_pos.mp (by rw [column_size,hu];exact hb))
    (fun i _ => (column_size _ _ _).le.trans hu.le) hx
  have hs' : b^3 ≤ Q.card*b*b := hv.trans (by simpa using hc)
  have hh : b ≤ Q.card := by
    rw [show b^3=b*b*b by ring] at hs'
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hs' hb) hb
  obtain ⟨P,hp,he⟩ := exists_subset_card_eq hh
  exact ⟨P,hp.trans hq,he,hs.subset hp⟩

abbrev Name := ℕ × Finset ℕ × Finset ℕ

def names (W : Finset ℕ) (b : ℕ) :=
  W ×ˢ (W.powersetCard b ×ˢ W.powersetCard b)

def sites (q : Name) := (q.2.1 ×ˢ q.2.2).image fun x => x.1+x.2-q.1

theorem names_size (hw : W.card ≤ 2^i) (b : ℕ) :
    (names W b).card ≤ 2^(i*(1+(b+b))) := by
  have hh : (W.powersetCard b).card ≤ 2^(i*b) := by
    rw [card_powersetCard,pow_mul]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left hw b)
  rw [names,card_product,card_product,mul_add,mul_add,mul_one,pow_add,pow_add]
  exact Nat.mul_le_mul hw (Nat.mul_le_mul hh hh)

theorem recover (a u v : ℕ) (Y Z : Finset ℕ) :
    sites (a+u+v,column a Y v,column a Z u) = Z.biUnion (column a Y) := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨j,k⟩,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨hj,hk⟩ := mem_product.mp hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨y,hy,by dsimp;omega⟩⟩
  intro hx
  obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨(a+y+v,a+z+u),mem_product.mpr
    ⟨mem_image_of_mem _ hy,mem_image_of_mem _ hz⟩,by dsimp;omega⟩

theorem named (hb : 0 < b) (hk : b^3 ≤ K+1) (hs : S ⊆ W) (h : ¬RectangleFree S K) :
    ∃ q ∈ names W b, (sites q).card = b*b ∧ sites q ⊆ S := by
  unfold RectangleFree at h
  push Not at h
  obtain ⟨a,U,V,hu,hv,ha,_⟩ := h
  obtain ⟨Y,hy,hY⟩ := exists_subset_card_eq
    ((Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) b).trans (hk.trans hu.ge))
  obtain ⟨Z,hz,hZ,hd⟩ := apart a hb hY (hk.trans hv.ge)
  obtain ⟨u,hu'⟩ := card_pos.mp (hb.trans_eq hY.symm)
  obtain ⟨v,hv'⟩ := card_pos.mp (hb.trans_eq hZ.symm)
  refine ⟨(a+u+v,column a Y v,column a Z u),mem_product.mpr
    ⟨hs (ha _ (hy hu') _ (hz hv')),mem_product.mpr ⟨?_,?_⟩⟩,?_⟩
  · refine mem_powersetCard.mpr ⟨?_,(column_size ..).trans hY⟩
    intro x hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hx
    exact hs (ha _ (hy hy') _ (hz hv'))
  · refine mem_powersetCard.mpr ⟨?_,(column_size ..).trans hZ⟩
    intro x hx
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
    rw [Nat.add_right_comm]
    exact hs (ha _ (hy hu') _ (hz hz'))
  rw [recover]
  constructor
  · rw [card_biUnion hd]
    simp only [column_size,hY,sum_const,Nat.nsmul_eq_mul,hZ]
  intro x hx
  obtain ⟨z,hz',hx⟩ := mem_biUnion.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hx
  exact ha _ (hy hy') _ (hz hz')

end
end Erdos1183.Tree.Rect

