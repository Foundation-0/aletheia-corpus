import Conjectures.Asides.Xkcd2529Random

/-! # A bound for the number of lines with more than h incident points -/

namespace MarbleWalk.Drawing
open Finset
open scoped Classical
noncomputable section

def onLine (S : Finset Pt) (g : Graph) := S.filter (onGraph g)

def chain (S : Finset Pt) (g : Graph) :=
  ((S ×ˢ S).image fun t => Edge.mk t.1 t.2 g).filter (Valid S)

variable {S : Finset Pt} {g : Graph} {e : Edge} {h : ℕ}

theorem mem_chain : e ∈ chain S g ↔ Valid S e ∧ e.g = g := by
  constructor
  · intro he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    obtain ⟨_,_,rfl⟩ := mem_image.mp he
    exact ⟨hv,rfl⟩
  rintro ⟨he,rfl⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(e.a,e.b),mem_product.mpr ⟨he.left,he.right⟩,rfl⟩,he⟩

theorem preceding {p q : Pt} (hp : p ∈ onLine S g) (hq : q ∈ onLine S g)
    (hlt : p.1 < q.1) : q ∈ (chain S g).image Edge.b := by
  let A := (onLine S g).filter fun r => r.1 < q.1
  have hn : A.Nonempty := ⟨p,mem_filter.mpr ⟨hp,hlt⟩⟩
  obtain ⟨r,hr,hm⟩ := exists_max_image A Prod.fst hn
  obtain ⟨hr,he⟩ := mem_filter.mp hr
  obtain ⟨hr,hr'⟩ := mem_filter.mp hr
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  refine mem_image.mpr ⟨⟨r,q,g⟩,mem_chain.mpr ⟨⟨hr,hq,he,hr',hq',?_⟩,rfl⟩,rfl⟩
  intro u hu ha hb
  exact ha.1.not_ge (hm u (mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hb⟩,ha.2⟩))

theorem chain_lower (hR : h < (onLine S g).card) : h ≤ (chain S g).card := by
  obtain ⟨p,hp,hm⟩ := exists_min_image (onLine S g) Prod.fst
    (card_pos.mp (Nat.zero_le h |>.trans_lt hR))
  have sub : onLine S g ⊆ insert p ((chain S g).image Edge.b) := by
    intro q hq
    rcases (hm q hq).eq_or_lt with he|he
    · have h₁ : val g p.1 = p.2 := (mem_filter.mp hp).2
      have h₂ : val g q.1 = q.2 := (mem_filter.mp hq).2
      have eq : q = p := Prod.ext he.symm (by rw [← h₁,← h₂,he])
      exact mem_insert.mpr (Or.inl eq)
    exact mem_insert.mpr (Or.inr (preceding hp hq he))
  have e := (card_le_card sub).trans (card_insert_le _ _)
  have a : ((chain S g).image Edge.b).card ≤ (chain S g).card := card_image_le
  omega

theorem incidence (S : Finset Pt) (L : Finset Graph) (hs : 0 < S.card) (hh : 0 < h)
    (hr : ∀ g ∈ L, h < (onLine S g).card) :
    (L.card:ℝ) ≤ 4*S.card/h + 32*(S.card:ℝ)^2/(h:ℝ)^3 := by
  let E := L.biUnion (chain S)
  have ok (e) (he : e ∈ E) : Valid S e ∧ e.g ∈ L := by
    obtain ⟨g,hg,h'⟩ := mem_biUnion.mp he
    obtain ⟨hv,rfl⟩ := mem_chain.mp h'
    exact ⟨hv,hg⟩
  apply edge_bound (fun e he => (ok e he).1) (fun e he => (ok e he).2) hh hs
  unfold E
  rw [card_biUnion,mul_comm,← smul_eq_mul,← sum_const]
  · exact sum_le_sum fun g hg => chain_lower (hr g hg)
  intro g _ l _ hne
  exact disjoint_left.mpr fun _ ha hb =>
    hne ((mem_chain.mp ha).2.symm.trans (mem_chain.mp hb).2)

end
end MarbleWalk.Drawing
