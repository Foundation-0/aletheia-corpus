import Foundations.MasterOrder

/-! A total master below any specified image condition. Work inside the
tower target on the image of the cone and enumerate the dense open
sets through their countable image. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}

theorem total_master (m : ModelsZFC M) (b : Base M P R)
    (cl : LiteralClosed M P R) (lim : IsSuccLimit δ) (lt : P.rank < δ)
    (s : OrdinaryTower M δ) (k : s.Index) (hp : p ∈ P) :
    ∃ q, Master M P R (s.images k) q ∧
      relates ((s.images k).map R) q ((s.images k).map p) := by
  let j := s.images k
  have n := target_model m j
  have a := map_base b j n.1
  let C := P.sep fun x => relates R x p
  have hc : C ∈ M := by
    have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        pair (v none) (v (some 0)) ∈ v (some 1)) := by firstOrder
    exact code.sep m.1 b.order.conditions ![p,R] (by
      intro i; fin_cases i; exact b.point hp; exact b.order.order)
  have small := (rank_mono (show C ⊆ P from sep_subset)).trans_lt lt
  let B := imageSupport j.map C
  let E := imageSupport j.map (openSets M P R)
  have hb : B ∈ j.target := seed_mem s k hc small
  have he := seed_count s k (openSets_in m.1 b.order.conditions b.order.order) (rank_dense M R lim lt)
  have en : E.Nonempty := ⟨_,mem_range.mpr ⟨⟨P,dense_self b⟩,rfl⟩⟩
  have bn : B.Nonempty := ⟨_,mem_range.mpr ⟨⟨p,mem_sep.mpr ⟨hp,b.reflexive hp⟩⟩,rfl⟩⟩
  have cone : ∀ x ∈ B, relates (j.map R) x (j.map p) := by
    intro x hx
    obtain ⟨t,rfl⟩ := mem_range.mp hx
    exact j.elem.entry m.1.trans j.trans b.order.order (mem_sep.mp t.property).2
  have sub : B ⊆ j.map P := fun _ hx => a.left (cone _ hx)
  have base := restrict_base a hb sub
  let O := (prod B E).sep fun z => ∃ x ∈ B, ∃ y ∈ E, z = pair x y ∧ x ∈ y
  have ho : O ∈ j.target := by
    have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ x ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair x y ∧ x ∈ y) := by firstOrder
    have e := (countable_parts he).1
    exact code.sep n.1 (n.1.product hb e) ![B,E] (by intro i; fin_cases i; exact hb; exact e)
  have hit : ∀ x ∈ B, ∀ y ∈ E, ∃ z ∈ B, relates (induced (j.map R) B) z x ∧ pair z y ∈ O := by
    intro x hx y hy
    obtain ⟨u,rfl⟩ := mem_range.mp hx
    obtain ⟨d,rfl⟩ := mem_range.mp hy
    obtain ⟨hd,dense⟩ := openSets_iff.mp d.property
    obtain ⟨hu,le⟩ := mem_sep.mp u.property
    obtain ⟨z,hz,w⟩ := dense.2.1 _ hu
    have mem : j.map z ∈ B :=
      mem_range.mpr ⟨⟨z,mem_sep.mpr ⟨b.left w,b.chain w le⟩⟩,rfl⟩
    refine ⟨_,mem,Successor.imposed.mpr ⟨j.elem.entry m.1.trans j.trans b.order.order w,mem,hx⟩,?_⟩
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨mem,hy⟩,_,mem,_,hy,rfl,
      (j.elem.mem (b.point (b.left w)) hd).mp hz⟩
  obtain ⟨f,hf,step,all⟩ := cover_countable base (dc_zfc n) ho he en bn hit
  let F : Play (Letter (j.map P)) := fun i => ⟨(f i).val,sub (f i).property⟩
  obtain ⟨q,hq,le⟩ := map_closed b j cl F hf (fun i => (Successor.imposed.mp (step i)).1)
  refine ⟨q,⟨hq,?_⟩,a.chain (le 0) (cone _ (f 0).property)⟩
  intro D hd
  obtain ⟨i,l⟩ := all _ (mem_range.mpr ⟨⟨D,hd⟩,rfl⟩)
  obtain ⟨x,_,y,_,e,u⟩ := (mem_sep.mp l).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨z,eq⟩ := mem_range.mp (f i).property
  change j.map z.val = (f i).val at eq
  rw [← eq] at u
  refine ⟨_,(j.elem.mem (m.1.trans _ hc z.property) (openSets_iff.mp hd).1).mpr u,?_⟩
  rw [eq]
  exact le i

end
end UniversalDet.Foundations.Persist
