import Foundations.TowerWalk

/-! Incompatible conditions cannot both be captured on a club.
Press down once on the ordered pair of conditions. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Limit.OrderTest

theorem common_of_positive (m : ModelsZFC M) (sk : SupercompactIn M κ)
    (h : Positive M (rankIn M κ) C) (hp : p ∈ space M κ) (hq : q ∈ space M κ)
    (k : ∀ a ∈ C, Captures M a p ∧ Captures M a q) :
    Common (space M κ) (order M κ) p q := by
  obtain ⟨X,hx,A,rfl,r⟩ := unpack m.1 hp
  obtain ⟨Y,hy,B,rfl,s⟩ := unpack m.1 hq
  let U := X ∪ Y
  have hu := (Magidor.cut m.1 sk).un hx hy
  have l : X ⊆ U := fun _ e => mem_union.mpr (.inl e)
  have j : Y ⊆ U := fun _ e => mem_union.mpr (.inr e)
  let V := CountableIn M U
  let D := Projection.pull V X A ∩ Projection.pull V Y B
  have hv := countable_in m.1 (low hu)
  have hd : D ∈ M := m.1.intersection (Projection.pull_mem m.1 hv (low hx) r.member)
    (Projection.pull_mem m.1 hv (low hy) s.member)
  have v : D ⊆ V := fun _ e => (mem_sep.mp (mem_inter.mp e).1).1
  have w := h.down m (low hu) (m.1.rank_mem sk.2.1.1) (inside m.1 sk hu) hd v (by
    intro a ha
    have z := trace_count m.1 (h.domain ha) (low hu)
    obtain ⟨b,c⟩ := k _ ha
    apply mem_inter.mpr
    rw [pull_iff z,pull_iff z,trace_trace l,trace_trace j]
    exact ⟨((captures_iff m.1 hp).mp b).2,((captures_iff m.1 hq).mp c).2⟩)
  have t := w.condition m.1 sk hu
  exact ⟨_,t,(below m.1 t hp).mpr ⟨l,fun _ e => (pull_iff (v e)).mp (mem_inter.mp e).1⟩,
    (below m.1 t hq).mpr ⟨j,fun _ e => (pull_iff (v e)).mp (mem_inter.mp e).2⟩⟩

def Conflict (M P R a i : Z) :=
  ∃ p ∈ P, ∃ q ∈ P, i = pair p q ∧ Captures M a p ∧ Captures M a q ∧ ¬ Common P R p q

theorem conflicts_mem (m : ModelsZF M) (hk : K ∈ M) (hs : S ∈ M) (hr : R ∈ M) :
    filterPairs (prod (CountableIn M K) K) (Conflict M S R) ∈ M := by
  have v : InModel M ![S,R] := by intro i; fin_cases i; exact hs; exact hr
  let j := fun i : Fin 2 => some (some (some i))
  apply table_mem m (m.product (countable_in m hk) hk) _ v _
    (fun W u => Conflict W (u (j 0)) (u (j 1)) (u (some none)) (u none))
  · unfold Conflict Captures Restricts Common
    firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl


def Coherent (M : Z) (κ : Ord) (a : Z) :=
  ∀ p ∈ space M κ, ∀ q ∈ space M κ, Captures M a p → Captures M a q →
    Common (space M κ) (order M κ) p q

theorem coherent_club (m : ModelsZFC M) (sk : SupercompactIn M κ) :
    HoldsClub M (rankIn M κ) (Coherent M κ) := by
  let K := rankIn M κ
  let S := space M κ
  let R := order M κ
  let F := filterPairs (prod (Samples M κ) K) (Conflict M S R)
  let A := (Samples M κ).sep fun a => ∃ i ∈ a, pair a i ∈ F
  have hk := m.1.rank_mem sk.2.1.1
  have hf : F ∈ M := conflicts_mem m.1 hk (space_mem m.1 sk.2.1.1) (order_mem m.1 sk.2.1.1)
  have ha : A ∈ M := by
    have k : Expressible (fun _ (v : Option (Fin 1) → Z) =>
        ∃ i ∈ v none, pair (v none) i ∈ v (some 0)) := by firstOrder
    exact k.sep m.1 (countable_in m.1 hk) ![F] (by intro i; fin_cases i; exact hf)
  have sub : A ⊆ Samples M κ := sep_subset
  obtain ⟨C,c,u⟩ := miss ha sub (by
    intro h
    obtain ⟨i,_,w⟩ := h.press m hk hf (fun _ e => (mem_sep.mp e).2)
    obtain ⟨a,e⟩ := w.exists m hk
    obtain ⟨p,hp,q,hq,rfl,_,_,n⟩ := (pair_filterPairs.mp (mem_sep.mp e).2).2
    apply n
    apply common_of_positive m sk w hp hq
    intro b hb
    obtain ⟨_,_,_,_,r,j,k,_⟩ := (pair_filterPairs.mp (mem_sep.mp hb).2).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp r
    exact ⟨j,k⟩)
  have t : HoldsClub M K (fun a => a ∉ A) := ⟨_,c,u⟩
  apply (t.and m hk (ready_club m hk (Magidor.cut m.1 sk) hk (fun _ h => h))).mono
  rintro a h ⟨n,k⟩ p hp q hq l r
  by_contra z
  have b := mem_inter.mp (k.2.1 (pair_mem_prod.mpr
    ⟨mem_inter.mpr ⟨l.1,(mem_sep.mp hp).1⟩,mem_inter.mpr ⟨r.1,(mem_sep.mp hq).1⟩⟩))
  exact n (mem_sep.mpr ⟨h,_,b.1,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,b.2⟩,
    _,hp,_,hq,rfl,l,r,z⟩⟩)

end
end UniversalDet.Foundations.Tower
