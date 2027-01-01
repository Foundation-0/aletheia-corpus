import Foundations.SmallLabels

/-! Tower maps fix each higher supercompact. A representative of
δ would have bounded range in δ by regularity, contradicting the
size bound for all the labels into that smaller ordinal. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}
open GHCode Preserve
variable {s : OrdinaryTower M κ}

theorem trim (m : ModelsZFC M) (sc : SupercompactIn M δ) (lt : κ < δ)
    (f : Probe M δ.toZFSet κ) (hf : f.Visible M) :
    ∃ α < δ, IsFunc (CountableIn M f.support) α.toZFSet f.graph := by
  let I := CountableIn M f.support
  have d := Magidor.cut m.1 sc
  have hs : f.support ∈ rankIn M δ := rankIn_iff.mpr ⟨f.inside,f.small.trans lt⟩
  have hi : I ∈ rankIn M δ := by
    unfold I
    rw [Cross.same d hs]
    exact countable_in d hs
  by_cases ne : I.Nonempty
  · obtain ⟨β,l,F,hF,u⟩ := small_onto m sc hi ne
    have hb := m.1.trans _ sc.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
    have h := m.1.compose_mem hb (low hi) sc.2.1.1 hF hf
    obtain ⟨γ,k,q⟩ := Magidor.regular m.1 sc β l _ h (compose_function u.1 f.fn)
    refine ⟨γ+1,(sc.2.1.limit m.1 sc.1.le).succ_lt k,?_,f.fn.2⟩
    intro p hp
    obtain ⟨a,ha,x,hx,rfl⟩ := mem_prod.mp (f.fn.1 hp)
    obtain ⟨i,r,t⟩ := u.2 a ha
    have sub := q i r x (pair_mem_compose.mpr ⟨r,hx,a,ha,t,hp⟩)
    have le := (rank_mono sub).trans_eq (Ordinal.rank_toZFSet γ)
    have e := Ordinal.toZFSet_mem_toZFSet_iff.mpr (le.trans_lt (lt_succ _))
    rw [((isOrdinal_toZFSet _).mem hx).toZFSet_rank_eq] at e
    exact pair_mem_prod.mpr ⟨ha,e⟩
  refine ⟨_,sc.1,?_,f.fn.2⟩
  intro p hp
  obtain ⟨a,ha,_⟩ := mem_prod.mp (f.fn.1 hp)
  exact (ne ⟨a,ha⟩).elim

theorem higher_fixed (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (sk : SupercompactIn M κ) (sc : SupercompactIn M δ) (lt : κ < δ)
    (r : RepresentsAll s) (fix : ∀ Y ∈ M, Y.IsOrdinal → Fixed s Y) (k : s.Index) :
    (s.images k).map δ.toZFSet = δ.toZFSet := by
  let i := s.images k
  have hd := sc.2.1.1
  have o := maps_ordinal i.elem m.1.trans i.trans hd (isOrdinal_toZFSet _)
  suffices (i.map δ.toZFSet).rank ≤ δ by
    exact o.toZFSet_rank_eq.symm.trans (congrArg Ordinal.toZFSet (this.antisymm (floor m.1 i hd)))
  by_contra! l
  have t := Ordinal.toZFSet_mem_toZFSet_iff.mpr l
  rw [o.toZFSet_rank_eq] at t
  have lim := sk.2.1.limit m.1 sk.1.le
  let b := board s m cnt lim hd (isOrdinal_toZFSet _)
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr sc.1⟩
  have ub : ∀ j, δ.toZFSet ∈ (s.images j).map δ.toZFSet := fun j => by
    rw [fix _ hd (isOrdinal_toZFSet _) j k]
    exact t
  obtain ⟨f,hf,z⟩ := represent b sk.2.1.1 r hd ub
  obtain ⟨α,a,fn⟩ := trim m sc lt f hf
  have ha := m.1.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr a)
  have ne : α.toZFSet.Nonempty := by
    have h := Extender.map_func m.1 i.elem i.trans (countable_in m.1 f.inside) ha hf fn
    have e := (pair_mem_prod.mp (h.1 ((b.rep_iff hf).mp z k))).2
    have code : Expressible (fun _ (v : Fin 1 → Z) => ∃ x ∈ v 0, x = x) := by firstOrder
    obtain ⟨x,hx,_⟩ := (code.transfer i.elem m.1.trans i.trans ![α.toZFSet]
      (by intro j; fin_cases j; exact ha)).mpr ⟨_,e,rfl⟩
    exact ⟨_,hx⟩
  let c := board s m cnt lim ha (isOrdinal_toZFSet _) ne
  have sm := small_image c sc lt sk.2.1.1 (Magidor.ranked ha a) r (fix _ ha (isOrdinal_toZFSet _)) k
  have h := Extender.map_func m.1 i.elem i.trans (countable_in m.1 f.inside) ha hf fn
  have e := (pair_mem_prod.mp (h.1 ((b.rep_iff hf).mp z k))).2
  exact mem_irrefl _ ((isOrdinal_toZFSet _).isTransitive _ sm e)

end
end UniversalDet.Foundations.Sealing
