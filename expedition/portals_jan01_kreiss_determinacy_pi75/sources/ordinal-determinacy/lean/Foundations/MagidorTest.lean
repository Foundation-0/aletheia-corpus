import Foundations.SimulationWitness

/-! A single formula for the reflection argument. The rank history H
supplies both adjacent levels. The parameter Y is the fixed target. -/
namespace UniversalDet.Foundations.Magidor
noncomputable section
open ZFSet Simulation Limit.Hierarchy
variable {M W H Y G a : Z} {θ δ κ α η : Ord}

def Candidate (W d w H Y a : Z) : Prop :=
  ∃ θ ∈ d, ∃ t ∈ d, ∃ α ∈ θ, ∃ Q ∈ W, ∃ X ∈ W, ∃ b ∈ Q, ∃ G ∈ W,
    (∀ z ∈ W, z ∈ t ↔ z = θ ∨ z ∈ θ) ∧ pair θ Q ∈ H ∧ pair t X ∈ H ∧
    (∀ i ∈ α, pair i i ∈ G) ∧ pair α d ∈ G ∧ pair b a ∈ G ∧ Test W w G X Y

theorem candidate_code : Expressible (fun W (v : Fin 5 → Z) =>
    Candidate W (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  unfold Candidate
  iterate 3 apply Expressible.bounded
  iterate 2 apply Expressible.bound
  apply Expressible.bounded
  apply Expressible.bound
  iterate 6
    apply Expressible.conj
    · firstOrder
  apply test_code

theorem ranked (h : α.toZFSet ∈ M) (lt : α < θ) : α.toZFSet ∈ rankIn M θ :=
  rankIn_iff.mpr ⟨h,by rwa [Ordinal.rank_toZFSet]⟩

theorem rise (lt : α ≤ θ) : rankIn M α ⊆ rankIn M θ := by
  intro x h
  exact rankIn_iff.mpr ⟨(rankIn_iff.mp h).1,(rankIn_iff.mp h).2.trans_le lt⟩

theorem decode (m : ModelsZF M) (t : W.IsTransitive) (sub : W ⊆ M)
    (hd : δ.toZFSet ∈ W) (hw : omegaZ ∈ W) (hh : Correct M H δ)
    (lt : δ < κ) (hy : rankIn M (κ+1) ∈ M) (ha : a ∈ rankIn M κ)
    (hs : Space M (rankIn M (κ+1)) ∈ W)
    (c : Candidate W δ.toZFSet omegaZ H (rankIn M (κ+1)) a) :
    ∃ θ < δ, ∃ α < θ, ∃ b ∈ rankIn M θ, ∃ j : Z → Z,
      graphOn (rankIn M (θ+1)) j ∈ M ∧
      Elementary (fun _ => False) (rankIn M (θ+1)) (rankIn M (κ+1)) j ∧
      (∀ ξ < α, j ξ.toZFSet = ξ.toZFSet) ∧ j α.toZFSet = δ.toZFSet ∧ j b = a := by
  obtain ⟨u,hu,v,hv,i,hi,Q,hq,X,hx,b,hb,G,hg,next,q,x,fix,mv,ent,test⟩ := c
  obtain ⟨θ,hθ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
  obtain ⟨α,hα,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  have eq : v = (θ+1).toZFSet := by
    rw [Ordinal.toZFSet_add_one]
    ext z
    constructor
    · intro k
      exact mem_insert_iff.mpr ((next _ (t _ (t _ hd hv) k)).mp k)
    intro k
    have low := t _ hd hu
    have hz : z ∈ W := (mem_insert_iff.mp k).elim (fun r => r.symm ▸ low) (fun l => t _ low l)
    exact (next z hz).mpr (mem_insert_iff.mp k)
  subst v
  have ls := Ordinal.toZFSet_mem_toZFSet_iff.mp hv
  obtain rfl := ((hh _ hθ).2 _ (sub hq)).mp q
  obtain rfl := ((hh _ ls).2 _ (sub hx)).mp x
  have sk : κ < κ+1 := lt_add_one _
  have st : θ < θ+1 := lt_add_one _
  have cx := complete m t sub hy hs (rise (ls.trans (lt.trans sk)).le)
  have cy := complete m t sub hy hs (fun _ h => h)
  obtain ⟨j,hj,e,read⟩ := sound m (sub hx) hy (sub hg) t hw cx cy test
  have hm := sub hd
  have low (β : Ord) (l : β < θ) : β.toZFSet ∈ M :=
    m.trans _ hm (Ordinal.toZFSet_mem_toZFSet_iff.mpr (l.trans hθ))
  refine ⟨θ,hθ,α,hα,b,hb,j,hj,e,?_,read _ (ranked (low _ hα) (hα.trans st))
    _ (ranked hm (lt.trans sk)) mv,read _ (rise st.le hb) _ (rise sk.le ha) ent⟩
  intro ξ hξ
  have h := hξ.trans hα
  exact read _ (ranked (low _ h) (h.trans st)) _
    (ranked (low _ h) (h.trans (hθ.trans (lt.trans sk))))
    (fix _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ))

end
end UniversalDet.Foundations.Magidor
