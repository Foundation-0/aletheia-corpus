import Revised.Games

/-! A strategy on a larger old alphabet can code a new binary payoff
even though all plays on that larger alphabet are shared too. -/
namespace UniversalDet.Revised.Games
noncomputable section
open ZFSet Search.Code Search.Code.Small Companion TA Boundary Integration Foundations
open Classical
variable {W D K H I e F R i j p u : Z} {Ω : Cardinal.{0}}

def Added (D W : Z) :=
  ∃ X ∈ D, sequences W X = sequences D X ∧
    ∃ s : Strategy (Letter X), strategyZ s ∈ W ∧ strategyZ s ∉ D

theorem added (r : Joint Ω D K W) : Added D W := by
  obtain ⟨A,pay,_,new⟩ := (agreement r).2.2.2.2.2
  let Y := sequences D bits
  have hy : Y ∈ D := sequences_in r.zf (bits_mem r.zf)
  have ay : A ⊆ Y := by
    intro p l
    obtain ⟨x,rfl⟩ := pay.2 p l
    exact all_sequences x (r.plays _ (bits_mem r.zf) x (r.zfc.1.trans _ pay.1 l))
  let X := insert (natZ 0) (insert (natZ 1) Y)
  have hx : X ∈ D := r.zf.adjoin (natZ_mem r.zf _) (r.zf.adjoin (natZ_mem r.zf _) hy)
  have xy : Y ⊆ X := fun _ l => mem_insert_iff.mpr (.inr (mem_insert_iff.mpr (.inr l)))
  let fn := fun p => if ev p (natZ 0) ∈ A then natZ 1 else natZ 0
  let s : Strategy (Letter X) := fun l => ⟨fn (posZ l),by
    unfold fn
    split
    · exact mem_insert_iff.mpr (.inr (mem_insert _ _))
    exact mem_insert _ _⟩
  have eq : strategyZ s = graphOn (Positions W X) fn := by
    ext z
    constructor
    · intro k
      obtain ⟨l,rfl⟩ := mem_range.mp k
      exact pair_graphOn.mpr ⟨position r.zfc.1 (r.inner.sub hx) l,rfl⟩
    intro k
    obtain ⟨p,h,rfl⟩ := mem_graphOn.mp k
    obtain ⟨l,rfl⟩ := as_list h
    exact (strategyZ_at _ _ _).mpr rfl
  refine ⟨X,hx,Expanded.Canonical.streams r hx,s,?_,?_⟩
  · rw [eq]
    have m := r.zfc.1
    have zero := natZ_mem r.zfc.1 0
    have one := natZ_mem r.zfc.1 1
    have ha := pay.1
    apply graph_mem r.zfc.1 (positions_in r.zfc.1 (r.inner.sub hx))
    unfold fn
    model
  intro old
  have d := r.zf
  have h0 := natZ_mem r.zf 0
  have h1 := natZ_mem r.zf 1
  have hp := positions_in r.zf hx
  have e : A = Y.sep (fun y => ∃ p ∈ Positions D X, ev p (natZ 0) = y ∧
      pair p (natZ 1) ∈ strategyZ s) := by
    ext y
    rw [mem_sep]
    constructor
    · intro l
      let t : List (Letter X) := [⟨_,xy (ay l)⟩]
      have v : ev (posZ t) (natZ 0) = y :=
        ev_eq (isFunc_iff.mp (posZ_isFunc t)).2.1 (posZ_at t 0 (by simp [t]))
      refine ⟨ay l,_,position r.zf hx t,v,(strategyZ_at s _ _).mpr ?_⟩
      change fn (posZ t) = _
      simp only [fn,v,ite_eq_left l]
    rintro ⟨_,p,k,a,b⟩
    obtain ⟨l,rfl⟩ := as_list k
    have f : fn (posZ l) = natZ 1 := (strategyZ_at s l _).mp b
    unfold fn at f
    rw [a] at f
    by_contra no
    rw [ite_eq_right no,natZ_inj] at f
    contradiction
  exact new (e.symm ▸ Rel.sep r.zf hy (p := fun y => ∃ p ∈ Positions D X,
    ev p (natZ 0) = y ∧ pair p (natZ 1) ∈ strategyZ s) (by model))

end
end UniversalDet.Revised.Games
