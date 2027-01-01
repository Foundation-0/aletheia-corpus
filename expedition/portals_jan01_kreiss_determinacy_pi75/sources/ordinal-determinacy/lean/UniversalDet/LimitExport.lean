import UniversalDet.LimitUp

/-!
# Export of countable iteration calculations to arbitrary grounds

Every stage and every pair of stages are named before collapsing.
The five-field record, including the exact carrier and relation,
commutes with the uncollapse. Low rank at a reflected cut descends
to the countable ground by elementarity and then ascends using the
actual image rank. No external generic over the full ground occurs.
-/
namespace UniversalDet.Limit.Family
noncomputable section
open ZFSet Forcing
variable {D E : Z} {π : Z → Z} {i j : Ord} {r : Recurrence.Rule}
    {S T : Stages.Series}

def push (π : Z → Z) (d : Stages.Data) : Stages.Data :=
  ⟨π d.P,π d.R,up π d.γ,up π d.δ,π d.U⟩

theorem Process.image (h : Process r D S) (e : Map D E π) (m : ModelsZF E)
    (hi : i.toZFSet ∈ D) :
    Recurrence.process r E ∅ (up π i).toZFSet = (push π (S i)).code := by
  have k := Recurrence.process_map h.code h.model m e.elem h.model.empty
    (isOrdinal_toZFSet _) hi ((e.ordinal hi).mp (isOrdinal_toZFSet _))
  rw [empty_image e,e.ord hi,h.record _ hi] at k
  rw [← k]
  have t {x y : Z} (hx : x ∈ D) (hy : y ∈ D) : π (pair x y) = pair (π x) (π y) :=
    e.elem.ordered e.left e.right hx hy (h.model.ordered hx hy)
  obtain ⟨hp,hr,hg,hd,hu⟩ := h.fields hi
  unfold Stages.Data.code Stages.record
  rw [t (h.model.ordered hp hr) (h.model.ordered (h.model.ordered hg hd) hu),
    t hp hr,t (h.model.ordered hg hd) hu,t hg hd,e.ord hg,e.ord hd]
  rfl

theorem Process.agree (h : Process r D S) (u : Process r E T) (e : Map D E π)
    (hi : i.toZFSet ∈ D) : T (up π i) = push π (S i) := by
  have inside := e.elem.maps hi
  rw [e.ord hi] at inside
  exact Stages.code_inj ((u.record _ inside).symm.trans (h.image e u.model hi))

def Universal (r : Recurrence.Rule) :=
  ∀ D, Basis D → (D : Set Z).Countable → ∃ S, Legal r D S

namespace Universal
variable (l : Universal r) (b : Basis E)
include l b

theorem names (hi : i.toZFSet ∈ E) (hj : j.toZFSet ∈ E) :
    ∃ D π S, Map D E π ∧ Legal r D S ∧ ∃ a c : Ord,
      a.toZFSet ∈ D ∧ c.toZFSet ∈ D ∧ up π a = i ∧ up π c = j := by
  obtain ⟨D,π,m,d,k⟩ := b.named ((Set.countable_singleton j.toZFSet).insert i.toZFSet)
  obtain ⟨x,hx,eq⟩ := k _ (Or.inl rfl) hi
  obtain ⟨y,hy,eq'⟩ := k _ (Or.inr rfl) hj
  obtain ⟨a,rfl,r⟩ := Seed.pull_ordinal m hx eq
  obtain ⟨c,rfl,t⟩ := Seed.pull_ordinal m hy eq'
  obtain ⟨S,h⟩ := l _ d m.count
  exact ⟨D,π,S,m,h,a,c,hx,hy,r,t⟩

theorem process : ∃ T, Process r E T := by
  classical
  have record (i : Ord) (hi : i.toZFSet ∈ E) :
      ∃ d : Stages.Data, Recurrence.process r E ∅ i.toZFSet = d.code := by
    obtain ⟨D,π,S,m,h,a,_,ha,_,rfl,_⟩ := l.names b hi hi
    exact ⟨_,h.image m b.model ha⟩
  let T (i : Ord) := if hi : i.toZFSet ∈ E then (record i hi).choose
    else (⟨∅,∅,0,0,∅⟩ : Stages.Data)
  obtain ⟨_,_,_,_,h,_⟩ := l.names b b.model.omega_mem b.model.omega_mem
  refine ⟨T,h.code,b.model,?_⟩
  intro i hi
  unfold T
  rw [dite_eq_left hi]
  exact (record i hi).choose_spec

theorem system : ∃ T, System r E T := by
  obtain ⟨T,w⟩ := l.process b
  refine ⟨T,w,?_,?_,?_⟩
  · intro i hi
    obtain ⟨D,π,S,m,h,a,_,ha,_,rfl,_⟩ := l.names b hi hi
    rw [h.agree w m ha]
    exact (h.basic ha).ascend m h.model ha
  · intro i j lt hj
    have hi := b.model.trans _ hj (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
    obtain ⟨D,π,S,m,h,a,c,ha,hc,rfl,rfl⟩ := l.names b hi hj
    rw [h.agree w m ha,h.agree w m hc]
    exact (h.nested ((m.lt ha hc).mpr lt) hc).ascend m h.model b.model ha
      (h.fields hc).1 (h.fields hc).2.1 (h.fields ha).1 (h.fields ha).2.1
  · intro i hi
    obtain ⟨D,π,S,m,h,a,_,ha,_,rfl,_⟩ := l.names b hi.mem hi.mem
    have d : Reflected D a := ⟨(Iteration.direct_map m.elem h.model b.model ha).mpr
      hi.toDirect,cut_elementary m.elem h.model b.model.trans ha hi.elem⟩
    rw [h.agree w m ha,up,← Iteration.map_rankIn m.elem h.model b.model.trans ha]
    exact (m.subset (h.fields ha).1 (h.model.rank_mem ha)).mp (h.low d)

end Universal
end
end UniversalDet.Limit.Family
