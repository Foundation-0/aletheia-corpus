import MLFamily
import MLStage

/-! End-to-end application of the reductions to the actual restoration.
    The sole new forcing obligation is explicitly stated as Transport.
    The Mitchell ranks here are computed in W. -/
namespace UniversalDet.MitchellChoice
noncomputable section
open ZFSet Forcing Iteration Search.Code Search.Code.Small Measure TA Descent
variable {W D K M G I F A B U : Z} {Ω : Cardinal.{0}} {κ i : Ord}

theorem normal_regular (m : ModelsZF W) (u : OrdNormal W κ.toZFSet U) : RegularBound W κ := by
  have k := (u.toIsMeasure.parts u.unit).1
  have o := isOrdinal_toZFSet κ
  intro α h F f p
  have d := Ordinal.toZFSet_mem_toZFSet_iff.mpr h
  have ha := m.trans _ k d
  have code : Definable (α := Fin 2) (fun _ v j y =>
      ∃ x ∈ v 0, pair j x ∈ v 1 ∧ x ∈ y) := by
    intro β g j y
    firstOrder
  obtain ⟨L,l,b,t⟩ := section_graph m ha k (@code) (v := ![κ.toZFSet,F])
    (by intro j; fin_cases j; exact k; exact f)
  have e (j) (hj : j ∈ α.toZFSet) (x) (v : pair j x ∈ F) :
      pair j (κ.toZFSet.sep fun y => x ∈ y) ∈ L := by
    have hx := (pair_mem_prod.mp (p.1 v)).2
    have eq : κ.toZFSet.sep (fun y => ∃ z ∈ κ.toZFSet, pair j z ∈ F ∧ z ∈ y) =
        κ.toZFSet.sep (fun y => x ∈ y) := by
      ext y
      rw [mem_sep,mem_sep]
      exact and_congr_right fun _ =>
        ⟨fun ⟨_,_,r,s⟩ => (p.2 _ hj).unique r v ▸ s,fun z => ⟨x,hx,v,z⟩⟩
    rw [← eq]
    exact t j hj
  have z : IsFunc α.toZFSet U L := by
    refine ⟨?_,b.2⟩
    intro a v
    obtain ⟨j,hj,Y,_,rfl⟩ := mem_prod.mp (b.1 v)
    obtain ⟨x,r,_⟩ := p.2 j hj
    exact pair_mem_prod.mpr ⟨hj,(b.2 _ hj).unique (e j hj x r) v ▸
      u.tails _ (pair_mem_prod.mp (p.1 r)).2⟩
  obtain ⟨S,s,c⟩ := u.complete_below m o _ d _ l z
  obtain ⟨y,q⟩ := u.toIsMeasure.nonempty s
  have hy := (u.toIsMeasure.parts s).2 q
  obtain ⟨β,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
  exact ⟨β,lt,fun j r x v =>
    (o.mem hy).isTransitive _ (mem_sep.mp (c _ r _ (e j r x v) q)).2⟩

def Transport (D W G : Z) (κ : Ord) :=
  ∀ i M g, BinaryStage D W G i κ M g → ∀ F ∈ M, Grid κ.toZFSet F →
    ∀ B ∈ W, NamedFamily M W B → TailFamily W κ.toZFSet B →
      StemTransfer M W κ.toZFSet F B g

def Patterns (W I A B : Z) :=
  AllVerdicts W I A B ∧
    ∃ b ∈ W, IsFunc (powers W I) B b ∧ Bounds.Injects (powers W I) B b ∧
      ∀ z U, pair z U ∈ b → Verdict I A U z

def Conclusion (D W I A U : Z) :=
  let C := powers D I
  let T := U ∩ C
  T ∈ D ∧ OrdNormal D I T ∧ CompleteBelow D I T ∧
    (∀ i ∈ I, ({i} : Z) ∉ T) ∧
    ∃ r ∈ W, AtRank W I U r ∧
      ∃ B ∈ W, U ∈ B ∧
      (∀ V, V ∈ B ↔ OrdNormal W I V ∧ V ∩ C = T ∧ AtRank W I V r) ∧
      (∀ V ∈ B, ∀ X ∈ B, ¬ Mitchell W I V X) ∧ Patterns W I A B

theorem from_transport (a : Actual D W G) (c : CardinalIn W κ) (big : Ordinal.omega0 < κ)
    (reg : RegularBound W κ) (x : Transport D W G κ) :
    ∃ M, D ⊆ M ∧ M ⊆ W ∧ ∃ A ∈ W, IsFunc κ.toZFSet (powers W κ.toZFSet) A ∧
      ∀ B ∈ W, B.Nonempty → NamedFamily M W B → TailFamily W κ.toZFSet B →
        Patterns W κ.toZFSet A B := by
  obtain ⟨i,_,M,g,s,F,f,k,A,hA,v,all⟩ := a.reduction c reg big
  have b : Base M (Tri.nodes M κ.toZFSet) (Tri.order M κ.toZFSet) :=
    ⟨s.model,Tri.ground s.model s.card.1 (isOrdinal_toZFSet _)⟩
  exact ⟨M,s.below,fun _ j => s.inside (b.ground s.gen j),A,hA,v,
    fun B h ne defn t => all B h ne t (x i M g s F f k B h defn t)⟩

theorem named_mono (s : D ⊆ M) (h : NamedFamily D W B) : NamedFamily M W B := by
  obtain ⟨n,φ,v,hv,t⟩ := h
  exact ⟨n,φ,v,fun i => s (hv i),t⟩

theorem restoration_of_transport (j : Integration.Joint Ω D K W) (a : Actual D W G)
    (c : CardinalIn W κ) (big : Ordinal.omega0 < κ) (u₀ : OrdNormal W κ.toZFSet U)
    (x : Transport D W G κ) :
    WellOrdered (OrdNormal D κ.toZFSet) (Mitchell D κ.toZFSet) ∧
    ∃ A ∈ W, IsFunc κ.toZFSet (powers W κ.toZFSet) A ∧
      ∀ V, OrdNormal W κ.toZFSet V → Conclusion D W κ.toZFSet A V := by
  have w := j.zfc
  have o := isOrdinal_toZFSet κ
  have k := a.ords _ c.1
  obtain ⟨M,s,_,A,b,l,h⟩ := from_transport a c big (normal_regular w.1 u₀) x
  refine ⟨mitchell_order j.zf j.dc j.ta k o,A,b,l,?_⟩
  intro V v
  obtain ⟨t,d,e,q⟩ := traceLaws j c.1 v
  obtain ⟨r,z,g,y⟩ := existence w c.1 o v
  have rD : r ∈ D := g.toZFSet_rank_eq ▸ a.ords _ (g.toZFSet_rank_eq.symm ▸ z)
  obtain ⟨m,n⟩ := named j.zf w.1 a.sub k (j.zf.power _ k) t rD
  have present := fun {X : Z} => member (U := X) (A := powers D κ.toZFSet)
    (T := V ∩ powers D κ.toZFSet) w.1 c.1 z
  have hv := present.mpr ⟨v,rfl,y⟩
  refine ⟨t,d,e,q,r,z,y,_,m,hv,fun _ => present,?_,h _ m ⟨_,hv⟩ (named_mono s n) ?_⟩
  · intro L a R b p
    obtain ⟨l,_,left⟩ := present.mp a
    obtain ⟨r',_,right⟩ := present.mp b
    exact mem_irrefl _ (increase w.1 c.1 o l r' left right p)
  intro L u
  have v := (present.mp u).1
  exact ⟨ordinary v.toIsMeasure.toUltra,v.tails⟩

#print axioms normal_regular
#print axioms restoration_of_transport
end
end UniversalDet.MitchellChoice
