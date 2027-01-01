import Cutoffs.Quotient
import Intrinsic.Hit

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

namespace Normalize

theorem least (m : ModelsZF D) (dc : DC D) (u : IsMeasure D I U)
    (np : ∀ x ∈ I, ({x} : Z) ∉ U) :
    ∃ F ∈ maps D I, ¬ ConstantOn U (ev F) ∧
      ∀ G ∈ maps D I, (AE U fun i => ev G i ∈ ev F i) → ConstantOn U (ev G) := by
  have a : graphOn I id ∈ maps D I := mapping.mpr ⟨graph_mem m (dom u) (Tm.var ()),
    graph_fn fun _ e => e⟩
  have n : ¬ ConstantOn U (ev (graphOn I id)) := by
    rintro ⟨x,t⟩
    have e : AE U fun i => i = x := t.mono u fun _ h => by rw [ev_graph h]; exact id
    obtain ⟨i,k,rfl⟩ := e.get u
    exact np _ k ((e.mono u fun _ _ l => mem_singleton.mpr l).to_mem u
      (mem_powers.mpr ⟨m.sing (m.trans _ (dom u) k),fun _ g => (mem_singleton.mp g).symm ▸ k⟩))
  obtain ⟨F,b,c,t⟩ := minimal m dc u (fun f => ¬ ConstantOn U (ev f)) ⟨_,a,n⟩
  exact ⟨_,b,c,fun G d h => Classical.byContradiction fun w => t G d w h⟩

theorem high (m : ModelsZF D) (o : I.IsOrdinal) (u : IsMeasure D I U)
    (complete : CompleteBelow D I U) (f : F ∈ maps D I) (n : ¬ ConstantOn U (ev F))
    (h : x ∈ I) : AE U fun i => x ∈ ev F i := by
  have hi := dom u
  obtain ⟨hf,fn⟩ := mapping.mp f
  let T (y : Z) := I.sep fun i => ¬ ev F i = y
  have fails (y : Z) (a : y ∈ I) : T y ∈ U := by
    have hy := m.trans _ hi a
    exact (AE.other (p := fun i => ev F i = y) (fun l => n ⟨_,l⟩) m u (by model)).closed m u
      (by model)
  have hx := m.trans _ hi h
  obtain ⟨S,b,k⟩ := complete x h _ (graph_mem m hx (q := T) (by unfold T; model))
    (graph_fn fun _ t => fails _ (o.mem_trans t h))
  refine ⟨_,u.inter _ b _ (fails _ h),fun i a => ?_⟩
  obtain ⟨c,d⟩ := mem_inter.mp a
  rcases (o.mem h).mem_trichotomous (o.mem (value fn ((u.parts b).2 c))) with z|z|z
  · exact z
  · exact ((mem_sep.mp d).2 z.symm).elim
  exact ((mem_sep.mp (k _ z _ (pair_graphOn.mpr ⟨z,rfl⟩) c)).2 rfl).elim

theorem normalized (m : ModelsZF D) (dc : DC D) (o : I.IsOrdinal)
    (u : IsMeasure D I U) (np : ∀ x ∈ I, ({x} : Z) ∉ U) (complete : CompleteBelow D I U) :
    ∃ F ∈ maps D I, ¬ ConstantOn U (ev F) ∧
      (∀ G ∈ maps D I, (AE U fun i => ev G i ∈ ev F i) → ConstantOn U (ev G)) ∧
      let L := push D I U (ev F)
      IsMeasure D I L ∧ Intrinsic.Witness D I L I (graphOn I id) := by
  obtain ⟨F,f,n,min⟩ := least m dc u np
  obtain ⟨hf,fn⟩ := mapping.mp f
  let L := push D I U (ev F)
  have hi := dom u
  have p : Fn D (ev F) := by model
  have onI : AE U fun i => ev F i ∈ I := .of_all u fun _ t => value fn t
  have l := push_measure m u hi p onI
  refine ⟨_,f,n,min,l,Intrinsic.makeWitness m l (f := id) (Tm.var ())
    (fun _ t => o.subset_of_mem t) ?_ ?_⟩
  · intro x a
    have hx := m.trans _ hi a
    exact (push_event m u hi p onI (p := fun i => x ∈ i) (by model)).mpr (high m o u complete f n a)
  intro A ha _ sub big
  have ne : AE U fun i => ∃ y ∈ ev A (ev F i), y = y :=
    (push_event m u hi p onI (p := fun i => ∃ y ∈ ev A i, y = y) (by model)).mp
      (big.mono l fun _ _ ⟨y,t⟩ => ⟨_,t,rfl⟩)
  obtain ⟨r,b⟩ := u.domain
  have hr := m.trans _ hi b
  classical
  let g (i : Z) := if ∃ y ∈ ev A (ev F i), y = y then firstIn (ev A (ev F i)) else r
  have hg : Fn D g := by unfold g firstIn; model
  have hit (i : Z) (a : i ∈ I) (k : ∃ y ∈ ev A (ev F i), y = y) :
      g i ∈ ev A (ev F i) := by
    unfold g
    rw [ite_eq_left k]
    exact (first (o.mem (value fn a)) (sub _ (value fn a)) (by obtain ⟨_,e,_⟩ := k; exact ⟨_,e⟩)).1
  have gm : graphOn I g ∈ maps D I := by
    refine mapping.mpr ⟨graph_mem m hi hg,graph_fn ?_⟩
    intro i a
    by_cases k : ∃ y ∈ ev A (ev F i), y = y
    · exact o.mem_trans (sub _ (value fn a) (hit i a k)) (value fn a)
    · unfold g; rw [ite_eq_right k]; exact b
  obtain ⟨x,c⟩ := min _ gm (ne.mono u fun i a k => by
    rw [ev_graph a]; exact sub _ (value fn a) (hit i a k))
  have inc : AE U fun i => x ∈ ev A (ev F i) :=
    (c.and u ne).mono u fun i a d => by rw [← d.1,ev_graph a]; exact hit _ a d.2
  obtain ⟨i,a,t⟩ := inc.get u
  have hx := o.mem_trans (sub _ (value fn a) t) (value fn a)
  have hxd := m.trans _ hi hx
  exact ⟨x,hx,(push_event m u hi p onI (p := fun i => x ∈ ev A i) (by model)).mpr inc⟩

end Normalize

end
end UniversalDet.Cutoffs
