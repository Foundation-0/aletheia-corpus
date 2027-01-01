import Expanded.Existence.Cuts
import Expanded.Existence.RankTest

/-!
The Mitchell relation of the paper agrees in ZFC with membership in
the transitive collapse of the ultrapower. Even if the ambient universe
has further descending sequences, the point representing a candidate
measure must be in the externally well-founded part.
-/
namespace UniversalDet.Expanded.Collapse
noncomputable section
open ZFSet TA Boundary
variable {W I U V A f g K L : Z}

def point (m : ModelsZF W) (v : OrdNormal W I V) (r : Rep W I K f) : Point v :=
  read m v ⟨f,r.graph⟩

theorem represented (m : ModelsZF W) (v : OrdNormal W I V) (p : Point v) :
    ∃ K f, ∃ r : Rep W I K f, p = point m v r := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective p
  have u := v.toIsMeasure
  have hi := dom u
  have r : Rep W I (im I a.val) (graphOn I a.val) :=
    ⟨im_mem m hi a.code,a.graph m hi,graph_fn (fun _ h => im_iff.mpr ⟨_,h,rfl⟩)⟩
  exact ⟨_,_,r,((point_eq v _ a).mpr (AE.of_all u (fun _ h => ev_graph h))).symm⟩

theorem belongs (m : ModelsZF W) (v : OrdNormal W I V)
    (r : Rep W I K f) (s : Rep W I L g) :
    Belongs V f g ↔ below v (point m v r) (point m v s) := by
  change Belongs V f g ↔ AE V (fun i => ev f i ∈ ev g i)
  constructor
  · rintro ⟨T,t,h⟩
    refine ⟨_,t,fun i k => ?_⟩
    have hi := (v.toIsMeasure.parts t).2 k
    exact h _ k _ (entry r.fn hi) _ (entry s.fn hi)
  rintro ⟨T,t,h⟩
  refine ⟨_,t,fun i k x a y b => ?_⟩
  have z : ev f i ∈ ev g i := h i k
  rwa [ev_eq (isFunc_iff.mp r.fn).2.1 a,ev_eq (isFunc_iff.mp s.fn).2.1 b] at z

theorem cut_class (m : ModelsZF W) (v : OrdNormal W I V)
    (r : Rep W I K f) (a : A ∈ powers W I) :
    CutClass V f A ↔ point m v r = cut m v a := by
  unfold point read cut
  rw [point_eq]
  change CutClass V f A ↔ AE V (fun i => ev f i = A ∩ i)
  constructor
  · rintro ⟨T,t,h⟩
    exact ⟨_,t,fun i k => h _ k _ (entry r.fn ((v.toIsMeasure.parts t).2 k))⟩
  rintro ⟨T,t,h⟩
  refine ⟨_,t,fun i k x a => ?_⟩
  exact (ev_eq (isFunc_iff.mp r.fn).2.1 a).symm.trans (h _ k)

/-- A point witnessing the uncollapsed definition really does collapse
to U, without needing choice. -/
theorem witness (m : ModelsZF W) (o : I.IsOrdinal) (u : IsMeasure W I U)
    (v : OrdNormal W I V) (h : Mitchell W I U V) :
    ∃ p, Value v p U := by
  obtain ⟨L,g,s,t⟩ := h
  refine ⟨point m v s,?_⟩
  rw [Value]
  constructor
  · intro q e
    obtain ⟨K,f,r,rfl⟩ := represented m v q
    obtain ⟨A,a,c⟩ := (t K f r).mp ((belongs m v r s).mpr e)
    exact ⟨_,a,((cut_class m v r (u.onAlgebra a)).mp c).symm ▸ cut_value m o v (u.onAlgebra a)⟩
  intro A a
  obtain ⟨f,r,c⟩ := TA.cuts m (dom u) (u.onAlgebra a) v.toIsMeasure
  exact ⟨point m v r,(belongs m v r s).mp ((t _ _ r).mpr ⟨_,a,c⟩),
    ((cut_class m v r (u.onAlgebra a)).mp c).symm ▸ cut_value m o v (u.onAlgebra a)⟩

theorem mitchell_iff (w : ModelsZFC W) (o : I.IsOrdinal) (u : IsMeasure W I U)
    (v : OrdNormal W I V) :
    Mitchell W I U V ↔ ∃ p : Part v, collapse v p = U := by
  constructor
  · intro k
    obtain ⟨p,t⟩ := witness w.1 o u v k
    exact ⟨⟨p,_,t⟩,unique v (value_of v ⟨p,_,t⟩) t⟩
  rintro ⟨p,h⟩
  have t : Value v p.val U := h ▸ value_of v p
  rw [Value] at t
  obtain ⟨L,g,s,e⟩ := represented w.1 v p.val
  refine ⟨L,g,s,fun K f r => ?_⟩
  rw [belongs w.1 v r s,← e]
  constructor
  · intro b
    obtain ⟨A,a,c⟩ := t.1 _ b
    exact ⟨A,a,(cut_class w.1 v r (u.onAlgebra a)).mpr
      (injective w v c (cut_value w.1 o v (u.onAlgebra a)))⟩
  rintro ⟨A,a,c⟩
  obtain ⟨q,b,z⟩ := t.2 _ a
  rw [(cut_class w.1 v r (u.onAlgebra a)).mp c,← injective w v z (cut_value w.1 o v (u.onAlgebra a))]
  exact b

theorem rank_test (w : ModelsZFC W) (o : I.IsOrdinal) (u : IsMeasure W I U)
    (v : OrdNormal W I V) :
    (∃ p : Part v, collapse v p = U) ↔ ∃ R, RankTest.Reduction W I U V R :=
  (mitchell_iff w o u v).symm.trans (RankTest.criterion w.1 (dom u) o u v)

end
end UniversalDet.Expanded.Collapse
