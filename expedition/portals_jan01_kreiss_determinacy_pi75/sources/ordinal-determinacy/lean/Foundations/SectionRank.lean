import Foundations.StretchAvoid

/-! The absence of a branch gives an internal certificate at the
root, with strict membership descent along every outgoing edge. -/
namespace UniversalDet.Foundations.Section
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Descriptive Search.Code.Foundation
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}

def Certificate (M B R p F : Z) :=
  (∃ a ∈ M, pair p a ∈ F) ∧ ∀ x ∈ B, ∀ a ∈ M, pair x a ∈ F →
    Search.Code.Listing.OrdinalTest a ∧ ∀ y ∈ B, pair x y ∈ R → Arena.Lower a F y

theorem certificate_code (b r p f : ι) :
    Expressible (fun D v => Certificate D (v b) (v r) (v p) (v f)) := by
  unfold Certificate Search.Code.Listing.OrdinalTest Arena.Lower
  firstOrder

theorem rank_or_play (m : ModelsZFC M) (b : B ∈ M) (h : R ∈ M) (i : p ∈ B) :
    (∃ F ∈ M, Certificate M B R p F) ∨
      ∃ f : Play (Letter B), playZ f ∈ M ∧ (f 0).val = p ∧
        ∀ n, pair (f n).val (f (n+1)).val ∈ R := by
  obtain ⟨F,j,g⟩ := Arena.graph m.1 b h m.1.empty m.1.empty
  change Arena.Ranks M B R ∅ ∅ F at g
  let W := Arena.region M B R ∅ ∅
  have k := Arena.region_mem m.1 b h m.1.empty m.1.empty
  by_cases a : p ∈ W
  · obtain ⟨_,_,e⟩ := g.bounded m.1 a
    refine .inl ⟨_,j,⟨_,((g _ _).mp e).2.1,e⟩,?_⟩
    intro x hx z hz l
    obtain ⟨o,t⟩ := g.valid m.1 x hx z hz l
    exact ⟨o,(t.resolve_left (notMem_empty _)).2 (notMem_empty _)⟩
  let S := B.sep fun x => x ∉ W
  have u : S ∈ M := by
    have c : Expressible (fun _ (v : Option (Fin 1) → Z) => v none ∉ v (some 0)) := by firstOrder
    exact c.sep m.1 b ![W] (by intro t; fin_cases t; exact k)
  have total : ∀ x ∈ S, ∃ y ∈ S, pair x y ∈ R := by
    intro x hx
    obtain ⟨hx,t⟩ := mem_sep.mp hx
    by_contra e
    apply t
    apply g.add m.1 b j hx
    refine .inr ⟨fun i => (notMem_empty _ i).elim,?_⟩
    intro _ y hy r
    apply g.bounded m.1
    exact Classical.byContradiction fun z => e ⟨_,mem_sep.mpr ⟨hy,z⟩,r⟩
  obtain ⟨f,w,e,c⟩ := dependent_choice m.1 m.2 u h total ⟨p,mem_sep.mpr ⟨i,a⟩⟩
  exact .inr ⟨fun n => ⟨(f n).val,(mem_sep.mp (f n).property).1⟩,w,congrArg Subtype.val e,c⟩

end
end UniversalDet.Foundations.Section
