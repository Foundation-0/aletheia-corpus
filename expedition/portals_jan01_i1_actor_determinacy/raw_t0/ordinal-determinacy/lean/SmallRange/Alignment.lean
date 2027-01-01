import SmallRange.Value

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

namespace Test

def Issue (M K x : Z) := ∃ I ∈ M, ∃ U ∈ M, Law M I U ∧ ∃ o ∈ M, Empty o ∧
  (∃ d ∈ M, Value M I K U K d ∧ Value M I o U K d) ∧
  ∃ b ∈ M, ∃ c ∈ M, Value M I K U x b ∧ Value M I o U x c ∧ ¬b = c

theorem issue_code (k x : ι) : Expressible fun M v => Issue M (v k) (v x) := by
  unfold Issue
  iterate 2 apply Expressible.bound
  apply Expressible.conj (law_code _ _)
  apply Expressible.bound
  apply Expressible.conj
  · unfold Empty; firstOrder
  apply Expressible.conj
  · apply Expressible.bound
    exact (value_code _ _ _ _ _).conj (value_code _ _ _ _ _)
  iterate 2 apply Expressible.bound
  apply Expressible.conj (value_code _ _ _ _ _)
  apply Expressible.conj (value_code _ _ _ _ _)
  firstOrder

def First (M K x : Z) := Listing.OrdinalTest x ∧ Issue M K x ∧ ∀ y ∈ x, ¬Issue M K y

theorem first_code (k x : ι) : Expressible fun M v => First M (v k) (v x) := by
  unfold First
  apply Expressible.conj
  · unfold Listing.OrdinalTest; firstOrder
  apply Expressible.conj (issue_code _ _)
  apply Expressible.boundedAll
  exact (issue_code _ _).neg

theorem First.unique (a : First M K x) (b : First M K y) : x = y := by
  rcases Arena.compare (Listing.ordinal_iff.mp a.1) (Listing.ordinal_iff.mp b.1) with e|e|e
  · exact (b.2.2 _ e a.2.1).elim
  · exact e
  exact (a.2.2 _ e b.2.1).elim

theorem move_first (w : Frame M I K U) (d : x ∈ M) (h : First M K x) :
    First w.target (w.up K) (w.up x) :=
  ((first_code (0 : Fin 2) 1).transfer w.elem w.model.trans w.trans ![K,x]
    (by intro j; fin_cases j; exact w.index; exact d)).mp h

theorem impossible (m : ModelsZFC M) (k : K ∈ M) (r : Regular M K) (a : A ∈ M)
    (s : A ⊆ K) (h : M = L M A) (d : x ∈ M) (f : First M K x) : False := by
  obtain ⟨I,i,U,t,l,o,_,q,⟨b,u,p,v⟩,z,w,y,g,e,j,ne⟩ := f.2.1
  obtain rfl := empty_iff.mp q
  let c : Frame M I K U := ⟨m,(law_iff m.1 i t).mp l,.inr r⟩
  have eq : c.up K = c.full.up K :=
    (c.decode k r.ordinal.isTransitive u p).symm.trans
      (c.full.decode k r.ordinal.isTransitive u v)
  have aeq : c.up A = c.full.up A := by
    rw [c.truncate r a s,eq]
    ext x
    rw [mem_inter]
    exact ⟨And.left,fun t => ⟨t,c.full.preserves_sub a k s t⟩⟩
  have old := c.full.elem.maps a
  have img : c.up A ∈ c.full.target := by rwa [aeq]
  have same := c.shared a h img
  rw [aeq,←c.full.built a h] at same
  have first := move_first c d f
  rw [same,eq] at first
  have second : First c.full.target (c.full.up K) (c.full.up x) :=
    ((first_code (0 : Fin 2) 1).transfer c.full.elem c.model.trans c.full.trans ![K,x]
      (by intro j; fin_cases j; exact k; exact d)).mp f
  have o := (Listing.ordinal_iff.mp f.1).isTransitive
  exact ne ((c.decode d o w e).trans ((first.unique second).trans (c.full.decode d o g j).symm))
end Test

theorem Frame.aligned (w : Frame M I K U) (r : Regular M K) (a : A ∈ M) (s : A ⊆ K)
    (h : M = L M A) (l : w.up K = w.full.up K) : w.Aligned := by
  intro α d
  by_contra e
  have m := w.model
  have o := (isOrdinal_toZFSet α).isTransitive
  have y : Test.Issue M K α.toZFSet := by
    refine ⟨I,w.dom,U,w.law.internal,(Test.law_iff m w.dom w.law.internal).mpr w.law,
      ∅,m.empty,Test.empty_iff.mpr rfl,?_,?_⟩
    · refine ⟨_,(mem_sep.mp (w.elem.maps w.index)).1,
        w.computed w.index r.ordinal.isTransitive,?_⟩
      rw [l]
      exact w.full.computed w.index r.ordinal.isTransitive
    exact ⟨_,(mem_sep.mp (w.elem.maps d)).1,_,(mem_sep.mp (w.full.elem.maps d)).1,
      w.computed d o,w.full.computed d o,e⟩
  obtain ⟨x,⟨t,p,b⟩,q⟩ := ZFSet.mem_wf.has_min
    {x | x ∈ M ∧ x.IsOrdinal ∧ Test.Issue M K x}
    ⟨_,d,isOrdinal_toZFSet _,y⟩
  exact Test.impossible w.zfc w.index r a s h t
    ⟨Listing.ordinal_iff.mpr p,b,fun _ j u => q _ ⟨m.trans _ t j,p.mem j,u⟩ j⟩

end
end VerificationMaster.SmallRange
