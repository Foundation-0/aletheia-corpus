import VerificationMaster.ToSmall

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}


/-- Ternary intersection and a choice of side for every set determine
an ultrafilter. The two consistency tests below test diagonal and
ordinary intersections against every member. -/
def Test (V k L I U : Z) :=
  I ∈ U ∧
  (∀ A ∈ U, ∀ s ∈ A, s ∈ I) ∧
  (∀ A ∈ V, (∀ s ∈ A, s ∈ I) → A ∈ U ∨ ∃ B ∈ U, ∀ s ∈ B, s ∉ A) ∧
  (∀ A ∈ U, ∀ B ∈ U, ∀ C ∈ U, ∃ s ∈ A, s ∈ B ∧ s ∈ C) ∧
  (∀ x ∈ L, ∀ A ∈ U, ∃ s ∈ A, x ∈ s) ∧
  (∀ i ∈ k, ∀ f ∈ V, IsFunc i U f → ∀ A ∈ U, ∃ s ∈ A,
    ∀ x ∈ i, ∀ B ∈ U, pair x B ∈ f → s ∈ B) ∧
  (∀ f ∈ V, IsFunc L U f → ∀ A ∈ U, ∃ s ∈ A,
    ∀ x ∈ s, ∀ B ∈ U, pair x B ∈ f → s ∈ B)

set_option maxHeartbeats 1000000 in
theorem test_code : Expressible (fun V (v : Fin 4 → Z) => Test V (v 0) (v 1) (v 2) (v 3)) := by
  unfold Test
  firstOrder

variable {K L : Z}

theorem decided (h : Test M K L I U) (a : A ∈ M) (s : A ⊆ I)
    (yes : ∀ B ∈ U, ∃ i ∈ B, i ∈ A) : A ∈ U := by
  refine (h.2.2.1 _ a s).resolve_right ?_
  rintro ⟨B,b,q⟩
  obtain ⟨i,u,v⟩ := yes _ b
  exact q _ u v

theorem hit (m : ModelsZF M) (i : I ∈ M) (h : Test M K L I U) {q : Z → Prop}
    (code : Pred M q) (yes : ∀ B ∈ U, ∃ i ∈ B, q i) :
    Sieve.large I U q := by
  refine large_iff.mpr (decided h (Rel.sep m i code) sep_subset ?_)
  intro B b
  obtain ⟨z,a,t⟩ := yes _ b
  exact ⟨z,a,mem_sep.mpr ⟨h.2.1 B b z a,t⟩⟩

theorem ultra (m : ModelsZF M) (i : I ∈ M) (u : U ∈ M) (h : Test M K L I U) :
    Sieve.ultra (Sieve.inside M) I U := by
  have t := h.2.2.2.1
  refine ⟨i,u,h.1,?_,?_,?_,?_⟩
  · intro A a
    obtain ⟨s,b,_⟩ := t _ a _ a _ a
    exact ⟨h.2.1 A a,_,b⟩
  · intro A B a b
    have l := m.trans _ u a
    have r := m.trans _ u b
    exact hit m i h (by model) (fun _ c => t _ c _ a _ b)
  · intro A B a b r s
    apply decided h b s
    intro C c
    obtain ⟨z,k,l,_⟩ := t _ c _ a _ a
    exact ⟨z,k,r _ l⟩
  intro A a s
  have q : A ∈ M := a
  refine (h.2.2.1 _ a s).imp_right ?_
  rintro ⟨B,b,p⟩
  refine hit m i h (by model) ?_
  intro C c
  obtain ⟨z,k,l,_⟩ := t _ c _ b _ b
  exact ⟨z,k,p _ l⟩

end
end VerificationMaster.SC
