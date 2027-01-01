import Intrinsic.Trace

/-! Reflect all tests in the prepared hull by naming complements. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Forcing Companion
open TA.Tuples
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}


theorem trace_complements (m : ModelsZF D) (hi : I ∈ D) :
    Prepare D (fun _ M => ∀ E ∈ M, E ∈ powers D I → I \ E ∈ M) := by
  have p : Definable (α := Fin 0) (fun _ _ E x => x ∉ E) := by intro β g E x; firstOrder
  apply (Prepare.sets m (m.power _ hi) hi (@p) (v := Fin.elim0) (fun i => Fin.elim0 i)).refine_of
  intro _ _ _ M _ _ h E he e
  have eq : I \ E = I.sep (fun x => x ∉ E) := by ext x; rw [mem_sdiff,mem_sep]
  rw [eq]
  exact h E e he

theorem trace_decisions (u : IsMeasure D I U)
    (com : ∀ E ∈ M, E ∈ powers D I → I \ E ∈ M)
    (p : Covers U M a) :
    ∀ E ∈ M, E ∈ powers D I → (E ∈ U ↔ a ∈ E) := by
  intro E he e
  exact ⟨p E he,fun hit => (u.decides E e).resolve_right
    (fun k => (mem_sdiff.mp (p _ (com _ he e) k)).2 hit)⟩

theorem first_decisions (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (hy : Y ∈ D) (ne : Y.Nonempty)
    (u : IsMeasure D (prod I (CountableIn D Y)) H)
    (snd : Second D I (CountableIn D Y) H (quasi D Y))
    (diag : JointDiag D I (CountableIn D Y) H Y) :
    Prepare D (fun _ M => ∃ a ∈ I, ∀ E ∈ M, E ∈ powers D (prod I (CountableIn D Y)) →
      (E ∈ H ↔ pair a (M ∩ Y) ∈ E)) := by
  apply (Prepare.both m dc (first_play m dc ta hi hy ne u snd diag)
    (trace_complements m (Boundary.dom u))).refine_of
  rintro _ _ _ _ _ _ ⟨⟨a,k,p⟩,com⟩
  exact ⟨a,k,trace_decisions u com p⟩

end
end UniversalDet.Intrinsic
