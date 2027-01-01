import UniversalDet.LimitBasis

/-!
# First-order stage laws for a recursive presentation

In addition to the set parameter z of the recursion, a law may
mention a finite tuple of parameters. Its four extra free variables
are z, the stage ordinal, the graph of all earlier outputs and the
current output. These are the actual history and output, independently
of any validity property proved about them.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Recurrence
variable {E I z : Z} {r : Recurrence.Rule} {α : Type}

abbrev StageVars (α : Type) := Option (Option (Option (Option α)))

def env (z I H y : Z) (v : α → Z) : StageVars α → Z :=
  bindVar z (bindVar I (bindVar H (bindVar y v)))

def rowEnv (r : Recurrence.Rule) (D z I : Z) (v : α → Z) : StageVars α → Z :=
  env z I (graphOn I (process r D z)) (process r D z I) v

theorem rowEnv_in {D : Z} (code : Code r) (m : ModelsZF D)
    (hz : z ∈ D) (hi : I ∈ D) (o : I.IsOrdinal) {v : α → Z} (hv : InModel D v) :
    InModel D (rowEnv r D z I v) :=
  in_bind hz (in_bind hi (in_bind (graph code m hz o hi).1
    (in_bind (process_spec code m hz o hi).1 hv)))

theorem rowEnv_map {D : Z} {π : Z → Z} (code : Code r)
    (m : ModelsZF D) (n : ModelsZF E) (e : Map D E π)
    (hz : z ∈ D) (hi : I ∈ D) (o : I.IsOrdinal) (v : α → Z) :
    π ∘ rowEnv r D z I v = rowEnv r E (π z) (π I) (π ∘ v) := by
  funext k
  rcases k with _|_|_|_|k
  · rfl
  · rfl
  · exact history_map code m n e hz hi o
  · exact process_map code m n e.elem hz o hi ((e.ordinal hi).mp o)
  · rfl

theorem Basis.stage [Fintype α] {P : Z → (StageVars α → Z) → Prop}
    (b : Basis E) (code : Code r) (test : Expressible P)
    (law : ∀ D, Basis D → (D : Set Z).Countable → ∀ z ∈ D, ∀ I ∈ D, I.IsOrdinal →
      ∀ v, InModel D v → P D (rowEnv r D z I v))
    (hz : z ∈ E) (hi : I ∈ E) (o : I.IsOrdinal) {v : α → Z} (hv : InModel E v) :
    P E (rowEnv r E z I v) := by
  obtain ⟨D,π,w,m,d,hw,eq⟩ := b.params (in_bind hz (in_bind hi hv))
  let a := w none
  let i := w (some none)
  let u (k : α) := w (some (some k))
  have ha : a ∈ D := hw none
  have ii : i ∈ D := hw (some none)
  have hu : InModel D u := fun k => hw (some (some k))
  have ea : π a = z := congrFun eq none
  have ei : π i = I := congrFun eq (some none)
  have eu : π ∘ u = v := funext fun k => congrFun eq (some (some k))
  have ho := (m.ordinal ii).mpr (ei.symm ▸ o)
  have h := (m.finite test (rowEnv_in code d.model ha ii ho hu)).mp
    (law D d m.count a ha i ii ho u hu)
  rwa [rowEnv_map code d.model b.model m ha ii ho,ea,ei,eu] at h

theorem Basis.rule (b : Basis E) (code : Code r) {P : Recurrence.Rule}
    (test : Code P) (law : ∀ D, Basis D → (D : Set Z).Countable → ∀ z ∈ D, ∀ I ∈ D,
      I.IsOrdinal → P D z I (graphOn I (process r D z)) (process r D z I))
    (hz : z ∈ E) (hi : I ∈ E) (o : I.IsOrdinal) :
    P E z I (graphOn I (process r E z)) (process r E z I) :=
  b.stage (α := Empty) code (test none (some none) (some (some none)) (some (some (some none))))
    (fun D a c y hy j hj h _ _ => law D a c y hy j hj h) hz hi o
      (v := Empty.elim) (fun i => i.elim)

theorem Basis.empty_rule (b : Basis E) (code : Code r) {P : Recurrence.Rule}
    (test : Code P) (law : ∀ D, Basis D → (D : Set Z).Countable → ∀ I ∈ D,
      I.IsOrdinal → P D ∅ I (graphOn I (process r D ∅)) (process r D ∅ I))
    (hi : I ∈ E) (o : I.IsOrdinal) :
    P E ∅ I (graphOn I (process r E ∅)) (process r E ∅ I) := by
  let Q : Recurrence.Rule := fun D z i H y => (∀ x ∈ z, ¬ x = x) → P D z i H y
  have q : Code Q := by
    intro β z i f y
    unfold Q
    apply Expressible.impl
    · firstOrder
    · apply test
  apply b.rule code q _ b.model.empty hi o (fun _ hx => (notMem_empty _ hx).elim)
  intro D d cnt a _ j hj oj k
  have eq : a = ∅ := by
    ext x
    exact iff_of_false (fun hx => k _ hx rfl) (notMem_empty _)
  subst a
  exact law D d cnt j hj oj

end
end UniversalDet.Limit
