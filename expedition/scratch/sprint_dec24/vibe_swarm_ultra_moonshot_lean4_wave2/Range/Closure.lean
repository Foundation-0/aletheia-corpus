-- uncompiled_source
-- Adapted from openai/math, lean/OAI/CategoryTheory/Globular/Reflection.lean, Apache-2.0.
import Mathlib
import OAI.CategoryTheory.Globular.CutoffExpansion

namespace OAI.Grothendieck.GlobularTheory.Model

universe v

open CategoryTheory CategoryTheory.Limits Opposite

/-- A tuple predicate stable under restriction, gluing and admissible fillers
is stable under every operation of a coherator. The presentation used here
belongs to the theory, so the model need not be cellular. -/
theorem predicate_closed {C : GlobularTheory.{v}} (hC : C.IsCoherator) {Y : C.Model}
    (P : ∀ S : Shape, Y.presheaf.obj (op (⟨S⟩ : C.Obj)) → Prop)
    (base : ∀ {S T : Shape} (u : S ⟶ T) x, P T x → P S (Y.eval (C.base u) x))
    (glue : ∀ (S : Shape) (d h : ℕ) (hl : d < S.1) (hr : d < h) x,
      P S (Y.eval (C.base (S.inl d h hl hr)) x) →
      P (Shape.globe h) (Y.eval (C.base (S.inr d h hl hr)) x) →
      P (S.attach d h hl hr) x)
    (step : ∀ (k : ℕ) (T : Shape) (_ : T.height ≤ k + 1)
      (u : C.Hom (Shape.globe (k + 1)) T) x, P T x →
      P (Shape.globe k) (Y.eval (C.base (Shape.source k)) (Y.eval u x)) →
      P (Shape.globe k) (Y.eval (C.base (Shape.target k)) (Y.eval u x)) →
      P (Shape.globe (k + 1)) (Y.eval u x)) :
    ∀ {S T : Shape} (u : C.Hom S T) x, P T x → P S (Y.eval u x) := by
  let preserves : ∀ {S T : Shape}, C.Hom S T → Prop :=
    fun {S T} u => ∀ x, P T x → P S (Y.eval u x)
  let D : TheoryData.{v} :=
    { Hom S T := {u : C.Hom S T // preserves u}
      id S := ⟨C.id S, fun x hx => by rw [Y.eval_id]; exact hx⟩
      comp a b := ⟨C.comp a.1 b.1, fun x hx => by
        rw [Y.eval_comp]
        exact a.2 _ (b.2 x hx)⟩
      id_comp a := Subtype.ext (C.id_comp a.1)
      comp_id a := Subtype.ext (C.comp_id a.1)
      assoc a b c := Subtype.ext (C.assoc a.1 b.1 c.1)
      base u := ⟨C.base u, base u⟩
      base_id S := Subtype.ext (C.base_id S)
      base_comp a b := Subtype.ext (C.base_comp a b) }
  have sums : D.PreservesGlobularSums := by
    intro S d h hl hr
    apply IsPushout.mk'
    · apply Subtype.ext
      exact (C.sums S d h hl hr).w
    · intro T a b ha hb
      apply Subtype.ext
      apply (C.sums S d h hl hr).hom_ext (W := (⟨T.shape⟩ : C.Obj))
      · exact congrArg Subtype.val ha
      · exact congrArg Subtype.val hb
    · intro T a b hab
      let u : C.Hom (S.attach d h hl hr) T.shape :=
        (C.sums S d h hl hr).desc (W := (⟨T.shape⟩ : C.Obj)) a.1 b.1
          (congrArg Subtype.val hab)
      have hl' : C.comp (C.base (S.inl d h hl hr)) u = a.1 :=
        (C.sums S d h hl hr).inl_desc _ _ _
      have hr' : C.comp (C.base (S.inr d h hl hr)) u = b.1 :=
        (C.sums S d h hl hr).inr_desc _ _ _
      have hu : preserves u := by
        intro x hx
        apply glue S d h hl hr
        · rw [← Y.eval_comp, hl']
          exact a.2 x hx
        · rw [← Y.eval_comp, hr']
          exact b.2 x hx
      exact ⟨⟨u, hu⟩, Subtype.ext hl', Subtype.ext hr'⟩
  let E : GlobularTheory.{v} := { toTheoryData := D, sums := sums }
  let π : Morphism E C :=
    { map u := u.1
      map_id _ := rfl
      map_comp _ _ := rfl
      map_base _ := rfl }
  have hπ : LiftsFillers π := by
    intro p z hz
    have hs : C.comp (C.base (Shape.source p.n)) z = p.source.1 := hz.1
    have ht : C.comp (C.base (Shape.target p.n)) z = p.target.1 := hz.2
    have hz' : preserves z := by
      intro x hx
      apply step p.n p.arity p.height z x hx
      · rw [← Y.eval_comp, hs]
        exact p.source.2 x hx
      · rw [← Y.eval_comp, ht]
        exact p.target.2 x hx
    exact ⟨⟨z, hz'⟩, ⟨Subtype.ext hs, Subtype.ext ht⟩, rfl⟩
  obtain ⟨a, ha⟩ := hC.1.some.lift π hπ (Morphism.id C)
  intro S T u x hx
  have hu : (a.map u).1 = u := congrArg (fun f : Morphism C C => f.map u) ha
  rw [← hu]
  exact (a.map u).2 x hx

end OAI.Grothendieck.GlobularTheory.Model
