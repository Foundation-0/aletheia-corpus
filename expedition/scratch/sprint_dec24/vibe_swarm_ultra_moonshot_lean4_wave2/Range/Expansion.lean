-- uncompiled_source
-- The input model in this file has no cellularity assumption.
import Mathlib
import OAI.CategoryTheory.Globular.CutoffExpansion
import Range.Closure
import Range.Submodel
import Range.Shape
import Range.Transport

namespace OAI.Grothendieck.GlobularTheory.Model

universe v

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : GlobularTheory.{v}} {X Y : C.Model}

private theorem joined_on_step (hC : C.IsCoherator) (n : ℕ) (D : CutoffModels C (n+1))
    (A B : Y ⟶ D.obj)
    (low : ∀ k, k < n → (underlyingMap A).app k = (underlyingMap B).app k)
    (k : ℕ) (T : Shape) (ht : T.height ≤ k+1) (u : C.Hom (Shape.globe (k+1)) T)
    (x : Y.presheaf.obj (op (⟨T⟩ : C.Obj))) (hx : JoinedOn n A B T x)
    (hs : JoinedOn n A B (Shape.globe k) (Y.eval (C.base (Shape.source k)) (Y.eval u x)))
    (hr : JoinedOn n A B (Shape.globe k) (Y.eval (C.base (Shape.target k)) (Y.eval u x))) :
    JoinedOn n A B (Shape.globe (k+1)) (Y.eval u x) := by
  intro f
  by_cases he : n = k+1
  · subst n
    rw [Shape.cell_self f, C.base_id, eval_id]
    exact JoinedOn.evaluate hC (k+1) D A B low T ht x hx u
  · obtain ⟨g, hg | hg⟩ := Shape.cell_step he f
    · rw [hg, C.base_comp, eval_comp]
      exact hs g
    · rw [hg, C.base_comp, eval_comp]
      exact hr g

/-- Maps agreeing on X agree up to joining on the attaching dimension.
This assertion includes components when the attaching dimension is zero. -/
theorem pushout_joined_at_attachment (hC : C.IsCoherator) (n : ℕ)
    (a : disk C n ⟶ X) (i : X ⟶ Y) (b : disk C (n+1) ⟶ Y)
    (sq : IsPushout a (J C n) i b) (D : CutoffModels C (n+1)) (A B : Y ⟶ D.obj)
    (equal : i ≫ A = i ≫ B) (y : Y.underlying.Cell n) :
    D.obj.underlying.Joined n ((underlyingMap A).app n y) ((underlyingMap B).app n y) := by
  have old (k : ℕ) (z : X.underlying.Cell k) :
      (underlyingMap A).app k ((underlyingMap i).app k z) =
        (underlyingMap B).app k ((underlyingMap i).app k z) :=
    congrArg (fun f : X ⟶ D.obj => (underlyingMap f).app k z) equal
  have low (k : ℕ) (hk : k < n) : (underlyingMap A).app k = (underlyingMap B).app k := by
    funext x
    obtain ⟨z, rfl⟩ := (elementary_pushout_low_bijective hC n a i b sq k hk).surjective x
    exact old k z
  have glue (S : Shape) (d h : ℕ) (hl : d < S.1) (hr : d < h)
      (x : Y.presheaf.obj (op (⟨S.attach d h hl hr⟩ : C.Obj)))
      (hL : JoinedOn n A B S (Y.eval (C.base (S.inl d h hl hr)) x))
      (hR : JoinedOn n A B (Shape.globe h) (Y.eval (C.base (S.inr d h hl hr)) x)) :
      JoinedOn n A B (S.attach d h hl hr) x := by
    intro f
    obtain ⟨g, hg⟩ | ⟨g, hg⟩ := Shape.cell_cover S d h hl hr f
    · rw [hg, C.base_comp, eval_comp]
      exact hL g
    · rw [hg, C.base_comp, eval_comp]
      exact hR g
  have closed : ∀ {S T : Shape} (u : C.Hom S T) x,
      JoinedOn n A B T x → JoinedOn n A B S (Y.eval u x) :=
    predicate_closed hC (Y := Y) (JoinedOn n A B)
      (fun u _ hx => JoinedOn.restrict u hx) glue (joined_on_step hC n D A B low)
  have hi (S : Shape) (x : X.presheaf.obj (op (⟨S⟩ : C.Obj))) :
      JoinedOn n A B S (i.app (op ⟨S⟩) x) := by
    intro f
    rw [← map_eval i]
    have h := old n (X.eval (C.base f) x)
    change (underlyingMap A).app n (i.app (op ⟨Shape.globe n⟩) _) =
      (underlyingMap B).app n (i.app (op ⟨Shape.globe n⟩) _) at h
    rw [h]
    exact D.obj.joined_refl hC _ _
  let z := cellEquiv Y (n+1) b
  let s := Y.underlying.source n z
  let t := Y.underlying.target n z
  have es : (underlyingMap A).app n s = (underlyingMap B).app n s := by
    have e : s = (underlyingMap i).app n (cellEquiv X n a) :=
      (cellEquiv_J n b).symm.trans
        ((congrArg (cellEquiv Y n) sq.w.symm).trans (cellEquiv_comp n a i))
    rw [e]
    exact old n _
  have hb : JoinedOn n A B (Shape.globe (n+1)) z := by
    intro f
    obtain ⟨g, hg | hg⟩ := Shape.cell_step (Nat.ne_of_lt (Nat.lt_succ_self n)) f
    · rw [hg, Shape.cell_self g, Category.id_comp]
      change D.obj.underlying.Joined n ((underlyingMap A).app n s) ((underlyingMap B).app n s)
      rw [es]
      exact D.obj.joined_refl hC n _
    · rw [hg, Shape.cell_self g, Category.id_comp]
      have edge : Y.underlying.Joined n s t := ⟨z, rfl, rfl⟩
      have h₀ := (underlyingMap A).map_joined edge
      have h₁ := (underlyingMap B).map_joined edge
      rw [es] at h₀
      exact D.obj.joined_trans hC (D.obj.joined_symm hC h₀) h₁
  have result := pushout_predicate n a i b sq (JoinedOn n A B) closed glue hi hb
    (Shape.globe n) y (𝟙 _)
  rw [C.base_id, eval_id] at result
  exact result

/-- The retraction followed by inclusion is joined to the identity through n. -/
theorem expansion_joined_le (hC : C.IsCoherator) (n : ℕ)
    (a : disk C n ⟶ X) (i : X ⟶ Y) (b : disk C (n+1) ⟶ Y)
    (sq : IsPushout a (J C n) i b) (r : Y ⟶ X) (hr : i ≫ r = 𝟙 X)
    (k : ℕ) (hk : k ≤ n) (z : Y.underlying.Cell k) :
    Y.underlying.Joined k ((underlyingMap i).app k ((underlyingMap r).app k z)) z := by
  rcases lt_or_eq_of_le hk with h | h
  · obtain ⟨w, rfl⟩ := (elementary_pushout_low_bijective hC n a i b sq k h).surjective z
    have hw : (underlyingMap r).app k ((underlyingMap i).app k w) = w :=
      congrArg (fun f : X ⟶ X => (underlyingMap f).app k w) hr
    rw [hw]
    exact Y.joined_refl hC _ _
  · subst k
    let D := (cutoffFunctor hC (n+1)).obj Y
    let η : Y ⟶ D.obj := cutoffUnit hC (n+1) Y
    have equal : i ≫ r ≫ i ≫ η = i ≫ η := by rw [← Category.assoc, hr, Category.id_comp]
    obtain ⟨c, hs, ht⟩ :=
      pushout_joined_at_attachment hC n a i b sq D (r ≫ i ≫ η) η equal z
    obtain ⟨w, hw⟩ := (cutoffUnit_low_bijective hC (n+1) Y (n+1) le_rfl).surjective c
    have inj : Function.Injective ((underlyingMap η).app n) :=
      (cutoffUnit_low_bijective hC (n+1) Y n (Nat.le_succ n)).injective
    refine ⟨w, inj ?_, inj ?_⟩
    · exact ((underlyingMap η).source_app n w).trans
        ((congrArg (D.obj.underlying.source n) hw).trans hs)
    · exact ((underlyingMap η).target_app n w).trans
        ((congrArg (D.obj.underlying.target n) hw).trans ht)

end OAI.Grothendieck.GlobularTheory.Model
