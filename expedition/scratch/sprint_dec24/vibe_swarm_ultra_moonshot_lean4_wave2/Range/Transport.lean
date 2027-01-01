-- uncompiled_source
-- Simultaneously lift the entries of every table of height at most n.
import Mathlib
import OAI.CategoryTheory.Globular.CutoffExpansion
import Range.Path

namespace OAI.Grothendieck.GlobularTheory.Model

universe v

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : GlobularTheory.{v}} {Y Z : C.Model}

def JoinedOn (n : ℕ) (A B : Y ⟶ Z) (S : Shape)
    (x : Y.presheaf.obj (op (⟨S⟩ : C.Obj))) : Prop :=
  ∀ f : Shape.globe n ⟶ S,
    Z.underlying.Joined n ((underlyingMap A).app n (Y.eval (C.base f) x))
      ((underlyingMap B).app n (Y.eval (C.base f) x))

theorem JoinedOn.restrict {n : ℕ} {A B : Y ⟶ Z} {S T : Shape}
    (u : S ⟶ T) {x : Y.presheaf.obj (op (⟨T⟩ : C.Obj))} (hx : JoinedOn n A B T x) :
    JoinedOn n A B S (Y.eval (C.base u) x) := by
  intro f
  have h := hx (f ≫ u)
  rw [C.base_comp, eval_comp] at h
  exact h

private theorem paired_tuple (n : ℕ) (A B : Y ⟶ Z)
    (low : ∀ k, k < n → (underlyingMap A).app k = (underlyingMap B).app k)
    (P : C.Model) (p r : P ⟶ Z)
    (hp : ∀ k, k < n → Function.Bijective ((underlyingMap p).app k))
    (he : ∀ k, k < n → (underlyingMap p).app k = (underlyingMap r).app k)
    (hj : ∀ x y : Z.underlying.Cell n, Z.underlying.Joined n x y ↔
      ∃ t, (underlyingMap p).app n t = x ∧ (underlyingMap r).app n t = y)
    (S : Shape) (hh : S.height ≤ n) (x : Y.presheaf.obj (op (⟨S⟩ : C.Obj)))
    (hx : JoinedOn n A B S x) :
    ∃ z : P.presheaf.obj (op (⟨S⟩ : C.Obj)),
      p.app (op ⟨S⟩) z = A.app (op ⟨S⟩) x ∧ r.app (op ⟨S⟩) z = B.app (op ⟨S⟩) x := by
  have single (k : ℕ) (hk : k ≤ n) (a : Y.underlying.Cell k)
      (ha : JoinedOn n A B (Shape.globe k) a) :
      ∃ t, (underlyingMap p).app k t = (underlyingMap A).app k a ∧
        (underlyingMap r).app k t = (underlyingMap B).app k a := by
    rcases lt_or_eq_of_le hk with h | h
    · obtain ⟨t, ht⟩ := (hp k h).surjective ((underlyingMap A).app k a)
      exact ⟨t, ht, by rw [← he k h, ← low k h, ht]⟩
    · subst k
      apply (hj _ _).mp
      have e := ha (𝟙 _)
      rw [C.base_id, eval_id] at e
      exact e
  rcases S with ⟨l, T⟩
  induction T with
  | globe k => exact single k hh x hx
  | @attach l T d h hl hr ih =>
    let S : Shape := ⟨l, T⟩
    let L := S.inl d h hl hr
    let R := S.inr d h hl hr
    change max T.height h ≤ n at hh
    have ht := (max_le_iff.mp hh).1
    have hk := (max_le_iff.mp hh).2
    have hd : d < n := lt_of_lt_of_le hr hk
    obtain ⟨a, ha, ha'⟩ := ih ht (Y.eval (C.base L) x) (JoinedOn.restrict L hx)
    obtain ⟨b, hb, hb'⟩ := single h hk (Y.eval (C.base R) x) (JoinedOn.restrict R hx)
    change p.app (op ⟨Shape.globe h⟩) b = A.app (op ⟨Shape.globe h⟩) (Y.eval (C.base R) x) at hb
    change r.app (op ⟨Shape.globe h⟩) b = B.app (op ⟨Shape.globe h⟩) (Y.eval (C.base R) x) at hb'
    have w : P.eval (C.base (S.seam hl)) a = P.eval (C.base (Shape.face hr false)) b := by
      apply (hp d hd).injective
      change p.app (op ⟨Shape.globe d⟩) _ = p.app (op ⟨Shape.globe d⟩) _
      rw [map_eval, map_eval, ha, hb, ← map_eval A, ← map_eval A,
        ← eval_comp, ← eval_comp, ← C.base_comp, ← C.base_comp]
      exact congrArg (fun f : Shape.globe d ⟶ S.attach d h hl hr =>
        A.app (op ⟨Shape.globe d⟩) (Y.eval (C.base f) x)) (Shape.seam_inl S d h hl hr)
    refine ⟨P.sumTuple S d h hl hr a b w, ?_, ?_⟩
    · apply Z.sumTuple_ext S d h hl hr
      · rw [← map_eval, ← map_eval, sumTuple_left]
        exact ha
      · rw [← map_eval, ← map_eval, sumTuple_right]
        exact hb
    · apply Z.sumTuple_ext S d h hl hr
      · rw [← map_eval, ← map_eval, sumTuple_left]
        exact ha'
      · rw [← map_eval, ← map_eval, sumTuple_right]
        exact hb'

theorem JoinedOn.evaluate (hC : C.IsCoherator) (n : ℕ) (D : CutoffModels C (n+1))
    (A B : Y ⟶ D.obj)
    (low : ∀ k, k < n → (underlyingMap A).app k = (underlyingMap B).app k)
    (S : Shape) (hh : S.height ≤ n) (x : Y.presheaf.obj (op (⟨S⟩ : C.Obj)))
    (hx : JoinedOn n A B S x) (u : C.Hom (Shape.globe n) S) :
    D.obj.underlying.Joined n ((underlyingMap A).app n (Y.eval u x))
      ((underlyingMap B).app n (Y.eval u x)) := by
  obtain ⟨P, p, r, hp, he, hj⟩ := comparison_path hC n D
  obtain ⟨z, hz, hz'⟩ := paired_tuple n A B low P p r hp he hj S hh x hx
  apply (hj _ _).mpr
  exact ⟨P.eval u z,
    (map_eval p u z).trans ((congrArg (D.obj.eval u) hz).trans (map_eval A u x).symm),
    (map_eval r u z).trans ((congrArg (D.obj.eval u) hz').trans (map_eval B u x).symm)⟩

end OAI.Grothendieck.GlobularTheory.Model
