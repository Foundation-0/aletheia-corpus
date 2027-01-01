-- uncompiled_source
-- Geometric cells in a table, using the openai/math globular definitions.
import Mathlib
import OAI.CategoryTheory.Globular.CutoffExpansion

namespace OAI.Grothendieck.Shape

open CategoryTheory CategoryTheory.Limits Opposite

private theorem represent_globe {n k : ℕ} (f : globe n ⟶ globe k) :
    ∃ g : Globe.mk n ⟶ Globe.mk k, GlobularTheory.shapeGlobes.map g = f := by
  let F := uliftYoneda.{0} (C := Globe)
  let g : F.obj (Globe.mk n) ⟶ F.obj (Globe.mk k) := f
  exact ⟨F.preimage g, F.map_preimage g⟩

theorem cell_self {n : ℕ} (f : globe n ⟶ globe n) : f = 𝟙 _ := by
  obtain ⟨g, rfl⟩ := represent_globe f
  have hg : g = 𝟙 (Globe.mk n) := by
    change Globe.Face n n at g
    cases g with
    | id => rfl
    | face h _ => exact (Nat.lt_irrefl _ h).elim
  rw [hg]
  exact GlobularTheory.shapeGlobes.map_id _

private theorem proper_face {n k : ℕ} (h : n ≠ k) (g : Globe.mk n ⟶ Globe.mk k) :
    ∃ (hl : n < k) (ε : Bool), g = Globe.face hl ε := by
  change Globe.Face n k at g
  cases g with
  | id => exact (h rfl).elim
  | face hl ε => exact ⟨hl, ε, rfl⟩

theorem cell_step {n k : ℕ} (h : n ≠ k+1) (f : globe n ⟶ globe (k+1)) :
    ∃ g : globe n ⟶ globe k, f = g ≫ source k ∨ f = g ≫ target k := by
  obtain ⟨a, rfl⟩ := represent_globe f
  obtain ⟨lt, ε, rfl⟩ := proper_face h a
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hl | rfl
  · refine ⟨GlobularTheory.shapeGlobes.map (Globe.face hl ε), Or.inl ?_⟩
    exact (GlobularTheory.shapeGlobes.map_comp (Globe.face hl ε) (Globe.source k)).symm
  · refine ⟨𝟙 _, ?_⟩
    rw [Category.id_comp, Category.id_comp]
    cases ε
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem cell_cover (S : Shape) (d h : ℕ) (hl : d < S.1) (hr : d < h)
    {n : ℕ} (f : globe n ⟶ S.attach d h hl hr) :
    (∃ g : globe n ⟶ S, f = g ≫ S.inl d h hl hr) ∨
    (∃ g : globe n ⟶ globe h, f = g ≫ S.inr d h hl hr) := by
  let k := op (Globe.mk n)
  let R := S.attach d h hl hr
  let E := uliftYonedaEquiv.{0} (X := Globe.mk n) (F := R.realize)
  let u : GlobularPresheaf.disk.{0} n ⟶ R.realize := f
  let x : R.realize.obj k := E u
  have hx : R.cellArrow k x = f := E.symm_apply_apply u
  have H := (Shape.realization_pushout S d h hl hr).map
    ((evaluation Globeᵒᵖ (Type)).obj k)
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ := Types.eq_or_eq_of_isPushout H x
  · have e : (S.inl d h hl hr).app k y = x := hy
    refine Or.inl ⟨S.cellArrow k y, hx.symm.trans ?_⟩
    exact (congrArg (R.cellArrow k) e.symm).trans (cellArrow_naturality (S.inl d h hl hr) k y)
  · have e : (S.inr d h hl hr).app k y = x := hy
    refine Or.inr ⟨(globe h).cellArrow k y, hx.symm.trans ?_⟩
    exact (congrArg (R.cellArrow k) e.symm).trans (cellArrow_naturality (S.inr d h hl hr) k y)

end OAI.Grothendieck.Shape
