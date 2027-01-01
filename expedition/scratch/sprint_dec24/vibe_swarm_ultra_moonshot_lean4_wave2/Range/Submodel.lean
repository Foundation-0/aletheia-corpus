-- uncompiled_source
import Mathlib
import OAI.CategoryTheory.Globular.CutoffExpansion

namespace OAI.Grothendieck.GlobularTheory.Model

universe v

open CategoryTheory CategoryTheory.Limits Opposite

/-- A predicate closed under operations and gluing holds on the expansion
if it holds on the old tuples and on the single attaching cell. -/
theorem pushout_predicate {C : GlobularTheory.{v}} {X Y : C.Model}
    (n : ℕ) (a : disk C n ⟶ X) (i : X ⟶ Y) (b : disk C (n+1) ⟶ Y)
    (sq : IsPushout a (J C n) i b)
    (P : ∀ S : Shape, Y.presheaf.obj (op (⟨S⟩ : C.Obj)) → Prop)
    (map : ∀ {S T : Shape} (u : C.Hom S T) x, P T x → P S (Y.eval u x))
    (glue : ∀ (S : Shape) (d h : ℕ) (hl : d < S.1) (hr : d < h) x,
      P S (Y.eval (C.base (S.inl d h hl hr)) x) →
      P (Shape.globe h) (Y.eval (C.base (S.inr d h hl hr)) x) →
      P (S.attach d h hl hr) x)
    (hi : ∀ S x, P S (i.app (op ⟨S⟩) x))
    (hb : P (Shape.globe (n+1)) (cellEquiv Y (n+1) b)) :
    ∀ S x, P S x := by
  let U : C.Objᵒᵖ ⥤ Type v :=
    { obj := fun S => {x : Y.presheaf.obj S // P S.unop.shape x}
      map := fun f => TypeCat.ofHom (fun x =>
        ⟨Y.presheaf.map f x.1, map f.unop x.1 x.2⟩)
      map_id := by
        intro S
        apply ConcreteCategory.hom_ext
        intro x
        exact Subtype.ext (ConcreteCategory.congr_hom (Y.presheaf.map_id S) x.1)
      map_comp := by
        intro S T R f g
        apply ConcreteCategory.hom_ext
        intro x
        exact Subtype.ext (ConcreteCategory.congr_hom (Y.presheaf.map_comp f g) x.1) }
  let Z : C.Model :=
    { presheaf := U
      sums := by
        intro S d h hl hr
        have H := Y.sums S d h hl hr
        apply (Types.isPullback_iff _ _ _ _).2
        refine ⟨?_, ?_, ?_⟩
        · apply ConcreteCategory.hom_ext
          intro x
          exact Subtype.ext (ConcreteCategory.congr_hom H.w x.1)
        · intro x y e
          exact Subtype.ext (Types.ext_of_isPullback H
            (congrArg Subtype.val e.1) (congrArg Subtype.val e.2))
        · intro x y e
          obtain ⟨z, hz, hz'⟩ := Types.exists_of_isPullback H x.1 y.1
            (congrArg Subtype.val e)
          have hp := glue S d h hl hr z
            (Eq.mpr (congrArg (P S) hz) x.2)
            (Eq.mpr (congrArg (P (Shape.globe h)) hz') y.2)
          exact ⟨⟨z, hp⟩, Subtype.ext hz, Subtype.ext hz'⟩ }
  let j : Z ⟶ Y :=
    show Z.presheaf ⟶ Y.presheaf from
      { app := fun _ => TypeCat.ofHom (fun x => x.1)
        naturality := by intros; rfl }
  have cancel {T : C.Model} (f g : T ⟶ Z) (e : f ≫ j = g ≫ j) : f = g := by
    apply NatTrans.ext
    funext S
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom (congrArg (fun p : T ⟶ Y => p.app S) e) x)
  let i' : X ⟶ Z :=
    show X.presheaf ⟶ Z.presheaf from
      { app := fun S => TypeCat.ofHom (fun x => ⟨i.app S x, hi S.unop.shape x⟩)
        naturality := by
          intro S T f
          apply ConcreteCategory.hom_ext
          intro x
          exact Subtype.ext (ConcreteCategory.congr_hom (i.naturality f) x) }
  have hi' : i' ≫ j = i := by
    apply NatTrans.ext
    funext S
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  let z : Z.underlying.Cell (n+1) := ⟨cellEquiv Y (n+1) b, hb⟩
  let b' := (cellEquiv Z (n+1)).symm z
  have hb' : b' ≫ j = b := by
    apply (cellEquiv Y (n+1)).injective
    exact (cellEquiv_comp (n+1) b' j).trans
      (congrArg ((underlyingMap j).app (n+1)) ((cellEquiv Z (n+1)).apply_symm_apply z))
  have comm : a ≫ i' = J C n ≫ b' := by
    apply cancel
    rw [Category.assoc, Category.assoc, hi', hb', sq.w]
  let u := sq.desc i' b' comm
  have hu : u ≫ j = 𝟙 Y := by
    apply sq.hom_ext
    · rw [← Category.assoc, show i ≫ u = i' from sq.inl_desc _ _ comm, hi', Category.comp_id]
    · rw [← Category.assoc, show b ≫ u = b' from sq.inr_desc _ _ comm, hb', Category.comp_id]
  intro S x
  have hx : (u.app (op ⟨S⟩) x).1 = x :=
    ConcreteCategory.congr_hom (congrArg (fun p : Y ⟶ Y => p.app (op ⟨S⟩)) hu) x
  exact Eq.mp (congrArg (P S) hx) (u.app (op ⟨S⟩) x).2

end OAI.Grothendieck.GlobularTheory.Model
