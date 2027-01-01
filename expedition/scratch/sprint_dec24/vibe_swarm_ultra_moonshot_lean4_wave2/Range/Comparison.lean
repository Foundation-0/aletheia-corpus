-- uncompiled_source
-- The extra assumption in the following reduction is explicit.
import Mathlib
import OAI.CategoryTheory.Globular.CutoffExpansion
import Range.Quotients

namespace OAI.Grothendieck.GlobularTheory.Model

universe v

open CategoryTheory CategoryTheory.Limits

variable {C : GlobularTheory.{v}} {X Y : C.Model}

/-- Sufficient data for the final step of the comparison argument.
Only the diagonal over a common source and a loop over the diagonal are tested. -/
structure ExpansionComparison (Y : C.Model) (n : ℕ) where
  P : C.Model
  p : P ⟶ Y
  q : P ⟶ Y
  diag : Y ⟶ P
  left : diag ≫ p = 𝟙 Y
  right : diag ≫ q = 𝟙 Y
  joint : ∀ (u v : disk C (n+1) ⟶ Y), J C n ≫ u = J C n ≫ v →
    ∃ w : disk C (n+1) ⟶ P, J C n ≫ w = (J C n ≫ u) ≫ diag ∧
      w ≫ p = u ∧ w ≫ q = v
  loop : ∀ (x : Y.underlying.Cell n) (z : P.underlying.Cell (n+1)),
    P.underlying.source n z = (underlyingMap diag).app n x →
    P.underlying.target n z = (underlyingMap diag).app n x →
    Y.underlying.Joined (n+1) ((underlyingMap p).app (n+1) z)
      ((underlyingMap q).app (n+1) z)

/-- A comparison model gives the missing based bijection at index n. -/
theorem expansion_bijective_succ_of_comparison (hC : C.IsCoherator) (n : ℕ)
    (a : disk C n ⟶ X) (i : X ⟶ Y) (b : disk C (n+1) ⟶ Y)
    (sq : IsPushout a (J C n) i b) (D : ExpansionComparison Y n)
    (x : X.underlying.Cell 0) : Function.Bijective (homotopyMap i hC x n) := by
  obtain ⟨r, hr⟩ := elementary_pushout_retraction hC n a i b sq
  have fix : i ≫ r ≫ i = i := by rw [← Category.assoc, hr, Category.id_comp]
  have eq : J C n ≫ (b ≫ r ≫ i) = J C n ≫ b := by
    rw [← Category.assoc, ← sq.w, Category.assoc, fix]
  obtain ⟨w, hs, hp, hq⟩ := D.joint (b ≫ r ≫ i) b eq
  have comm : a ≫ i ≫ D.diag = J C n ≫ w := by
    rw [hs, eq, ← sq.w, Category.assoc]
  let f := sq.desc (i ≫ D.diag) w comm
  have hf : i ≫ f = i ≫ D.diag := sq.inl_desc _ _ comm
  have hb : b ≫ f = w := sq.inr_desc _ _ comm
  have fp : f ≫ D.p = r ≫ i := by
    apply sq.hom_ext
    · rw [← Category.assoc, hf, Category.assoc, D.left, Category.comp_id, fix]
    · rw [← Category.assoc, hb, hp]
  have fq : f ≫ D.q = 𝟙 Y := by
    apply sq.hom_ext
    · rw [← Category.assoc, hf, Category.assoc, D.right]
    · rw [← Category.assoc, hb, hq, Category.comp_id]
  apply (split_bijective_iff_joined hC i r hr x n).mpr
  intro z
  let c := (underlyingMap i).app n (X.baseCell hC x n)
  let y := (underlyingMap f).app (n+1) z.1
  have fac : (underlyingMap f).app n c = (underlyingMap D.diag).app n c :=
    congrArg (fun g : X ⟶ D.P => (underlyingMap g).app n (X.baseCell hC x n)) hf
  have hs' : D.P.underlying.source n y = (underlyingMap D.diag).app n c :=
    ((underlyingMap f).source_app n z.1).symm.trans
      ((congrArg ((underlyingMap f).app n) (z.2.1.trans (map_baseCell i hC x n).symm)).trans fac)
  have ht' : D.P.underlying.target n y = (underlyingMap D.diag).app n c :=
    ((underlyingMap f).target_app n z.1).symm.trans
      ((congrArg ((underlyingMap f).app n) (z.2.2.trans (map_baseCell i hC x n).symm)).trans fac)
  have h := D.loop c y hs' ht'
  have ep : (underlyingMap D.p).app (n+1) y =
      (underlyingMap i).app (n+1) ((underlyingMap r).app (n+1) z.1) :=
    congrArg (fun g : Y ⟶ Y => (underlyingMap g).app (n+1) z.1) fp
  have eq' : (underlyingMap D.q).app (n+1) y = z.1 :=
    congrArg (fun g : Y ⟶ Y => (underlyingMap g).app (n+1) z.1) fq
  rwa [ep, eq'] at h

end OAI.Grothendieck.GlobularTheory.Model
