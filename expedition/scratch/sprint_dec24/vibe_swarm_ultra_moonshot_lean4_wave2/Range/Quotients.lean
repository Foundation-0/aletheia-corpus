-- uncompiled_source
-- Based quotients and the precise remaining obstruction for arbitrary X.
import Mathlib
import OAI.CategoryTheory.Globular.CutoffExpansion
import Range.Expansion

namespace OAI.Grothendieck.GlobularTheory.Model

universe v

open CategoryTheory CategoryTheory.Limits

variable {C : GlobularTheory.{v}} {X Y : C.Model}

/-- For a split inclusion, test surjectivity on each based loop using the projection. -/
theorem split_bijective_iff_joined (hC : C.IsCoherator) (i : X ⟶ Y)
    (r : Y ⟶ X) (hr : i ≫ r = 𝟙 X) (x : X.underlying.Cell 0) (k : ℕ) :
    Function.Bijective (homotopyMap i hC x k) ↔
    ∀ z : Y.Loops hC ((underlyingMap i).app 0 x) k,
      Y.underlying.Joined (k+1) ((underlyingMap i).app (k+1)
        ((underlyingMap r).app (k+1) z.1)) z.1 := by
  let y := (underlyingMap i).app 0 x
  have left (d : ℕ) (t : X.underlying.Cell d) :
      (underlyingMap r).app d ((underlyingMap i).app d t) = t :=
    congrArg (fun f : X ⟶ X => (underlyingMap f).app d t) hr
  have base : (underlyingMap r).app k (Y.baseCell hC y k) = X.baseCell hC x k :=
    (map_baseCell r hC y k).trans (congrArg (fun t => X.baseCell hC t k) (left 0 x))
  let back : Y.Loops hC y k → X.Loops hC x k := fun z =>
    ⟨(underlyingMap r).app (k+1) z.1,
      by rw [← (underlyingMap r).source_app, z.2.1, base],
      by rw [← (underlyingMap r).target_app, z.2.2, base]⟩
  let g : Y.HomotopyGroup hC y k → X.HomotopyGroup hC x k :=
    Quot.map back (by
      intro z w h
      exact (underlyingMap r).map_joined h)
  have hg : Function.LeftInverse g (homotopyMap i hC x k) := by
    intro z
    induction z using Quot.inductionOn with | h z =>
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      exact left (k+1) z.1
  constructor
  · intro bij z
    have fixed (t : Y.HomotopyGroup hC y k) : homotopyMap i hC x k (g t) = t := by
      obtain ⟨u, rfl⟩ := bij.surjective t
      rw [hg u]
    have eq : Quot.mk (fun a b : Y.Loops hC y k => Y.underlying.Joined (k+1) a.1 b.1)
        (loopsMap i hC x k (back z)) = Quot.mk _ z := fixed (Quot.mk _ z)
    exact (Y.loops_joined_equivalence hC y k).eqvGen_iff.mp (Quot.eqvGen_exact eq)
  · intro joined
    refine ⟨hg.injective, ?_⟩
    intro z
    induction z using Quot.inductionOn with | h z =>
      exact ⟨Quot.mk _ (back z), Quot.sound (joined z)⟩

/-- All component maps and homotopy maps through degree n are bijective. -/
theorem expansion_bijective_le (hC : C.IsCoherator) (n : ℕ)
    (a : disk C n ⟶ X) (i : X ⟶ Y) (b : disk C (n+1) ⟶ Y)
    (sq : IsPushout a (J C n) i b) :
    Function.Bijective (componentsMap i) ∧
    ∀ (x : X.underlying.Cell 0) (k : ℕ), k+1 ≤ n → Function.Bijective (homotopyMap i hC x k) := by
  obtain ⟨r, hr⟩ := elementary_pushout_retraction hC n a i b sq
  constructor
  · have left : Function.LeftInverse (componentsMap r) (componentsMap i) := by
      intro z
      induction z using Quot.inductionOn with | h z =>
        exact congrArg (Quot.mk (X.underlying.Joined 0))
          (congrArg (fun f : X ⟶ X => (underlyingMap f).app 0 z) hr)
    refine ⟨left.injective, ?_⟩
    intro z
    induction z using Quot.inductionOn with | h z =>
      exact ⟨componentsMap r (Quot.mk _ z),
        Quot.sound (expansion_joined_le hC n a i b sq r hr 0 (Nat.zero_le _) z)⟩
  · intro x k hk
    apply (split_bijective_iff_joined hC i r hr x k).mpr
    exact fun z => expansion_joined_le hC n a i b sq r hr (k+1) hk z.1

end OAI.Grothendieck.GlobularTheory.Model
