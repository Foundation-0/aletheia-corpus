-- uncompiled_source
-- The cylinder and disk equivalences are from openai/math.
import Mathlib
import OAI.CategoryTheory.Globular.CutoffExpansion

namespace OAI.Grothendieck.GlobularTheory.Model

universe v

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

/-- Evaluate after restricting along one endpoint of a cylinder node. -/
private def nodeRestriction {C : GlobularTheory.{v}} (hC : C.IsCoherator) (q k : ℕ)
    (Y : CutoffModels C q) (Z : CylinderNode (cutoffDiskFrame hC q) k)
    (ε : Bool) (t : Z.obj ⟶ Y) : Y.obj.underlying.Cell k :=
  cutoffCellEquiv hC q Y k (Z.endpoint ε ≫ t)

private theorem nodeRestriction_low {C : GlobularTheory.{v}} (hC : C.IsCoherator)
    (q n k : ℕ) (Y : CutoffModels C q) (hk : k < n) :
    Function.Bijective (nodeRestriction hC q k Y (cylinderNode hC q n k) false) ∧
    nodeRestriction hC q k Y (cylinderNode hC q n k) false =
      nodeRestriction hC q k Y (cylinderNode hC q n k) true := by
  rw [cylinderNode_low hC q n hk]
  constructor
  · change Function.Bijective (fun t : cutoffDisk hC q k ⟶ Y =>
      cutoffCellEquiv hC q Y k (𝟙 _ ≫ t))
    simpa only [Category.id_comp] using (cutoffCellEquiv hC q Y k).bijective
  · rfl

private theorem nodeRestriction_joined {C : GlobularTheory.{v}} (hC : C.IsCoherator)
    (q n : ℕ) (Y : CutoffModels C q) (x y : Y.obj.underlying.Cell n) :
    Y.obj.underlying.Joined n x y ↔
      ∃ t : (cylinderNode hC q n n).obj ⟶ Y,
        nodeRestriction hC q n Y (cylinderNode hC q n n) false t = x ∧
        nodeRestriction hC q n Y (cylinderNode hC q n n) true t = y := by
  rw [cylinderNode_critical hC q n]
  constructor
  · rintro ⟨z, hs, ht⟩
    obtain ⟨t, he⟩ := (cutoffCellEquiv hC q Y (n+1)).surjective z
    refine ⟨t, ?_, ?_⟩
    · exact (cutoffCellEquiv_source hC q n t).trans
        ((congrArg (Y.obj.underlying.source n) he).trans hs)
    · exact (cutoffCellEquiv_target hC q n t).trans
        ((congrArg (Y.obj.underlying.target n) he).trans ht)
  · rintro ⟨t, hs, ht⟩
    exact ⟨cutoffCellEquiv hC q Y (n+1) t,
      (cutoffCellEquiv_source hC q n t).symm.trans hs,
      (cutoffCellEquiv_target hC q n t).symm.trans ht⟩

/-- The two endpoints coincide and are bijective below n. In dimension n
their joint image consists exactly of pairs joined by an (n+1)-cell. -/
theorem comparison_path {C : GlobularTheory.{v}} (hC : C.IsCoherator) (n : ℕ)
    (Y : CutoffModels C (n+1)) :
    ∃ (P : C.Model) (p r : P ⟶ Y.obj),
      (∀ k, k < n → Function.Bijective ((underlyingMap p).app k)) ∧
      (∀ k, k < n → (underlyingMap p).app k = (underlyingMap r).app k) ∧
      (∀ x y : Y.obj.underlying.Cell n, Y.obj.underlying.Joined n x y ↔
        ∃ t, (underlyingMap p).app n t = x ∧ (underlyingMap r).app n t = y) := by
  let := cutoff_hasColimits hC (n+1)
  let := cutoff_hasLimits hC (n+1)
  let H := expansionContraction_all hC (n+1) (n+1)
  let P := fullCylinder hC (n+1) n (Nat.le_succ n) H Y
  let f := fullCylinderEndpoint hC (n+1) n (Nat.le_succ n) H Y
  let E := fullCylinderEvaluation hC (n+1) n (Nat.le_succ n) H Y
  have hE (k : ℕ) : Function.Bijective (E.app k) :=
    fullCylinderEvaluation_bijective hC (n+1) n (Nat.le_succ n) H Y k
  have app (ε : Bool) (k : ℕ) : (underlyingMap (f ε)).app k =
      nodeRestriction hC (n+1) k Y (cylinderNode hC (n+1) n k) ε ∘ E.app k :=
    congrArg (fun g => g.app k)
      (fullCylinderEndpoint_evaluation hC (n+1) n (Nat.le_succ n) H Y ε)
  refine ⟨P, f false, f true, ?_, ?_, ?_⟩
  · intro k hk
    rw [app]
    exact (nodeRestriction_low hC (n+1) n k Y hk).1.comp (hE k)
  · intro k hk
    rw [app false, app true, (nodeRestriction_low hC (n+1) n k Y hk).2]
  · intro x y
    rw [nodeRestriction_joined hC (n+1) n Y x y, app false, app true]
    constructor
    · rintro ⟨t, hs, ht⟩
      obtain ⟨z, hz⟩ := (hE n).surjective t
      refine ⟨z, ?_, ?_⟩
      · exact (congrArg (nodeRestriction hC (n+1) n Y (cylinderNode hC (n+1) n n) false)
          hz).trans hs
      · exact (congrArg (nodeRestriction hC (n+1) n Y (cylinderNode hC (n+1) n n) true)
          hz).trans ht
    · rintro ⟨z, hs, ht⟩
      exact ⟨E.app n z, hs, ht⟩

end

end OAI.Grothendieck.GlobularTheory.Model
