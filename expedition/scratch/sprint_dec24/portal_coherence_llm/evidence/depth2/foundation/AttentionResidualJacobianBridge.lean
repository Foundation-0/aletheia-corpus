/-
Rung 0 — a receipt-bound structural bridge from attention transport and a residual Jacobian to a
directed matrix coupling.

All operators are supplied.  No theorem says that a measured transformer satisfies the receipt,
that a Jacobian estimate is accurate, or that R28 selected this bridge.  External R28 commit
`b56dae71e74a8ba38e726401cef985210facdda4` is evidence-only motivation, and no threshold is
selected from R27/R28.
-/
import Mathlib
import Foundation.Meta
import Foundation.Rung0_Substrate.GeneralizedDirectedLoheField

namespace Foundation.Rung0

open Foundation.Meta
open scoped BigOperators RealInnerProductSpace

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Frozen structural receipt: directed attention weights, edge value transport, and the local
residual Jacobian at each receiving token. -/
structure AttentionResidualJacobianReceipt (ι E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  attention : ι → ι → ℝ
  valueTransport : ι → ι → E →L[ℝ] E
  residualJacobian : ι → E →L[ℝ] E

/-- Effective directed edge transport: the receiver Jacobian follows the oriented value write. -/
def effectiveAttentionResidualTransport
    (r : AttentionResidualJacobianReceipt ι E) (i j : ι) : E →L[ℝ] E :=
  (r.residualJacobian i).comp (r.valueTransport i j)

/-- The receipt-bound first-order write at receiver `i`. -/
noncomputable def attentionResidualJacobianWrite
    (r : AttentionResidualJacobianReceipt ι E) (x : ι → E) (i : ι) : E :=
  ∑ j, r.attention i j • effectiveAttentionResidualTransport r i j (x j)

/-- The write is exactly a generalized directed matrix-coupling write with frozen weights. -/
theorem attentionResidualJacobianWrite_eq_directedMatrixCoupling
    (r : AttentionResidualJacobianReceipt ι E) (x : ι → E) (i : ι) :
    attentionResidualJacobianWrite r x i =
      directedMatrixCoupling (fun _ => r.attention)
        (effectiveAttentionResidualTransport r) x i := by
  simp [attentionResidualJacobianWrite, directedMatrixCoupling]

/-- Tangentializing the effective write gives exactly the generalized directed Lohe field induced
by the receipt.  This is a structural identity, not an empirical transformer identification. -/
theorem tangentialAttentionResidualJacobianWrite_eq_generalizedDirectedLoheField
    (r : AttentionResidualJacobianReceipt ι E) (x : ι → E) (i : ι) :
    tangentProj (x i) (attentionResidualJacobianWrite r x i) =
      generalizedDirectedLoheField (fun _ => r.attention)
        (effectiveAttentionResidualTransport r) x i := by
  rw [generalizedDirectedLoheField,
    ← attentionResidualJacobianWrite_eq_directedMatrixCoupling]

/-- Hence the receipt-bound bridge is tangent whenever the receiver state is normalized. -/
theorem tangentialAttentionResidualJacobianWrite_tangent
    (r : AttentionResidualJacobianReceipt ι E) (x : ι → E) (i : ι)
    (hi : inner ℝ (x i) (x i) = 1) :
    inner ℝ (tangentProj (x i) (attentionResidualJacobianWrite r x i)) (x i) = 0 := by
  exact tangentProj_tangent _ _ hi

/-- Conditional common-isometry covariance.  The measured receipt must explicitly intertwine the
isometry; arbitrary learned or estimated operators are not declared invariant. -/
theorem attentionResidualJacobianWrite_commonIsometry
    (f : E ≃ₗᵢ[ℝ] E)
    (r : AttentionResidualJacobianReceipt ι E) (x : ι → E)
    (hvalue : ∀ i j z, r.valueTransport i j (f z) = f (r.valueTransport i j z))
    (hjac : ∀ i z, r.residualJacobian i (f z) = f (r.residualJacobian i z))
    (i : ι) :
    f (attentionResidualJacobianWrite r x i) =
      attentionResidualJacobianWrite r (fun j => f (x j)) i := by
  simp only [attentionResidualJacobianWrite, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [effectiveAttentionResidualTransport, ContinuousLinearMap.comp_apply]
  rw [hvalue, hjac]

def node_attentionResidualJacobianWrite_eq_directedMatrixCoupling : NodeMeta :=
  { decl := ``attentionResidualJacobianWrite_eq_directedMatrixCoupling, rung := 0,
    kind := .proven, root := .unrooted, imports := ["receipt: AttentionResidualJacobianReceipt"],
    title := "A frozen attention/value-transport/residual-Jacobian receipt induces an exact directed matrix-coupling write; measurement accuracy remains external",
    paper := "R28 selection autopsy b56dae71e; evidence-only motivation" }

def node_tangentialAttentionResidualJacobianWrite_eq_generalizedDirectedLoheField : NodeMeta :=
  { decl := ``tangentialAttentionResidualJacobianWrite_eq_generalizedDirectedLoheField, rung := 0,
    kind := .proven, root := .unrooted, imports := ["receipt: AttentionResidualJacobianReceipt"],
    title := "The tangential receipt-bound attention/Jacobian write equals its generalized directed Lohe field structurally, without trained-transformer identification",
    paper := "R28 selection autopsy b56dae71e; evidence-only motivation" }

def node_attentionResidualJacobianWrite_commonIsometry : NodeMeta :=
  { decl := ``attentionResidualJacobianWrite_commonIsometry, rung := 0, kind := .proven, root := .unrooted, imports := ["receipt: AttentionResidualJacobianReceipt"],
    title := "Receipt-bound attention/Jacobian writes are common-isometry covariant only under explicit value-transport and Jacobian intertwining",
    paper := "R28 selection autopsy b56dae71e; evidence-only motivation" }

end Foundation.Rung0
