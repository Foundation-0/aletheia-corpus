/-
Rung 0 — generalized directed Lohe field for tangential attention (LMHYP-0022).

This module proves only an exact structural correspondence. A state-dependent directed scalar
weight `a x i j` and a directed real-linear transport `B i j` determine a coupling write

    sum_j a(x)_{ij} B_{ij} x_j.

Projecting that write with the already-rooted `tangentProj` gives a unit-sphere tangent field. For
single-head dot-product attention, the explicit mapping is the row-softmax of `Q/K` scores together
with transport `O.comp V`; under that mapping, the projected transformer attention write is exactly
the generalized directed field. Conditional covariance is proved under common isometries that
intertwine the learned operators.

Hard boundary: this is algebra at one discrete state. It does not prove that a trained transformer
integrates the classical Lohe ODE, that finite residual steps are exact continuous flows, that a
continuous-depth limit exists, or that any empirical transformer occupies a small-error regime. The
MLP/local-forcing term is outside this module.
-/
import Mathlib
import Foundation.Meta
import Foundation.Rung0_Substrate.MotherPrimitive
import Foundation.Rung0_Substrate.BridgeSU2

namespace Foundation.Rung0

open Foundation.Meta
open scoped BigOperators RealInnerProductSpace

section DirectedField

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A directed, matrix-valued coupling write. No reciprocity is assumed. -/
noncomputable def directedMatrixCoupling
    (a : (ι → E) → ι → ι → ℝ) (B : ι → ι → E →L[ℝ] E)
    (x : ι → E) (i : ι) : E :=
  ∑ j, a x i j • B i j (x j)

/-- The generalized directed Lohe field is the tangent projection of the coupling write. -/
noncomputable def generalizedDirectedLoheField
    (a : (ι → E) → ι → ι → ℝ) (B : ι → ι → E →L[ℝ] E)
    (x : ι → E) (i : ι) : E :=
  tangentProj (x i) (directedMatrixCoupling a B x i)

/-- The directed matrix-coupled field is tangent at every unit token state. -/
theorem generalizedDirectedLoheField_tangent
    (a : (ι → E) → ι → ι → ℝ) (B : ι → ι → E →L[ℝ] E)
    (x : ι → E) (i : ι) (hi : inner ℝ (x i) (x i) = 1) :
    inner ℝ (generalizedDirectedLoheField a B x i) (x i) = 0 := by
  exact tangentProj_tangent _ _ hi

end DirectedField

section Attention

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The single-head scaled-dot-product score, with scaling absorbed into `Q` or `K`. -/
noncomputable def attentionScore (Q K : E →L[ℝ] E) (x : ι → E) (i j : ι) : ℝ :=
  inner ℝ (Q (x i)) (K (x j))

/-- The usual row-softmax attention coefficient. -/
noncomputable def attentionWeight (Q K : E →L[ℝ] E) (x : ι → E) (i j : ι) : ℝ :=
  Real.exp (attentionScore Q K x i j) /
    ∑ k, Real.exp (attentionScore Q K x i k)

/-- The single-head transformer attention write `sum_j a_ij O(V x_j)`. -/
noncomputable def transformerAttentionWrite
    (Q K V O : E →L[ℝ] E) (x : ι → E) (i : ι) : E :=
  ∑ j, attentionWeight Q K x i j • O (V (x j))

/-- The explicit matrix-transport map induced by the value and output operators. -/
def attentionTransport (V O : E →L[ℝ] E) (_ _ : ι) : E →L[ℝ] E :=
  O.comp V

/-- The transformer attention write is exactly a directed matrix-coupling write. -/
theorem transformerAttentionWrite_eq_directedMatrixCoupling
    (Q K V O : E →L[ℝ] E) (x : ι → E) (i : ι) :
    transformerAttentionWrite Q K V O x i =
      directedMatrixCoupling (attentionWeight Q K) (attentionTransport V O) x i := by
  simp [transformerAttentionWrite, directedMatrixCoupling, attentionTransport]

/-- Exact structural correspondence: tangential attention is the generalized directed Lohe field
under the explicit `Q/K` softmax and `O ∘ V` transport mapping. -/
theorem tangentialAttention_eq_generalizedDirectedLoheField
    (Q K V O : E →L[ℝ] E) (x : ι → E) (i : ι) :
    tangentProj (x i) (transformerAttentionWrite Q K V O x i) =
      generalizedDirectedLoheField
        (attentionWeight Q K) (attentionTransport V O) x i := by
  rw [generalizedDirectedLoheField, ← transformerAttentionWrite_eq_directedMatrixCoupling]

/-- Hence projected attention is tangent at a normalized token state. -/
theorem tangentialAttention_tangent
    (Q K V O : E →L[ℝ] E) (x : ι → E) (i : ι)
    (hi : inner ℝ (x i) (x i) = 1) :
    inner ℝ (tangentProj (x i) (transformerAttentionWrite Q K V O x i)) (x i) = 0 := by
  exact tangentProj_tangent _ _ hi

end Attention

section GaugeCovariance

variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Common-rotation/gauge covariance for directed matrix transport. The transported coupling must
intertwine the common isometry; no false invariance is asserted for arbitrary learned operators. -/
theorem generalizedDirectedLoheField_linearIsometryEquiv
    (f : E ≃ₗᵢ[ℝ] F)
    (a : (ι → E) → ι → ι → ℝ) (c : (ι → F) → ι → ι → ℝ)
    (B : ι → ι → E →L[ℝ] E) (C : ι → ι → F →L[ℝ] F)
    (x : ι → E) (i : ι)
    (hweights : ∀ p q, c (fun j => f (x j)) p q = a x p q)
    (htransport : ∀ p q z, C p q (f z) = f (B p q z)) :
    f (generalizedDirectedLoheField a B x i) =
      generalizedDirectedLoheField c C (fun j => f (x j)) i := by
  rw [generalizedDirectedLoheField, generalizedDirectedLoheField,
    tangentProj_linearIsometryEquiv]
  congr 1
  simp only [directedMatrixCoupling, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [hweights, htransport]

end GaugeCovariance

section AttentionGaugeCovariance

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dot-product attention weights are invariant under a common isometry when `Q` and `K`
intertwine it. This is a conditional gauge law, not a claim about arbitrary learned weights. -/
theorem attentionWeight_commonIsometry
    (f : E ≃ₗᵢ[ℝ] E) (Q K : E →L[ℝ] E) (x : ι → E)
    (hQ : ∀ z, Q (f z) = f (Q z)) (hK : ∀ z, K (f z) = f (K z))
    (i j : ι) :
    attentionWeight Q K (fun p => f (x p)) i j = attentionWeight Q K x i j := by
  have hscore : ∀ p q,
      attentionScore Q K (fun r => f (x r)) p q = attentionScore Q K x p q := by
    intro p q
    simp only [attentionScore]
    rw [hQ, hK, LinearIsometryEquiv.inner_map_map]
  simp [attentionWeight, hscore]

/-- The complete attention write is common-isometry covariant when all four learned maps
intertwine the isometry. -/
theorem transformerAttentionWrite_commonIsometry
    (f : E ≃ₗᵢ[ℝ] E) (Q K V O : E →L[ℝ] E) (x : ι → E)
    (hQ : ∀ z, Q (f z) = f (Q z)) (hK : ∀ z, K (f z) = f (K z))
    (hV : ∀ z, V (f z) = f (V z)) (hO : ∀ z, O (f z) = f (O z))
    (i : ι) :
    f (transformerAttentionWrite Q K V O x i) =
      transformerAttentionWrite Q K V O (fun p => f (x p)) i := by
  simp only [transformerAttentionWrite, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [attentionWeight_commonIsometry f Q K x hQ hK, hV, hO]

/-- The tangential attention field inherits the common-isometry covariance. -/
theorem tangentialAttention_commonIsometry
    (f : E ≃ₗᵢ[ℝ] E) (Q K V O : E →L[ℝ] E) (x : ι → E)
    (hQ : ∀ z, Q (f z) = f (Q z)) (hK : ∀ z, K (f z) = f (K z))
    (hV : ∀ z, V (f z) = f (V z)) (hO : ∀ z, O (f z) = f (O z))
    (i : ι) :
    f (tangentProj (x i) (transformerAttentionWrite Q K V O x i)) =
      tangentProj (f (x i))
        (transformerAttentionWrite Q K V O (fun p => f (x p)) i) := by
  rw [tangentProj_linearIsometryEquiv,
    transformerAttentionWrite_commonIsometry f Q K V O x hQ hK hV hO]

end AttentionGaugeCovariance

/-! ## Node metadata -/

def node_generalizedDirectedLoheField_tangent : NodeMeta :=
  { decl := ``generalizedDirectedLoheField_tangent, rung := 0, kind := .proven, root := .unrooted,
    title := "A state-dependent directed matrix-coupled Lohe field is tangent at every unit token state",
    paper := "docs/intake/TRANSFORMER_LOHE_2026-08-18/README.md; LMHYP-0022" }

def node_transformerAttentionWrite_eq_directedMatrixCoupling : NodeMeta :=
  { decl := ``transformerAttentionWrite_eq_directedMatrixCoupling, rung := 0, kind := .proven, root := .unrooted,
    title := "Single-head Q/K/V/O attention write equals the directed matrix-coupling write under the explicit softmax and O∘V mapping",
    paper := "docs/intake/TRANSFORMER_LOHE_2026-08-18/README.md; LMHYP-0022" }

def node_tangentialAttention_eq_generalizedDirectedLoheField : NodeMeta :=
  { decl := ``tangentialAttention_eq_generalizedDirectedLoheField, rung := 0, kind := .proven, root := .unrooted,
    title := "Tangential attention is exactly the generalized directed Lohe field at one discrete state; no continuous-flow claim",
    paper := "docs/intake/TRANSFORMER_LOHE_2026-08-18/README.md; LMHYP-0022" }

def node_generalizedDirectedLoheField_linearIsometryEquiv : NodeMeta :=
  { decl := ``generalizedDirectedLoheField_linearIsometryEquiv, rung := 0, kind := .proven, root := .unrooted,
    title := "Directed matrix-coupled Lohe field is common-isometry covariant under explicit weight and transport intertwining",
    paper := "docs/intake/TRANSFORMER_LOHE_2026-08-18/README.md; LMHYP-0022" }

def node_tangentialAttention_commonIsometry : NodeMeta :=
  { decl := ``tangentialAttention_commonIsometry, rung := 0, kind := .proven, root := .unrooted,
    title := "Tangential Q/K/V/O attention is common-isometry covariant when every learned operator intertwines the isometry",
    paper := "docs/intake/TRANSFORMER_LOHE_2026-08-18/README.md; LMHYP-0022" }

end Foundation.Rung0
