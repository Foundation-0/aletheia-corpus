/-
Rung 0 — **R24 fold-current integrity**.

This module installs the formal skeleton suggested by the geometric-compression R24 intake.
It separates three things which the empirical report usefully relates but does not, by itself,
identify:

* a value-weighted directed phase current on a three-owner depth chain;
* the exact spectral gap of the decoder-grounded two-degree work operator;
* a named bridge hypothesis connecting that proxy current to the harmful nonreciprocal
  residual-power channel.

The grounded operator is

    [[ a,   -a   ],
     [ -a, a + b ]],

where `a = sqrt (W₀ W₁)` and `b = sqrt (W₁ W₂)`.  Its least eigenvalue is

    λg = (2a + b - sqrt (4a² + b²)) / 2.

The file proves the characteristic equation and a sharp coercive lower bound, so the formula
is not merely recorded.  It also proves common-rotation invariance of the directed current and
the conditional current-integrity transfer theorem.

Empirical provenance (not a kernel hypothesis and not promoted to a universal claim):

* `R24-CURRENT-INTEGRITY-CONFIRMED`, compression commit `f2f9456f`;
* 288 cells, 136 switch opportunities, 30 authorized;
* 23/30 authorized choices improved;
* authorized-minus-native mean `-0.0378295`, clustered interval
  `[-0.0741018, -0.00763187]`, conditional median `-0.348231`;
* all seven preregistered gates passed.

Honest boundaries:

* `foldValueCurrent` is **not** asserted to equal `nonreciprocalResidualPower`.  Equality or
  bounding is supplied only through the named bridge predicates below.
* Nothing here says that a transformer implements Lohe dynamics.
* Work entropy is not identified with Shannon or von-Mises channel capacity.
* The R24 Gemma/E2B confirmation is one empirical bridge instance, not a universal transformer
  theorem.
* `EngineRuntimeBridge` is imported to keep the runtime/formal boundary visible; this file does
  not claim runtime conformance without a separately checked bridge receipt.
-/
import Mathlib
import Foundation.Meta
import Foundation.Rung0_Substrate.BondQuadrature
import Foundation.Rung0_Substrate.NonreciprocalFlow
import Foundation.Rung0_Substrate.GroundedLaplacian
import Foundation.Rung0_Substrate.EngineRuntimeBridge

namespace Foundation.Rung0
open Foundation.Meta
open scoped BigOperators Matrix

/-! ## Three-owner chain and its value-weighted current -/

/-- A three-owner depth-chain state.  `valueFlow` and `work` are nonnegative amplitudes;
`phase` is deliberately an unconstrained real lift because the current depends only on phase
differences. -/
structure FoldDepthState where
  phase : Fin 3 → ℝ
  valueFlow : Fin 3 → ℝ
  work : Fin 3 → ℝ
  valueFlow_nonneg : ∀ i, 0 ≤ valueFlow i
  work_nonneg : ∀ i, 0 ≤ work i

/-- Common phase rotation.  Amplitudes and work are unchanged. -/
def FoldDepthState.rotate (s : FoldDepthState) (c : ℝ) : FoldDepthState where
  phase i := s.phase i + c
  valueFlow := s.valueFlow
  work := s.work
  valueFlow_nonneg := s.valueFlow_nonneg
  work_nonneg := s.work_nonneg

/-- The value-weighted directed current on the two oriented bonds `0 → 1 → 2`.

Each term is exactly the amplitude-weighted sine quadrature familiar from `BondQuadrature`:
`sqrt (Vᵢ Vᵢ₊₁) * sin (θᵢ₊₁ - θᵢ)`. -/
noncomputable def foldValueCurrent (s : FoldDepthState) : ℝ :=
  ∑ i : Fin 2,
    Real.sqrt (s.valueFlow i.castSucc * s.valueFlow i.succ) *
      Real.sin (s.phase i.succ - s.phase i.castSucc)

/-- The R24 current proxy is gauge-invariant under a common rotation. -/
theorem foldValueCurrent_rotate (s : FoldDepthState) (c : ℝ) :
    foldValueCurrent (s.rotate c) = foldValueCurrent s := by
  simp [foldValueCurrent, FoldDepthState.rotate]

/-! ## Decoder-grounded two-degree work operator -/

/-- The exact grounded 2×2 decoder work matrix. -/
def groundedWorkMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, -a; -a, a + b]

/-- Its Dirichlet form: one internal edge plus one grounded edge. -/
def groundedWorkForm (a b : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  a * (x 0 - x 1) ^ 2 + b * (x 1) ^ 2

/-- Matrix and grounded-Dirichlet presentations coincide. -/
theorem groundedWorkMatrix_dot (a b : ℝ) (x : Fin 2 → ℝ) :
    dotProduct x ((groundedWorkMatrix a b).mulVec x) = groundedWorkForm a b x := by
  simp [dotProduct, Matrix.mulVec, groundedWorkMatrix, groundedWorkForm,
    Fin.sum_univ_two]
  ring

/-- Closed form for the lower eigenvalue of the decoder-grounded work matrix. -/
noncomputable def groundedWorkMinEigenvalue (a b : ℝ) : ℝ :=
  (2 * a + b - Real.sqrt (4 * a ^ 2 + b ^ 2)) / 2

/-- The closed form satisfies the exact characteristic equation. -/
theorem groundedWorkMinEigenvalue_characteristic (a b : ℝ) :
    (a - groundedWorkMinEigenvalue a b) *
        (a + b - groundedWorkMinEigenvalue a b) - a ^ 2 = 0 := by
  have hrad : 0 ≤ 4 * a ^ 2 + b ^ 2 := by positivity
  have hs := Real.sq_sqrt hrad
  have hsqrt := Real.sqrt_nonneg (4 * a ^ 2 + b ^ 2)
  unfold groundedWorkMinEigenvalue
  nlinarith

/-- The lower eigenvalue is nonnegative for nonnegative internal and grounding weights. -/
theorem groundedWorkMinEigenvalue_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ groundedWorkMinEigenvalue a b := by
  have hrad : 0 ≤ 4 * a ^ 2 + b ^ 2 := by positivity
  have hs := Real.sq_sqrt hrad
  have hsqrt := Real.sqrt_nonneg (4 * a ^ 2 + b ^ 2)
  have hsum : 0 ≤ 2 * a + b := by linarith
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hle : Real.sqrt (4 * a ^ 2 + b ^ 2) ≤ 2 * a + b := by
    nlinarith
  unfold groundedWorkMinEigenvalue
  linarith

/-- Strict grounding and a strict internal edge give a strictly positive gap. -/
theorem groundedWorkMinEigenvalue_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < groundedWorkMinEigenvalue a b := by
  have hrad : 0 ≤ 4 * a ^ 2 + b ^ 2 := by positivity
  have hs := Real.sq_sqrt hrad
  have hsqrt := Real.sqrt_nonneg (4 * a ^ 2 + b ^ 2)
  have hsum : 0 < 2 * a + b := by linarith
  have hab : 0 < a * b := mul_pos ha hb
  have hlt : Real.sqrt (4 * a ^ 2 + b ^ 2) < 2 * a + b := by
    nlinarith
  unfold groundedWorkMinEigenvalue
  linarith

/-- The spectral pivot `a - λg` is positive whenever the internal edge is strict. -/
theorem groundedWorkMinEigenvalue_lt_internal (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    groundedWorkMinEigenvalue a b < a := by
  have hrad : 0 ≤ 4 * a ^ 2 + b ^ 2 := by positivity
  have hs := Real.sq_sqrt hrad
  have hsqrt := Real.sqrt_nonneg (4 * a ^ 2 + b ^ 2)
  have hsq : 0 < a ^ 2 := sq_pos_of_pos ha
  have hgt : b < Real.sqrt (4 * a ^ 2 + b ^ 2) := by
    nlinarith
  unfold groundedWorkMinEigenvalue
  nlinarith

/-- **Sharp grounded coercivity.**  The exact lower eigenvalue bounds the full work form.
The proof completes the square using the characteristic equation; this is the two-site
specialization of the grounded-Laplacian mechanism, with its optimal constant exposed. -/
theorem groundedWorkForm_coercive (a b : ℝ) (x : Fin 2 → ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) :
    groundedWorkMinEigenvalue a b * ((x 0) ^ 2 + (x 1) ^ 2) ≤
      groundedWorkForm a b x := by
  let l := groundedWorkMinEigenvalue a b
  have hchar : (a - l) * (a + b - l) - a ^ 2 = 0 := by
    simpa [l] using groundedWorkMinEigenvalue_characteristic a b
  have hp : 0 < a - l := by
    simpa [l] using groundedWorkMinEigenvalue_lt_internal a b ha hb
  have hid :
      groundedWorkForm a b x - l * ((x 0) ^ 2 + (x 1) ^ 2) =
        ((a - l) * x 0 - a * x 1) ^ 2 / (a - l) := by
    field_simp [hp.ne']
    simp only [groundedWorkForm]
    nlinarith
  rw [← sub_nonneg]
  rw [hid]
  exact div_nonneg (sq_nonneg _) hp.le

/-- The lower bound is attained by the explicit lower-mode vector, so the coercive constant
really is the minimum eigenvalue rather than merely some positive certificate. -/
theorem groundedWorkForm_coercive_sharp (a b : ℝ) (ha : 0 < a) :
    let l := groundedWorkMinEigenvalue a b
    let x : Fin 2 → ℝ := ![a, a - l]
    groundedWorkForm a b x = l * ((x 0) ^ 2 + (x 1) ^ 2) := by
  dsimp
  have hchar := groundedWorkMinEigenvalue_characteristic a b
  simp [groundedWorkForm]
  nlinarith

/-- Associated linearized relaxation estimate: the negative grounded operator dissipates at
least `λg` times squared amplitude. -/
theorem groundedWork_relaxation_bound (a b : ℝ) (x : Fin 2 → ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) :
    -dotProduct x ((groundedWorkMatrix a b).mulVec x) ≤
      -groundedWorkMinEigenvalue a b * ((x 0) ^ 2 + (x 1) ^ 2) := by
  rw [groundedWorkMatrix_dot]
  linarith [groundedWorkForm_coercive a b x ha hb]

/-! ## State-level work coefficients and current integrity -/

/-- Internal grounded-work edge `0—1`. -/
noncomputable def foldInternalWorkWeight (s : FoldDepthState) : ℝ :=
  Real.sqrt (s.work 0 * s.work 1)

/-- Grounding edge `1—2`; owner 2 is the decoder-ground reference. -/
noncomputable def foldGroundingWorkWeight (s : FoldDepthState) : ℝ :=
  Real.sqrt (s.work 1 * s.work 2)

/-- Exact grounded gap associated with a fold state. -/
noncomputable def foldGroundedGap (s : FoldDepthState) : ℝ :=
  groundedWorkMinEigenvalue (foldInternalWorkWeight s) (foldGroundingWorkWeight s)

/-- The state-derived grounded operator is positive semidefinite with its exact sharp gap. -/
theorem foldGroundedWork_coercive (s : FoldDepthState) (x : Fin 2 → ℝ)
    (h01 : 0 < s.work 0 * s.work 1) :
    foldGroundedGap s * ((x 0) ^ 2 + (x 1) ^ 2) ≤
      groundedWorkForm (foldInternalWorkWeight s) (foldGroundingWorkWeight s) x := by
  apply groundedWorkForm_coercive
  · exact Real.sqrt_pos.2 h01
  · exact Real.sqrt_nonneg _

/-- R24's joint ordering: no larger directed value-current proxy, and no weaker decoder-grounded
relaxation gap. -/
def CurrentIntegrityDominates (path native : FoldDepthState) : Prop :=
  foldValueCurrent path ≤ foldValueCurrent native ∧
    foldGroundedGap native ≤ foldGroundedGap path

/-! ## Explicit empirical-to-formal bridge obligations -/

/-- A named equality bridge.  This proposition is an obligation to be established for a concrete
model/measurement map; the Foundation does not assume it globally. -/
def ValueCurrentEqualsResidualPower {n : ℕ} (s : FoldDepthState)
    (K : Fin n → Fin n → ℝ) (φ : EuclideanSpace ℝ (Fin n)) : Prop :=
  nonreciprocalResidualPower K φ = foldValueCurrent s

/-- A weaker sandwich bridge sufficient for comparing disruptive injection.  It allows the path
residual to be bounded above by its proxy and the native proxy to be bounded above by the native
residual, without asserting proxy equality. -/
def ValueCurrentBoundsResidualComparison (path native : FoldDepthState)
    (pathResidual nativeResidual : ℝ) : Prop :=
  pathResidual ≤ foldValueCurrent path ∧ foldValueCurrent native ≤ nativeResidual

/-- Conditional integrity transfer under equality bridges to the actual nonreciprocal
residual-power channel. -/
theorem currentIntegrity_residualPower_of_equal_bridges {m n : ℕ}
    (path native : FoldDepthState)
    (Kp : Fin m → Fin m → ℝ) (φp : EuclideanSpace ℝ (Fin m))
    (Kn : Fin n → Fin n → ℝ) (φn : EuclideanSpace ℝ (Fin n))
    (hdom : CurrentIntegrityDominates path native)
    (hp : ValueCurrentEqualsResidualPower path Kp φp)
    (hn : ValueCurrentEqualsResidualPower native Kn φn) :
    nonreciprocalResidualPower Kp φp ≤ nonreciprocalResidualPower Kn φn ∧
      foldGroundedGap native ≤ foldGroundedGap path := by
  rcases hdom with ⟨hcurrent, hgap⟩
  exact ⟨hp.trans_le (hcurrent.trans hn.symm.le), hgap⟩

/-- Conditional integrity transfer under one-sided measured bounds.  This is the honest theorem
needed when the R24 current is only a calibrated upper/lower proxy rather than an identity. -/
theorem currentIntegrity_residualPower_of_bounds
    (path native : FoldDepthState) (pathResidual nativeResidual : ℝ)
    (hdom : CurrentIntegrityDominates path native)
    (hbridge : ValueCurrentBoundsResidualComparison path native pathResidual nativeResidual) :
    pathResidual ≤ nativeResidual ∧ foldGroundedGap native ≤ foldGroundedGap path := by
  rcases hdom with ⟨hcurrent, hgap⟩
  rcases hbridge with ⟨hp, hn⟩
  exact ⟨hp.trans (hcurrent.trans hn), hgap⟩

/-! ## Theorem-graph registration -/

def node_foldValueCurrent_rotate : NodeMeta :=
  { decl := ``foldValueCurrent_rotate, rung := 0, kind := .proven, root := .unrooted,
    title := "R24 fold current is invariant under common phase rotation: the value-weighted directed sine current depends only on the two chain-bond phase differences",
    paper := "R24-CURRENT-INTEGRITY-CONFIRMED; compression commit f2f9456f (formal definition and gauge law only)" }

def node_groundedWorkForm_coercive : NodeMeta :=
  { decl := ``groundedWorkForm_coercive, rung := 0, kind := .proven, root := .unrooted,
    title := "decoder-grounded 2×2 work operator has the exact sharp gap λg=(2a+b-sqrt(4a²+b²))/2: its Dirichlet form dominates λg‖x‖², with an explicit saturating lower mode",
    paper := "R24 current-integrity formalization; grounded-operator spectral kernel" }

def node_currentIntegrity_residualPower_of_bounds : NodeMeta :=
  { decl := ``currentIntegrity_residualPower_of_bounds, rung := 0, kind := .proven, root := .unrooted,
    title := "conditional R24 integrity bridge: if measured value current sandwiches the harmful residual-power channel, CurrentIntegrityDominates gives no greater disruptive injection and no weaker grounded relaxation; no proxy equality is assumed",
    paper := "R24-CURRENT-INTEGRITY-CONFIRMED; bridge obligation remains model-specific" }

end Foundation.Rung0
