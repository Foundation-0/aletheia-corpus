/- Reading edition
Defines arithmetic data for plane curves, weighted evaluation determinants, local
integrality and complex integral conditions, and global bounds involving heights and
discriminants.
-/

import P.SurfaceInequalities.B.BranchTracePairingsAndLocalEstimates
import P.SurfaceInequalities.N.NodalModelsAndVolumeInequality
import P.AdditionalResults.P.ProjectiveDynamicsAndDensityConjectures

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 MvPolynomial
open scoped Classical

def ht {ι : Type} [Finite ι] (a : ι → Qbar) : ℝ := absoluteLogHeight2 fun o : Option ι => o.elim 1 a

abbrev up {E : Type} [Field E] [Algebra E Qbar] (a : E) : Qbar := algebraMap E Qbar a

def IsInBaseField (E : Type) [Field E] [Algebra E Qbar] (a : Qbar) : Prop := ∃ c : E, up c = a

structure Ext (E : Type) [Field E] [NumberField E] [Algebra E Qbar] where
  inf : InfinitePlace E → AbsoluteValue Qbar ℝ
  fin : FinitePlace E → AbsoluteValue Qbar ℝ
  inf_eq : ∀ v (a : E), inf v (up a) = v a
  finPow : ∀ v (a : E), fin v (up a) = v a

def Ext.total_layout_size_le {E : Type} [Field E] [NumberField E] [Algebra E Qbar] (T : Ext E) (φ : AbsoluteValue Qbar ℝ → ℝ) : ℝ :=
  ∑ v, v.mult * φ (T.inf v) + ∑ᶠ v, φ (T.fin v)

structure GaloisEquivariantPlaneModel (F K : Type) [Field F] [Algebra F Qbar] [Field K] [Algebra Qbar K] (n : ℕ) where
  ρ : (Qbar ≃ₐ[F] Qbar) →* (K ≃+* K)
  z : Fin 2 → K
  G : MvPolynomial (Fin 2) Qbar
  hFixed66 : ∀ γ c, ρ γ (algebraMap Qbar K c) = algebraMap Qbar K (γ c)
  fix : ∀ γ i, ρ γ (z i) = z i
  coeff_bounds2 : SmoothCurveData.IsBoundedPlanePresentation n z G
  rat : ∀ m, IsInBaseField F (G.coeff m)

variable {F K : Type} [Field F] [Algebra F Qbar] [Field K] [Algebra Qbar K] {n : ℕ} (C : GaloisEquivariantPlaneModel F K n)

def GaloisEquivariantPlaneModel.H : ℝ := ht fun m : C.G.support => C.G.coeff m

def GaloisEquivariantPlaneModel.IsDefinedOver (E : Type) [Field E] [Algebra E Qbar] (φ : K) : Prop := ∀ γ, (∀ a : E, γ (up a) = up a) → C.ρ γ φ = φ

def auxiliaryWeights (n₀ n₁ : ℕ) : Finset ℕ := {2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1}

def IsRegularLocalData {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → Qbar) (u : Fin r → Fin s → Qbar) : Prop :=
  n' + r = s ∧ LinearIndependent Qbar u ∧ LinearIndependent Qbar (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

section

variable (g n₀ n₁ N₀ m : ℕ) (X : Frame Qbar K) {s : ℕ} (b : Fin s → Qbar) (e : ∀ w, Fin (dim g w) → K)

def weightedEvaluationDet {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (w : ℕ)
    (f : Fin r → K) (Q : Fin r → Place5 k K) : ℝ :=
  v (Matrix.of fun i j => (Q j).val (f i)).det * ∏ j, (⨅ l, v ((Q j).val X.x - b l)) ^ w

structure HasArithmeticBounds [NumberField F] (A₀ : ℝ) : Prop where
  branch : GoodReductionData X b
  card : indexWeight X + s ≤ N₀
  ne : ∀ i, b i ≠ 0
  stability_of_bounds : ∀ (γ : Qbar ≃ₐ[F] Qbar) i, ∃ j, γ (b i) = b j
  rat : C.IsDefinedOver F X.x ∧ ∀ w ∈ auxiliaryWeights n₀ n₁, ∀ j, C.IsDefinedOver F (e w j)
  height : ht b ≤ A₀ * (C.H + 1)
  controlled_approx_of_same_point : ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (A₀ * (C.H + 1)) ∧ ∀ v : AbsoluteValue Qbar ℝ,
    IsNonarchimedean v → v (N₀.factorial : Qbar) = 1 → ∀ w ∈ auxiliaryWeights n₀ n₁, LocalCondition2 v X b w (e w) (-Real.log (v M))

def Auxiliary5 {r : ℕ} (u : Fin r → Fin s → Qbar) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span Qbar (.range f) = X.R m 0 → ∃ Z : Finset Qbar, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E Qbar] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue Qbar ℝ → ℝ), (∀ a ∈ Z, IsInBaseField E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ auxiliaryWeights n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → Place5 Qbar K, (∀ j, (Q j).OrderAtLeast3 0 X.x) →
    Real.exp (l v) * weightedEvaluationDet v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * logSupDividedDifferenceDet (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * logSupDividedDifferenceDet (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : Qbar) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ),
    0 ≤ θ ∧ ApproximationCondition (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) ν u 0 θ ∧
    (2 * g - 2) * (θ + logSupDividedDifferenceDet (T.fin v) b u r - logSupDividedDifferenceDet (T.fin v) b u 1) + 3 * ν * localContribution2 (T.fin v) (up (q ν)) ≤ y (T.fin v)) →
    T.total_layout_size_le l ≤ m * (m - 1) / 2 * T.total_layout_size_le y + finrank ℚ E * (A + ε * h)

end

def UniformAuxiliaryEstimates : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F Qbar] [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] (C : GaloisEquivariantPlaneModel F K n), genus2 Qbar K = g →
    ∃ (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (e : ∀ w, Fin (dim g w) → K), HasArithmeticBounds C g n₀ n₁ N₀ X b e A₀ ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → Qbar), IsRegularLocalData p b u → ∀ ε > 0,
        Auxiliary5 g n₀ n₁ N₀ m X b e u ε (A₀ * (C.H + 1) + A m s n' p ε)

section

variable (X : Frame Qbar K)

def LiesOverAbsoluteValue (V : ValuationSubring K) (v : AbsoluteValue Qbar ℝ) : Prop := ∀ a, algebraMap Qbar K a ∈ V ↔ v a ≤ 1

def IsScaledLogDerivativePower (A : Set K) (w : ℕ) (φ : K) : Prop := ∃ c ∈ A, ∃ u, φ = c * (X.D u / u) ^ w

def ExistsAdaptedRationalGenerators [NumberField F] (g : ℕ) (l : FinitePlace F) (ν : ℕ) : Prop := ∃ (G : ∀ w, Fin (dim g w) → K)
  (T : Finset (Set K)), (∀ w ≥ 2, Submodule.span Qbar (.range (G w)) = X.R w 0 ∧ ∀ j, C.IsDefinedOver F (G w j)) ∧
  ∀ v : AbsoluteValue Qbar ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → Qbar) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, LiesOverAbsoluteValue V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, LiesOverAbsoluteValue V v → ∃ θ, θ ≠ 0 ∧ IsScaledLogDerivativePower X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.IsDefinedOver F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap Qbar K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → IsScaledLogDerivativePower X V.nonunits 2 (G 2 j))

def HasUnitTraceIntegralBound (σ : Qbar →+* ℂ) (m : ℕ) (φ : K) : Prop := ∀ (Y : Frame Qbar K) (d p : Polynomial Qbar) (i : ℕ),
  C.IsDefinedOver F Y.x → 0 < i → Polynomial.aeval (AdjoinSimple.gen Qbar Y.x) p =
    Algebra.trace Qbar⟮Y.x⟯ K ((φ * (Y.D X.x * Polynomial.aeval Y.x d) ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖d.eval₂ σ T‖ ^ 2) ≤ 1

end

def UniformPlaneHeightEstimate : Prop := ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ,
  ∀ (F E K : Type) [Field F] [NumberField F] [Algebra F Qbar] [Field E] [NumberField E] [Algebra E Qbar] [Field K]
    [Algebra Qbar K] [IsCurveFunctionField Qbar K] (C : GaloisEquivariantPlaneModel F K n) (X : Frame Qbar K) (r : FinitePlace F →₀ ℕ) (N : ℕ) (s : Fin N → K)
    (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
    IsInBaseField F ≤ IsInBaseField E → finrank ℚ F ≤ d → genus2 Qbar K = g → C.IsDefinedOver F X.x →
    (∀ l, 2 * g - 2 ≤ r l ∨ ∃ ν, ExistsAdaptedRationalGenerators C X g l ν ∧ 3 * ν ≤ r l) → (∀ j, C.IsDefinedOver E (s j)) → LinearIndependent Qbar s →
    Submodule.span Qbar (.range s) = X.R m 0 →
    (∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : Qbar →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) → HasUnitTraceIntegralBound C X σ m (∑ j, up (γ v i j) • s j)) →
    (∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue Qbar ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
      LiesOverAbsoluteValue V v' → IsScaledLogDerivativePower X V m (∑ j, up (γ' v i j) • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
      ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤
        finrank ℚ E * (m ^ 2 / 2 * ((r.sum (fun l k => k * Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)) +
          (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) / finrank ℚ F + ε * C.H) + A)

end ArithmeticCore.BogomolovMiyaokaYauTheory
