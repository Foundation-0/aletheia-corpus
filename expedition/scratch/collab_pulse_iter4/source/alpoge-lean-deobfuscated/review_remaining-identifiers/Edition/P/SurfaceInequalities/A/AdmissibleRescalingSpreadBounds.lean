/- Reading edition
Defines admissible rescaling triples κ with derived exponent ν, multiplicities m, weight α
∈ [0,1] and mass z, then states spread-gain height bounds and the uniform frame statements
built from them.
-/

import P.SurfaceInequalities.W.WeightedLocalDropAndGlobalEstimates
import P.SurfaceInequalities.E.EvaluationDeterminantsAndRelativeVolume

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Module ValuedFunctionFields NumberField Coordinates4 TangentFrame
open scoped Classical

abbrev SpreadIndex (g J : ℕ) : Type := Fin (dim g 2 + 1) × (Fin (dim g 2) → Fin (J + 1)) × Fin (J + 2)

namespace SpreadIndex

variable {g J : ℕ} (κ : SpreadIndex g J)

def ν : ℕ := κ.1

def m (j : ℕ) : ℕ := if h : j < dim g 2 then κ.2.1 ⟨j, h⟩ + 1 else 1

def α : ℝ := (κ.2.2 : ℕ) / (J + 1)

def z : ℝ := κ.α ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ)

def rescalingBound : ℝ := (2 * g - 2) * (1 - κ.α) + 3 * κ.z

theorem nu_le_dim : κ.ν ≤ dim g 2 := Nat.le_of_lt_succ κ.1.2

theorem m_pos2 (j : ℕ) : 0 < κ.m j := by unfold m; split_ifs <;> omega

theorem m_le_succ (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold m; split_ifs with h
  exacts [(κ.2.1 ⟨j, h⟩).2, by omega]

theorem alpha_nonneg2 : 0 ≤ κ.α := by unfold α; positivity

theorem alpha_le_one : κ.α ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_of_lt_succ κ.2.2.2)

theorem z_nonneg : 0 ≤ κ.z := by unfold z; positivity

end SpreadIndex

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r g : ℕ} (b : Fin s → k)
  (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k)

def HasRescaledSpreadBound (J : ℕ) (u : Fin r → Fin s → k) (y : ℝ) : Prop := ∃ (κ : SpreadIndex g J) (θ : ℝ), 0 ≤ θ ∧
  ApproximationCondition v X b n₀ n₁ G q κ.ν u 0 θ ∧ ValuationSeparation2 v X n₀ n₁ G q κ.ν κ.m 0 ∧
    (2 * g - 2) * (max θ (logSupDividedDifferenceDet v b u 1 - κ.α * localContribution2 v q) + logSupDividedDifferenceDet v b u r - logSupDividedDifferenceDet v b u 1) + 3 * κ.z * localContribution2 v q ≤ y

structure WronskianProductCoordinateBounds (ν : ℕ) (m : ℕ → ℕ) : Prop where
  wr : ∀ i i' l, CoordinateConditions v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) (fun j => if j < ν then v q ^ m j else 1)
    ((G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l)
  sq : ∀ (i : Fin (dim g 2)) l, CoordinateConditions v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1))
    (fun j => if ν ≤ i ∧ j < ν then v q else 1) (G 2 i * G (2 * n₀ + n₁ - 1) l)

end

variable {F K : Type} [Field F] [Algebra F Qbar] [Field K] [Algebra Qbar K] {n : ℕ} (C : GaloisEquivariantPlaneModel F K n)

def UniformSectionHeightBound (g n₀ n₁ N₀ J m : ℕ) (X : Frame Qbar K) {s : ℕ} (b : Fin s → Qbar) (e : ∀ w, Fin (dim g w) → K) {r : ℕ}
    (u : Fin r → Fin s → Qbar) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span Qbar (.range f) = X.R m 0 → ∃ Z : Finset Qbar, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E Qbar] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue Qbar ℝ → ℝ), (∀ a ∈ Z, IsInBaseField E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ auxiliaryWeights n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → Place5 Qbar K, (∀ j, (Q j).OrderAtLeast3 0 X.x) →
    Real.exp (l v) * weightedEvaluationDet v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * logSupDividedDifferenceDet (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * logSupDividedDifferenceDet (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : Qbar) = 1 ∧ ∃ ν : Fin g,
    HasRescaledSpreadBound (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) J u (y (T.fin v))) →
    T.total_layout_size_le l ≤ m * (m - 1) / 2 * T.total_layout_size_le y + finrank ℚ E * (A + ε * h)

def ExistsUniformFrameBound : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F Qbar] [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] (C : GaloisEquivariantPlaneModel F K n), genus2 Qbar K = g →
    ∃ (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      HasArithmeticBounds C g n₀ n₁ N₀ X b e A₀ ∧ HodgeIndexProperty X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → Qbar), IsRegularLocalData p b u → ∀ ε > 0,
        UniformSectionHeightBound g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + A J m s n' p ε)

section

variable [NumberField F] (X : Frame Qbar K) (g : ℕ) (l : FinitePlace F) (ν : ℕ)

def IsGoodGeneratorFamily (G : ∀ w, Fin (dim g w) → K) : Prop := ∃ T : Finset (Set K),
  (∀ w ≥ 2, Submodule.span Qbar (.range (G w)) = X.R w 0 ∧ ∀ j, C.IsDefinedOver F (G w j)) ∧
  ∀ v : AbsoluteValue Qbar ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → Qbar) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, LiesOverAbsoluteValue V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, LiesOverAbsoluteValue V v → ∃ θ, θ ≠ 0 ∧ IsScaledLogDerivativePower X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.IsDefinedOver F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap Qbar K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → IsScaledLogDerivativePower X V.nonunits 2 (G 2 j))

theorem good_split_iff_exists_generators : ExistsAdaptedRationalGenerators C X g l ν ↔ ∃ G, IsGoodGeneratorFamily C X g l ν G := Iff.rfl

def HasAdmissibleGenerators (m : ℕ → ℕ) : Prop := ∃ G, IsGoodGeneratorFamily C X g l ν G ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
  ∀ (q : F) (v : AbsoluteValue Qbar ℝ), TangentFrame.IsCompatible6 v l → l q < 1 → (∀ a, l a < 1 → l a ≤ l q) →
    WronskianProductCoordinateBounds v X n₀ n₁ G (up q) ν m

def SpreadPenaltyBound (J : ℕ) (y : ℝ) : Prop := 2 * g - 2 ≤ y ∨ ∃ κ : SpreadIndex g J, HasAdmissibleGenerators C X g l κ.ν κ.m ∧ κ.rescalingBound ≤ y

end

def UniformWeightedVolumeBound : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F Qbar] [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K]
    (C : GaloisEquivariantPlaneModel F K n), finrank ℚ F ≤ d → genus2 Qbar K = g → ∃ (Y : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (V : ℝ),
      SectionPairData C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ HodgeIndexProperty Y b g ((N₀ + 1) ^ 2) V ∧ ForallNumberField fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          IsInBaseField F ≤ IsInBaseField E → (∀ l, SpreadPenaltyBound C Y g l J (R l)) →
          LinearIndependent Qbar f → Submodule.span Qbar (.range f) = Y.R m 0 → AdmissibleLocalBasisMatrices C Y m f γ γ' →
            determinantNorm γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * logAbsNorm l) + (2 * g - 2 + ε) * logAbsDiscriminant2 F) / finrank ℚ F + ε * C.H) + A)

end ArithmeticCore.BogomolovMiyaokaYauTheory
