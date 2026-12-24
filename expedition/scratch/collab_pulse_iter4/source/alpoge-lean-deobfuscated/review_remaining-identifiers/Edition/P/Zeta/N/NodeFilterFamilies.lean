/- Reading edition
Defines row transforms by reversal or binomial matrices, prefix restrictions, filter sums
over prefix partitions with their equivariance, mean and fixedness, and a three-node
combination of scaled families.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.B.BinomialShellPointDefinitions
import P.ZeroEstimates.C.CenteredFiltrationsAndAdjustedCostBounds
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

variable {w : ZeroEstimates.Setup2}

def rowTransform {m : ℕ} : IntegralProjectivePoint → (Fin (m + 1) → ℤ) → Fin (m + 1) → ℤ
  | none, Z => Z ∘ Fin.rev
  | some v, Z => binomialMatrix v Z

def prefixRows {Φ : Type} {m : ℕ} (v : IntegralProjectivePoint) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) :
    Φ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => rowTransform v (fun l => x (p.1, l)) p.2

section AuxLemmas3

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def filterSum (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : SampleDomain → Γ) : w.A.M.F :=
  coneSum (Finset.range m) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o))

theorem filterSum_eqv (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ) : Eqv (filterSum (w := w) v T) := by
  intro g X hX
  simp only [filterSum]
  rw [smul_finset_box_sum]
  exact finsetBoxSum_congr fun i _ => smul_partitionElement g (hX.1.comp fun x => prefixRows v i (T x))

theorem filterSum_mean (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    (filterSum (w := w) v T X).mean2 = 0 := by
  simp only [filterSum]
  rw [ZeroEstimates.firstMoment_finsetBoxSum]
  exact Finset.sum_eq_zero fun i _ =>
    (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted (hX.1.comp fun x => prefixRows v i (T x)))).1

theorem fixed_boxSum2 {Δ τ : Type} {Z : SampleDomain → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, Invariant2 Z (u i)) : Invariant2 Z (coneSum s u) := by
  intro g hg
  rw [smul_finset_box_sum]
  exact finsetBoxSum_congr fun i hi => hu i hi g hg

theorem filterSum_fixed (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    Invariant2 X (filterSum (w := w) v T X) := by
  simp only [filterSum]
  exact fixed_boxSum2 _ fun i _ => (partitionElement_fixedByStabilizer (hX.1.comp fun x => prefixRows v i (T x))).mono
    fun ω ω' h => congrArg (fun x => prefixRows v i (T x)) h

def filterFamily (m : ℕ) (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ) : StructuralData w Γ where
  Y := filterSum v T
  eqv := filterSum_eqv v T
  mean := filterSum_mean v T
  fix := filterSum_fixed v T

end AuxLemmas3

section ScaleEstimates3

variable {Γ : Type} [Fintype Γ]

def nodeChoices : Fin 3 → IntegralProjectivePoint := ![none, some (-2), some (-1)]

def nodeWeight : IntegralProjectivePoint → ℝ≥0
  | none => 4
  | some _ => 3

theorem three_injective : Function.Injective (![0, 1, 2] : Fin 3 → ℤ) := by
  unfold Function.Injective
  decide

def combineNodes (ϖ : ℝ≥0) (R : ℕ) (z : IntegralProjectivePoint → StructuralData w Γ) : StructuralData w Γ :=
  StructuralData.smul 3 (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (z (nodeChoices i)))

end ScaleEstimates3

end ZetaTheory.Filter
