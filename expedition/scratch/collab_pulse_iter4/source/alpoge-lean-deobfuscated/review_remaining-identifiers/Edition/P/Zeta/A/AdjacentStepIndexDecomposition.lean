/- Reading edition
Decomposes hybrid gather indices into the active position, its successor, and spectator
positions, defines the corresponding variable tuples and upper band endpoint, and proves
pointwise evaluation identities.
-/

module

public import P.Zeta.H.HybridGatherDefinitionAndEndpoint

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L}

abbrev Spec (k r : ℕ) : Type := Fin k ⊕ Fin (r - k - 1)

def gatherIndex (k r : ℕ) : Option (Spec k r ⊕ Unit) → ℕ
  | none => k
  | some (.inr _) => k + 1
  | some (.inl (.inl i)) => i
  | some (.inl (.inr i)) => k + (i + 2)

def hybridCoordinate (F : E.DescentStepData) (k j : ℕ) : SampleDomain → ResidueVector E.w.D (F.S.N j) :=
  if j < k then F.X.X' j else F.X.X j

abbrev SpecTuple (F : E.DescentStepData) (k : ℕ) : Type :=
  ((i : Fin k) → ResidueVector E.w.D (F.S.N i)) × ((i : Fin (F.S.r - k - 1)) → ResidueVector E.w.D (F.S.N (k + (i + 2))))

def T₀ (F : E.DescentStepData) (k : ℕ) : SampleDomain → SpecTuple F k :=
  fun ω => ((fun i => F.X.X' i ω), fun i => F.X.X (k + (i + 2)) ω)

def AlgNumbers (F : E.DescentStepData) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : ℕ := F.S.N (gatherIndex k F.S.r (some γ))

instance instNeZeroSpecMod (F : E.DescentStepData) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : NeZero (AlgNumbers F k γ) := by
  unfold AlgNumbers; infer_instance

def remainingFamily (F : E.DescentStepData) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : SampleDomain → ResidueVector E.w.D (AlgNumbers F k γ) :=
  hybridCoordinate F k (gatherIndex k F.S.r (some γ))

def intStep (F : E.DescentStepData) (k : ℕ) : Option (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun p => F.e (gatherIndex k F.S.r p.1) p.2

def bandUpper (E : ZeroDensityData2 L) (i : ℕ) : ℝ := E.g.β * Real.exp ((((i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)

theorem reindex_le_depth (F : E.DescentStepData) {k : ℕ} (hk : k < F.r) (α : Option (Spec k F.S.r ⊕ Unit)) :
    gatherIndex k F.S.r α ≤ F.r := by
  have hr := F.r_eq
  rcases α with _ | ((i | i) | u)
  · exact hk.le
  · have := i.isLt; simp only [gatherIndex]; omega
  · have := i.isLt; simp only [gatherIndex]; omega
  · simp only [gatherIndex]; omega

theorem hybrid_coordinate_self (F : E.DescentStepData) (k : ℕ) : hybridCoordinate F k k = F.X.X k := by
  simp [hybridCoordinate]

theorem hybridVar_succ_self (F : E.DescentStepData) (k : ℕ) : hybridCoordinate F (k + 1) k = F.X.X' k := by
  simp [hybridCoordinate]

theorem hybridVar_succ_some (F : E.DescentStepData) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) :
    hybridCoordinate F (k + 1) (gatherIndex k F.S.r (some γ)) = hybridCoordinate F k (gatherIndex k F.S.r (some γ)) := by
  rcases γ with (i | i) | u
  · have h1 : (i : ℕ) < k := i.isLt
    have h2 : (i : ℕ) < k + 1 := by omega
    simp only [gatherIndex, hybridCoordinate, h1, h2, if_true]
  · have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
    have h2 : ¬ k + ((i : ℕ) + 2) < k + 1 := by omega
    simp only [gatherIndex, hybridCoordinate, h1, h2, if_false]
  · have h1 : ¬ k + 1 < k := by omega
    have h2 : ¬ k + 1 < k + 1 := by omega
    simp only [gatherIndex, hybridCoordinate, h1, h2, if_false]

theorem otherVar_inr (F : E.DescentStepData) (k : ℕ) : remainingFamily F k (.inr ()) = F.X.X (k + 1) := by
  have h1 : ¬ k + 1 < k := by omega
  simp only [remainingFamily, gatherIndex, hybridCoordinate, h1, if_false] <;> rfl

theorem otherVar_inl_inl (F : E.DescentStepData) (k : ℕ) (i : Fin k) : remainingFamily F k (.inl (.inl i)) = F.X.X' i := by
  have h1 : (i : ℕ) < k := i.isLt
  simp only [remainingFamily, gatherIndex, hybridCoordinate, h1, if_true] <;> rfl

theorem otherVar_inl_inr (F : E.DescentStepData) (k : ℕ) (i : Fin (F.S.r - k - 1)) :
    remainingFamily F k (.inl (.inr i)) = F.X.X (k + ((i : ℕ) + 2)) := by
  have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
  simp only [remainingFamily, gatherIndex, hybridCoordinate, h1, if_false] <;> rfl

end ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep

end
