/- Reading edition
Builds graded families by averaging chart data over admissible lattice points, lifting and
restricting moduli via shifted sums, and proves balanced projections and stable normalized
norms on nondegenerate inputs.
-/

module

public import P.Zeta.A.ActionCloseness
public import P.Zeta.G.GradedFamilyProjection
public import P.ZeroEstimates.P.ProportionalPairsAndIntegerMatrixData
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.PrimeCoordinates.C.CutOutWeightProjections
public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy
public import P.Zeta.R.RenamingEquivarianceOfGradedFibres
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.R.RenamingGroupFixedProjection
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
import P.PrimeCoordinates.H.HyperplaneElementsAndSupports
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.Auxiliary.E.EquivariantModelPermutationAction
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.Zeta.G.GradedFamilyConstructionsPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace TransferCertificate


section SaturatedFiltration

def chartMatrix (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -a; 0, 1]

theorem det_chart_matrix (a : ℤ) : (chartMatrix a).det = 1 := by
  simp [chartMatrix, Matrix.det_fin_two]

theorem pairwise_chart_det_ne_zero {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) :
    Pairwise fun v v' => chartMatrix (ν v) 0 0 * chartMatrix (ν v') 0 1 - chartMatrix (ν v) 0 1 * chartMatrix (ν v') 0 0 ≠ 0 := by
  intro v v' h
  have h' := hν.ne h
  simp [chartMatrix]
  omega

def admissiblePoint {k : ℕ} (ν : Fin k → ℤ) (pt : ℤ × ℤ) : Prop :=
  Int.gcd pt.1 pt.2 = 1 ∧ ∀ v, pt.1 - ν v * pt.2 ≠ 0

variable {Γ : Type} [Fintype Γ] {k : ℕ}

def truncatedChartData {ν : Fin k → ℤ} (hν : Function.Injective ν) (t : ℝ≥0) (R : ℕ) (z : Fin k → StructuralData w Γ)
    (X : SampleDomain → Γ) : LocalModels.Data2 w.A.M k :=
  gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
    (fun v => LocalModels.normalizeTrunc R (t • (z v).Y X)) R (fun v => LocalModels.boundedBy_rounded_truncation R _)

def averagedFiberValue {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → StructuralData w Γ) (X : SampleDomain → Γ) : w.A.M.F :=
  ((k : ℝ≥0) * t)⁻¹ • ((truncatedChartData hν t R z X).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2

theorem averagedFiberValue_eqv {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → StructuralData w Γ) : Eqv (averagedFiberValue hν pt t R z) := by
  intro g X hX
  have h : ∀ v, t • (z v).Y (rename2 g X) = g • (t • (z v).Y X) := fun v => by
    rw [← (z v).eqv g X hX]
    exact (smul_comm g t _).symm
  simp only [averagedFiberValue, truncatedChartData]
  rw [smul_comm g, RenamingEquivariance.centered_fiber_smul_comm]
  simp only [h]

theorem averagedFiberValue_firstMoment_eq_zero {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) : (averagedFiberValue hν pt t R z X).mean2 = 0 := by
  simp only [averagedFiberValue]
  rw [Filtration2.degree_smul, Filtration2.degree_truncation (mass_sub_eq_one w.A), mul_zero]

theorem averagedFiberValue_fixedByStabilizer {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) : Invariant2 X (averagedFiberValue hν pt t R z X) :=
  (averagedFiberValue_eqv hν pt t R z).perm_apply_eq_of_fixes_torsion hX

def averagedStructuralData {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → StructuralData w Γ) : StructuralData w Γ where
  Y := averagedFiberValue hν pt t R z
  eqv := averagedFiberValue_eqv hν pt t R z
  mean := averagedFiberValue_firstMoment_eq_zero hν pt t R z
  fix := averagedFiberValue_fixedByStabilizer hν pt t R z

end SaturatedFiltration

section AuxiliaryLemmas9

variable {Γ Θ targetType : Type} [Fintype Γ] [Fintype Θ] [Fintype targetType]

def doubleReweightAndCut (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → targetType) (y : StructuralData w Γ) : StructuralData w Γ :=
  cutOutInWeight ρ (reweight ρ ψ (reweight ρ φ y))

end AuxiliaryLemmas9

section PrimeParameters3

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

theorem shiftAdd_isBalanced2 :
    isBalancedMap fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => liftAdd a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // liftAdd a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [liftAdd]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [liftAdd] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem shiftAdd_swap_isBalanced :
    isBalancedMap fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => liftAdd a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // liftAdd a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [liftAdd]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [liftAdd] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem liftedFamily_eqv (θ : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α))) :
    Eqv fun V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) =>
      y.Y (fun o => liftAdd (V o).1 (V o).2) ⊞₂ θ • partitionValue w.A.toEquivariantModel fun o => (V o).2 := by
  intro g V hV
  have hu : Uniform2 fun o => liftAdd (V o).1 (V o).2 := hV.comp shiftAdd_isBalanced2
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [smul_box2, smul_comm, smul_partitionElement g hL, y.eqv g _ hu]
  rfl

theorem liftedFamily_firstMoment_eq_zero (θ : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α)))
    (V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : Uniform2 V) :
    (y.Y (fun o => liftAdd (V o).1 (V o).2) ⊞₂ θ • partitionValue w.A.toEquivariantModel fun o => (V o).2).mean2 = 0 := by
  have hu : Uniform2 fun o => liftAdd (V o).1 (V o).2 := hV.comp shiftAdd_isBalanced2
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [Filtration2.degree_box, Filtration2.degree_smul, y.mean _ hu, partitionElement_firstMoment_zero _ hL, mul_zero, add_zero]

theorem liftedFamily_fixedByStabilizer (θ : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α)))
    (V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : Uniform2 V) :
    Invariant2 V (y.Y (fun o => liftAdd (V o).1 (V o).2) ⊞₂ θ • partitionValue w.A.toEquivariantModel fun o => (V o).2) := by
  have hu : Uniform2 fun o => liftAdd (V o).1 (V o).2 := hV.comp shiftAdd_isBalanced2
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : Invariant2 V (y.Y fun o => liftAdd (V o).1 (V o).2) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : Invariant2 V (partitionValue w.A.toEquivariantModel fun o => (V o).2) :=
    (partitionElement_fixedByStabilizer hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [smul_box2, smul_comm, h₁ g hg, h₂ g hg]

def liftModulusFamily (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : StructuralData w (∀ α, ZMod (q α))) :
    StructuralData w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  Y V := y.Y (fun o => liftAdd (V o).1 (V o).2) ⊞₂ θ • partitionValue w.A.toEquivariantModel fun o => (V o).2
  eqv := liftedFamily_eqv θ y
  mean := liftedFamily_firstMoment_eq_zero θ y
  fix := liftedFamily_fixedByStabilizer θ y

def changeModulus (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : StructuralData w (∀ α, ZMod (q α))) :
    StructuralData w (∀ α, ZMod (q α)) :=
  push (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' y))

theorem swapLiftedFamily_eqv (ρ : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α))) :
    Eqv fun V : SampleDomain → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) =>
      y.Y (fun o => liftAdd (V o).2 (V o).1) ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => (V o).2 := by
  intro g V hV
  have hu : Uniform2 fun o => liftAdd (V o).2 (V o).1 := hV.comp shiftAdd_swap_isBalanced
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [smul_box2, smul_comm, smul_partitionElement g hL, y.eqv g _ hu]
  rfl

theorem swapLiftedFamily_firstMoment_eq_zero (ρ : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α)))
    (V : SampleDomain → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : Uniform2 V) :
    (y.Y (fun o => liftAdd (V o).2 (V o).1) ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => (V o).2).mean2 = 0 := by
  have hu : Uniform2 fun o => liftAdd (V o).2 (V o).1 := hV.comp shiftAdd_swap_isBalanced
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [Filtration2.degree_box, Filtration2.degree_smul, y.mean _ hu, partitionElement_firstMoment_zero _ hL, mul_zero, add_zero]

theorem swapLiftedFamily_fixedByStabilizer (ρ : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α)))
    (V : SampleDomain → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : Uniform2 V) :
    Invariant2 V (y.Y (fun o => liftAdd (V o).2 (V o).1) ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => (V o).2) := by
  have hu : Uniform2 fun o => liftAdd (V o).2 (V o).1 := hV.comp shiftAdd_swap_isBalanced
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : Invariant2 V (y.Y fun o => liftAdd (V o).2 (V o).1) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : Invariant2 V (partitionValue w.A.toEquivariantModel fun o => (V o).2) :=
    (partitionElement_fixedByStabilizer hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [smul_box2, smul_comm, h₁ g hg, h₂ g hg]

def swapLiftModulusFamily (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : StructuralData w (∀ α, ZMod (q α))) :
    StructuralData w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y V := y.Y (fun o => liftAdd (V o).2 (V o).1) ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => (V o).2
  eqv := swapLiftedFamily_eqv ρ y
  mean := swapLiftedFamily_firstMoment_eq_zero ρ y
  fix := swapLiftedFamily_fixedByStabilizer ρ y

def restrict2 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : StructuralData w (∀ α, ZMod (q α))) :
    StructuralData w (∀ α, ZMod (q' α)) :=
  push (swapLiftModulusFamily ρ q' y)

end PrimeParameters3

section Relations

variable {Γ : Type} [Fintype Γ]

def ControlledApprox (y y' : StructuralData w Γ) (e : ℝ) : Prop := ∀ X : SampleDomain → Γ, Uniform2 X → dist (y.Y X) (y'.Y X) ≤ e

def HasUniformPathApproximation (y : StructuralData w Γ) (R D o : ℝ) : Prop := ∀ X : SampleDomain → Γ, Uniform2 X → w.PathApproximation (y.Y X) R D o

def HasUniformBoundedApproximation (y : StructuralData w Γ) (R o : ℝ) : Prop :=
  ∀ X : SampleDomain → Γ, Uniform2 X → ∃ u : w.A.M.F, IsBoundedBy u R ∧ dist u (y.Y X) ≤ o

def AsympMonotone (y : StructuralData w Γ) (S Λ e : ℝ) : Prop :=
  ∀ X X' : SampleDomain → Γ, Uniform2 X → Uniform2 X' → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → prob (fun o => X o ≠ X' o) ≤ τ →
    dist (y.Y X) (y.Y X') ≤ e + Λ * hKBound6 τ S

end Relations


section Laws

variable {Γ Γ' Φ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ]

theorem uniform_fibers_equiv (e : Γ' ≃ Γ) : isBalancedMap e := by
  intro c
  have h1 : Nat.card {a // e a = c} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨e.symm c, e.apply_symm_apply c⟩, fun x =>
      Subtype.ext ((e.symm_apply_apply x.1).symm.trans (congrArg e.symm x.2))⟩
  rw [h1, one_mul, Fintype.card_congr e]

theorem snd_isBalanced : isBalancedMap (Prod.snd : Φ × Γ → Γ) := by
  intro c
  have e : {a : Φ × Γ // a.2 = c} ≃ Φ :=
    { toFun := fun a => a.1.1
      invFun := fun x => ⟨(x, c), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem fst_isBalanced : isBalancedMap (Prod.fst : Γ × Φ → Γ) := by
  intro c
  have e : {a : Γ × Φ // a.1 = c} ≃ Φ :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c, x), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem push_apply_of_nondegenerate_pair (y : StructuralData w (Γ × Φ)) (X : SampleDomain → Γ) (U : SampleDomain → Φ) (h : Uniform2 (pair2 X U)) :
    (push y).Y X = stabilizerProj X (y.Y (pair2 X U)) :=
  pushY_eq y X U h

theorem normFromZero_eq_of_nondegenerate (y : StructuralData w Γ) (X X' : SampleDomain → Γ) (hX : Uniform2 X) (hX' : Uniform2 X') :
    norm2 (y.Y X) = norm2 (y.Y X') := by
  obtain ⟨g, hg⟩ := EventMeasure.exists_rename_of_nondegenerate hX hX'
  rw [← hg, ← y.eqv g X hX]
  have hip : pairing2 (g • y.Y X) (g • y.Y X) = pairing2 (y.Y X) (y.Y X) := inner_smul_smul2 g _ _
  have hsq : ∀ x : w.A.M.F, pairing2 x x = norm2 x ^ 2 := fun x => by
    simp only [pairing2, dist_self]; ring
  rw [hsq, hsq] at hip
  exact ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hip).symm

open Classical in
def familyNorm (y : StructuralData w Γ) : ℝ := if h : ∃ X : SampleDomain → Γ, Uniform2 X then norm2 (y.Y h.choose) else 0

theorem unselectedFactor_eq_normFromZero (y : StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) : familyNorm y = norm2 (y.Y X) := by
  have hex : ∃ X : SampleDomain → Γ, Uniform2 X := ⟨X, hX⟩
  rw [familyNorm, dif_pos hex]
  exact normFromZero_eq_of_nondegenerate y _ _ hex.choose_spec hX

end Laws

end TransferCertificate

end ZetaTheory
