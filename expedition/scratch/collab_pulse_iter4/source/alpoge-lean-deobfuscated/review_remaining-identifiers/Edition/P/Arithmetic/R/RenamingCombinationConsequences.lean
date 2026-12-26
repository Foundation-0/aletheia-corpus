/- Reading edition
Derives a consequence of the prime power combination bounds using the assumed incidence,
movement and composition laws, then supplies it under additional hypotheses.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.C.ConeGenerationAndReduction

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.RenamingCombinationConsequences
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

theorem of_combination_bounds_and_renaming (hV : wittCoordinateLaws) (hApprox76 : PrimePowerCombinationBounds) : RenamingCombinationConsequences := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hComponent, -, -, -, hAdditionalComponent, hNextComponent, -, -, -, -, -, -, -,
      hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz hPiSpec hp
  have hzNonneg : 0 ≤ z α := S.hNonnegSq _ hz
  obtain ⟨g, hg⟩ := hComponent (Z α) (z α) π hPiSpec hzNonneg
  obtain ⟨fL, lL, hfL, hL⟩ := S.lift_spec3 (z α) hz j
  obtain ⟨y, hyMem, hApprox, ny, ly⟩ := FiltrationApproximation.exists_finite_approx_smul d (fL.actOn g) ξ
  refine ⟨y, hyMem, ly _ (FiltrationApproximation.isIntegerStep_actOn lL g), ?_, ?_⟩
  · rw [d.D_actOn g fL] at hApprox
    exact hApprox.trans (mul_le_mul_of_nonneg_left hfL ξ.coe_nonneg)
  intro P hP E hE
  have hPAux := S.scheme_tensor_admissible P hP
  obtain ⟨standardEnv, hENonneg, hLocalBound⟩ := hL P hP
  have loc : Loc (PrimeCoordinates.centeredCoord (z α) 0) := ⟨_, PrimeCoordinates.centeredCoord_dependsOn_singleton (z α) 0⟩
  have h1 := hNextComponent _ _ _ _ hENonneg (fun _ => loc) g
  have hoff : IsAdapted (renameFamily2 g fun _ : Unit => PrimeCoordinates.centeredCoord (z α) 0) (fun _ : Unit => Z α) π := by
    unfold IsAdapted renameFamily2
    simpa using hg
  have hOffComp := hAdditionalComponent _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (TaggedLimits.only α)
  have hUnitRename := hApprox76 S (fun _ : Unit => Z α) P (fun u => rename2 g (standardEnv u)) (E ∘ TaggedLimits.only α)
      (S.scale25 + π) p
    (Pi.single ((), j) 1) hP hOffComp h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at hUnitRename
  have hSmulZeta : g • S.ζ P standardEnv (Pi.single ((), j) 1) =
      S.ζ P (fun u => rename2 g (standardEnv u)) (Pi.single ((), j) 1) :=
    hPAux.hEquivariant standardEnv _ g hENonneg.1
  have hZetaOnly : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ TaggedLimits.only α) (Pi.single ((), j) 1) :=
    TaggedLimits.zeta_single hPAux hE.1 (α, j) 1
  have hZetaSmul : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← hPAux.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.reduceFiltration P (ξ • A.toEquivariantModel.actOn g (S.lift (z α) j)) =
      ξ • (A.res P).actOn g (A.reduceFiltration P (S.lift (z α) j)) := by
    rw [ArithmeticModel.reduce_smul, ArithmeticModel.reduce_action]
  have t1 : dist (A.reduceFiltration P y) (A.reduceFiltration P (ξ • A.toEquivariantModel.actOn g (S.lift (z α) j))) ≤ 2 :=
    ((ArithmeticModel.lipschitz_reduce P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).actOn g (A.reduceFiltration P (S.lift (z α) j)))
      (g • S.ζ P standardEnv (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [EquivariantModel.smul_eq_actOn, ((A.res P).isometry_actOn g).dist_eq]
    exact hLocalBound
  have t2 : dist ((A.res P).actOn g (A.reduceFiltration P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤
      S.eL + S.entropyErrorBound (S.scale25 + π + p) := by
    rw [hZetaOnly]
    calc _ ≤ dist ((A.res P).actOn g (A.reduceFiltration P (S.lift (z α) j)))
          (g • S.ζ P standardEnv (Pi.single ((), j) 1)) +
          dist (g • S.ζ P standardEnv (Pi.single ((), j) 1))
              (S.ζ P (E ∘ TaggedLimits.only α) (Pi.single ((), j) 1)) :=
          dist_triangle _ _ _
      _ ≤ S.eL + S.entropyErrorBound (S.scale25 + π + p) := by
          exact add_le_add iso (by rw [hSmulZeta]; exact hUnitRename)
  calc dist (A.reduceFiltration P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P (ξ • A.toEquivariantModel.actOn g (S.lift (z α) j))) +
        dist (A.reduceFiltration P (ξ • A.toEquivariantModel.actOn g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) :=
        dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.entropyErrorBound (S.scale25 + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, hZetaSmul, MetricCone.dist_smul_smul]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.entropyErrorBound (S.scale25 + π + p)) + 2 := by ring

theorem renaming_consequence_of_bounds : SingleWeightTransferReduction := fun hV _ hApprox76 _ => of_combination_bounds_and_renaming hV hApprox76

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.RenamingCombinationConsequences
