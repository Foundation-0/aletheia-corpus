import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Places.Words

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Rep.RepresentativeProofs.KOne
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep

theorem kOne (hV : VarTop) (hZN : ZetaNear) : KOne := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hSEM, -, -, -, hOff, hMv, -, -, -, -, -, -, -, hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz hZ hp
  have hz0 : 0 ≤ z α := S.sizes_nonneg _ hz
  obtain ⟨g, hg⟩ := hSEM (Z α) (z α) π hZ hz0
  obtain ⟨fL, lL, dL, hL⟩ := S.liftConditions (z α) hz j
  obtain ⟨y, fy, dy, ny, ly⟩ := TameOperations.exists_smul d (fL.mv g) ξ
  refine ⟨y, fy, ly _ (TameOperations.intLab_mv lL g), ?_, ?_⟩
  · rw [d.D_mv g fL] at dy
    exact dy.trans (mul_le_mul_of_nonneg_left dL ξ.coe_nonneg)
  intro P hP E hE
  have hZP := S.isZeta P hP
  obtain ⟨E0, hE0, dE0⟩ := hL P hP
  have loc : Loc (JetTheory.sized (z α) 0) := ⟨_, JetTheory.dependsOn_sized (z α) 0⟩
  have h1 := hMv _ _ _ _ hE0 (fun _ => loc) g
  have hoff : Off (mvF g fun _ : Unit => JetTheory.sized (z α) 0) (fun _ : Unit => Z α) π := by
    unfold Off mvF
    simpa using hg
  have h1' := hOff _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (ZetaClasses.only α)
  have near := hZN S (fun _ : Unit => Z α) P (fun u => variableMap₂ g (E0 u)) (E ∘ ZetaClasses.only α) (S.πL + π) p
    (Pi.single ((), j) 1) hP h1' h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at near
  have eq1 : g • S.ζ P E0 (Pi.single ((), j) 1) = S.ζ P (fun u => variableMap₂ g (E0 u)) (Pi.single ((), j) 1) :=
    hZP.equi E0 _ g hE0.1
  have zs : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ ZetaClasses.only α) (Pi.single ((), j) 1) :=
    ZetaClasses.zeta_single hZP hE.1 (α, j) 1
  have sm : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← hZP.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.reduceFiltration P (ξ • A.toLeveledPartitionPartyModel.mv g (S.lift (z α) j)) =
      ξ • (A.res P).mv g (A.reduceFiltration P (S.lift (z α) j)) := by
    rw [Arith.reduceFil_smul, Arith.reduceFil_move]
  have t1 : dist (A.reduceFiltration P y) (A.reduceFiltration P (ξ • A.toLeveledPartitionPartyModel.mv g (S.lift (z α) j))) ≤ 2 :=
    ((Arith.lipschitz_reduceFil P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).mv g (A.reduceFiltration P (S.lift (z α) j))) (g • S.ζ P E0 (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [LeveledPartitionPartyModel.smul_def, ((A.res P).isometry_mv g).dist_eq]
    exact dE0
  have t2 : dist ((A.res P).mv g (A.reduceFiltration P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤
      S.eL + S.fano (S.πL + π + p) := by
    rw [zs]
    calc _ ≤ dist ((A.res P).mv g (A.reduceFiltration P (S.lift (z α) j))) (g • S.ζ P E0 (Pi.single ((), j) 1)) +
          dist (g • S.ζ P E0 (Pi.single ((), j) 1)) (S.ζ P (E ∘ ZetaClasses.only α) (Pi.single ((), j) 1)) :=
          dist_triangle _ _ _
      _ ≤ S.eL + S.fano (S.πL + π + p) := by
          exact add_le_add iso (by rw [eq1]; exact near)
  calc dist (A.reduceFiltration P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P (ξ • A.toLeveledPartitionPartyModel.mv g (S.lift (z α) j))) +
        dist (A.reduceFiltration P (ξ • A.toLeveledPartitionPartyModel.mv g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) :=
        dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.fano (S.πL + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, sm, HCone.dist_smul]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.fano (S.πL + π + p)) + 2 := by ring

theorem kOne_of : KOne_of := fun hV _ hZN _ => kOne hV hZN

end AbcNumberFields.E.Rep.RepresentativeProofs.KOne
