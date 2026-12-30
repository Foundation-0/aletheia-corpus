import AbcConjecture.NumberFields.Effective.Fiber.StatementImplications

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Fiber.FiberCurveBound.Datum
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep AbcNumberFields.E.Fiber

theorem offNodesOfAdmissible_holds : OffNodesOfAdmissible := by
  intro A σ _ _ Z α γ y ρ k H N π' F s hs
  obtain ⟨-, h2, hN⟩ := hs
  refine ⟨fun e => h2 (by simpa [qq] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.E.g v = intCastMatrix₂ ℚ (FiberClasses.node (N v)) := by rw [F.E.cast v, F.gz v]
  have hl := FiberClasses.lin_node F.E.toData hg s.1 s.2
  change F.E.toData.lin v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [hl]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

theorem offNodesOfAdmissibleOf_holds : OffNodesOfAdmissibleOf := fun _ _ _ => offNodesOfAdmissible_holds

theorem variableShear_one_zero {σ : Type} [DecidableEq σ] (Z : σ → IVar) (α γ : σ) : variableShear Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h; simp [variableShear]
  · simp [variableShear, Function.update_of_ne h]

theorem existsDatum (hV : VarTop) : ExistsDatum := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hMono, hShr, hEx⟩ := hV
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle hH hfin hint
  classical
  have key : ∀ v, ∃ g : GG, Off (mvF g Z) (variableShear Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ - z α)) := by
    intro v
    have h1 := hShr Z z π hC α γ hαγ (N v)
    have hNv : |((N v : ℤ) : ℝ)| ≤ (H : ℝ) := by
      have := hle v
      exact_mod_cast this
    have hexp := Real.exp_pos (z γ - z α)
    have h2 := hMono _ z _ (π + 2 * H * Real.exp (z γ - z α)) h1
      (by nlinarith [mul_le_mul_of_nonneg_right hNv hexp.le])
    obtain ⟨g, hg⟩ := hEx Z _ z π _ hC h2
    refine ⟨g, ?_⟩
    convert hg using 1
    ring
  choose g0 hg0 using key
  let g : Fin k → GG := fun v => if N v = 0 then 1 else g0 v
  have hb : ∀ v, (N v).natAbs ≤ H := fun v => by
    have := hle v
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  let E : Arith.IntegerNodeData A k :=
    { g := fun v => intCastMatrix₂ ℚ (FiberClasses.node (N v))
      det := fun v => by simp [intCastMatrix₂, Matrix.det_fin_two]
      apart := fun v w hvw e => hvw (hinj (by
        simp [intCastMatrix₂] at e
        first | exact_mod_cast e.symm | exact_mod_cast e))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => TameOperations.intLab_mv (A := A.toLeveledPartitionPartyModel) hint (g v)
      gz := fun v => FiberClasses.node (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.mv (g v)
      H := H
      bound := fun v => by
        unfold supNorm
        refine Finset.sup_le fun p _ => ?_
        have h1 := hb v
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [FiberClasses.node, Int.natAbs_neg] <;> omega }
  refine ⟨⟨g, fun v h => if_pos h, fun v => ?_, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hinj, hle⟩⟩
  by_cases h : N v = 0
  · have e : g v = 1 := if_pos h
    have h0 : 0 ≤ 2 * π + 2 * H * Real.exp (z γ - z α) :=
      le_trans (by simp only [pr]; exact MeasureTheory.measureReal_nonneg) (hg0 v)
    rw [e, h, variableShear_one_zero]
    change pr (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
    simpa [pr] using h0
  · have e : g v = g0 v := if_neg h
    rw [e]
    exact hg0 v

theorem existsDatum_of : ExistsDatum_of := fun hV _ _ => existsDatum hV

end AbcNumberFields.E.Fiber.FiberCurveBound.Datum
