/- Reading edition
Combines distance bounds for joins and meets with the relative valuation formula for
comparable elements to obtain a lattice expression estimate.
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (CoordIndex)

section LatticeProperties
variable {L : Type} [CompleteValuedLattice L]

private theorem dist_sup_sup_le (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊔ b) (a' ⊔ b') ≤ ValuedLattice.dist2 a a' + ValuedLattice.dist2 b b' := by
  have h := ValuedLattice.valDist_sup_le b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [ValuedLattice.valDist_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), ValuedLattice.valDist_sup_le a a' b]

private theorem dist_inf_inf_le (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊓ b) (a' ⊓ b') ≤ ValuedLattice.dist2 a a' + ValuedLattice.dist2 b b' := by
  have h := ValuedLattice.valDist_inf_le b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [ValuedLattice.valDist_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), ValuedLattice.valDist_inf_le a a' b]

private theorem dist_eq_rel_of_le {a b : L} (h : b ≤ a) : ValuedLattice.dist2 a b = ValuedLattice.rel a b := by
  rw [ValuedLattice.valDist_eq_rel_add_rel, ValuedLattice.rel_eq_zero_of_le h, add_zero]

end LatticeProperties

theorem liftWordBounds : exprBoundReduction := by
  intro _ len eventuallyLowGapTop hEventualGap p _ ι _ _ dep n a e σ S K hK
  obtain ⟨hK0, hRatioBound, -⟩ := eventuallyLowGapTop p ι dep n a e σ S
  have hb : (1 : ℝ) ≤ Fintype.card (CoordIndex dep) := by exact_mod_cast S.sizes.blocks
  have hσ : 0 < σ := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
    have ha : (3 : ℝ) ≤ a := S.sizes.tail.1
    have he : 0 < e := S.sizes.eBounds.1
    refine lt_of_lt_of_le ?_ S.sizes.hLogLarge
    have : (0 : ℝ) < Fintype.card (CoordIndex dep) := by linarith
    have : (0 : ℝ) < n := by linarith
    have : (0 : ℝ) < a := by linarith
    positivity
  set P := gridCorner (Fintype.card (CoordIndex dep)) n a e σ
  set b : ℝ := (Fintype.card (CoordIndex dep) : ℝ)
  set η : ℝ := 1 / (4 * σ)
  set e₀ : ℝ := (18 / 5 * b + 3 / 4) / σ
  have hη : 0 ≤ η := by positivity
  have he₀ : 0 ≤ e₀ := by positivity
  have hCoordBounds : ∀ leftElement depth4, S.X.exceptionalCell P ≤ leftElement → S.X.exceptionalCell P ≤ depth4 →
      leftElement ≤ S.X.M P → depth4 ≤ S.X.M P →
      ValuedLattice.rel (S.Z.L.lift (leftElement ⊔ depth4)) (S.Z.L.lift leftElement ⊔ S.Z.L.lift depth4) ≤ 2 * η :=
    fun leftElement depth4 hx hy hxUpper4 hyUpper2 =>
    ((len p (CoordIndex dep) _ S.Ω S.Z.N _ η _ S.X.toGeometricPoint2 P S.Z.G (scaledCoord2 p) S.Z.L leftElement depth4 hxUpper4).1
      (hK0.trans hx) (hK0.trans hy) hyUpper2).2
  have key : ∀ x : LatticeExpression (Constraint ι (ι → ℤ)), x.everyAtom Admissible3 →
      (S.X.exceptionalCell P ≤ x.eval (initialNodeLabel S.X.toGeometricPoint2 P) ∧
          x.eval (initialNodeLabel S.X.toGeometricPoint2 P) ≤ S.X.M P) ∧
      x.eval S.Z.transportModel ≤ S.Z.L.lift (x.eval (initialNodeLabel S.X.toGeometricPoint2 P)) ∧
      ValuedLattice.dist2 (S.Z.L.lift (x.eval (initialNodeLabel S.X.toGeometricPoint2 P))) (x.eval S.Z.transportModel) + 2 * η ≤
        (e₀ + 2 * η) * atomCount x := by
    intro x hx
    induction x with
    | atom l =>
      have hl : S.X.exceptionalCell P ≤ initialNodeLabel S.X.toGeometricPoint2 P l ∧
          initialNodeLabel S.X.toGeometricPoint2 P l ≤ S.X.M P := by
        cases l <;> exact ⟨le_sup_right, sup_le inf_le_left hRatioBound⟩
      refine ⟨hl, ?_⟩
      cases l with
      | t z T θ =>
        obtain ⟨hle, hrel⟩ := hEventualGap p ι dep n a e σ S z T θ hx
        refine ⟨hle, ?_⟩
        simp only [LatticeExpression.eval, atomCount, Nat.cast_one, mul_one]
        rw [dist_eq_rel_of_le hle]
        linarith
      | c ω γ =>
        refine ⟨le_rfl, ?_⟩
        simp only [LatticeExpression.eval, atomCount, Nat.cast_one, mul_one]
        rw [show S.Z.transportModel (.c ω γ) = S.Z.L.lift (initialNodeLabel S.X.toGeometricPoint2 P (.c ω γ)) from rfl,
          dist_eq_rel_of_le le_rfl, ValuedLattice.rel_eq_zero_of_le le_rfl]
        linarith
    | sup x y ihx ihy =>
      obtain ⟨⟨hxLower3, hxUpper4⟩, hxLiftLe, hDegX3⟩ := ihx hx.1
      obtain ⟨⟨hyLower2, hyUpper2⟩, hyLiftLe, hDegY4⟩ := ihy hx.2
      have hmono : S.Z.L.lift (x.eval (initialNodeLabel S.X.toGeometricPoint2 P)) ⊔
          S.Z.L.lift (y.eval (initialNodeLabel S.X.toGeometricPoint2 P)) ≤
          S.Z.L.lift (x.eval (initialNodeLabel S.X.toGeometricPoint2 P) ⊔ y.eval (initialNodeLabel S.X.toGeometricPoint2 P)) :=
        sup_le (S.Z.L.mono le_sup_left) (S.Z.L.mono le_sup_right)
      refine ⟨⟨hxLower3.trans le_sup_left, sup_le hxUpper4 hyUpper2⟩, (sup_le_sup hxLiftLe hyLiftLe).trans hmono, ?_⟩
      have h₁ := hCoordBounds _ _ hxLower3 hyLower2 hxUpper4 hyUpper2
      rw [← dist_eq_rel_of_le hmono] at h₁
      have h₂ := dist_sup_sup_le (S.Z.L.lift (x.eval (initialNodeLabel S.X.toGeometricPoint2 P))) (x.eval S.Z.transportModel)
        (S.Z.L.lift (y.eval (initialNodeLabel S.X.toGeometricPoint2 P))) (y.eval S.Z.transportModel)
      have h₃ := ValuedLattice.valDist_triangle
        (S.Z.L.lift (x.eval (initialNodeLabel S.X.toGeometricPoint2 P) ⊔ y.eval (initialNodeLabel S.X.toGeometricPoint2 P)))
        (S.Z.L.lift (x.eval (initialNodeLabel S.X.toGeometricPoint2 P)) ⊔ S.Z.L.lift (y.eval (initialNodeLabel S.X.toGeometricPoint2 P)))
        (x.eval S.Z.transportModel ⊔ y.eval S.Z.transportModel)
      simp only [LatticeExpression.eval, atomCount, Nat.cast_add]
      linarith
    | inf x y ihx ihy =>
      obtain ⟨⟨hxLower3, hxUpper4⟩, hxLiftLe, hDegX3⟩ := ihx hx.1
      obtain ⟨⟨hyLower2, hyUpper2⟩, hyLiftLe, hDegY4⟩ := ihy hx.2
      have hinf := S.Z.L.lift_inf (x.eval (initialNodeLabel S.X.toGeometricPoint2 P)) (y.eval (initialNodeLabel S.X.toGeometricPoint2 P))
        (hK0.trans hyLower2)
      refine ⟨⟨le_inf hxLower3 hyLower2, inf_le_left.trans hxUpper4⟩, ?_, ?_⟩
      · simp only [LatticeExpression.eval]
        rw [hinf]
        exact inf_le_inf hxLiftLe hyLiftLe
      · have h₂ := dist_inf_inf_le (S.Z.L.lift (x.eval (initialNodeLabel S.X.toGeometricPoint2 P))) (x.eval S.Z.transportModel)
          (S.Z.L.lift (y.eval (initialNodeLabel S.X.toGeometricPoint2 P))) (y.eval S.Z.transportModel)
        simp only [LatticeExpression.eval, atomCount, Nat.cast_add]
        rw [hinf]
        linarith
  obtain ⟨hmem, hle, hd⟩ := key K hK
  refine ⟨hmem, hle, ?_⟩
  have hw : (e₀ + 2 * η) * atomCount K ≤ atomCount K * (5 * b / σ) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h : (18 / 5 * b + 3 / 4) / σ + 2 * (1 / (4 * σ)) = (18 / 5 * b + 5 / 4) / σ := by
      field_simp
      ring
    simp only [e₀, η]
    rw [h]
    exact (div_le_div_iff_of_pos_right hσ).2 (by linarith)
  rw [← dist_eq_rel_of_le hle]
  linarith

end ArithmeticCore.PrimeBounds
