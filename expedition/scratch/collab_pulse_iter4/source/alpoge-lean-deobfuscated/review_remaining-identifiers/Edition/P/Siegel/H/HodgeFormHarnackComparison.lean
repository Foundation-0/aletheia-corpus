/- Reading edition
Develops the quadratic form attached to a period matrix, its decomposition, invariance
under the symplectic action and a Harnack type comparison along analytic discs, with
inverse form comparison.
-/

import P.Siegel.S.SiegelPeriodComparisonStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
variable {g : ℕ}

theorem inverse_form_comparison {n : Type} [Fintype n] [DecidableEq n] (approxPoint hermitianRight : Matrix n n ℝ) (h0 : approxPoint.PosDef) (h1 : hermitianRight.PosDef)
    (κ : ℝ) (hκ : 0 < κ) (h : ∀ y, y ⬝ᵥ approxPoint *ᵥ y ≤ κ * (y ⬝ᵥ hermitianRight *ᵥ y)) (p : n → ℝ) :
    p ⬝ᵥ hermitianRight⁻¹ *ᵥ p ≤ κ * (p ⬝ᵥ approxPoint⁻¹ *ᵥ p) := by
  have e1 : hermitianRight *ᵥ (hermitianRight⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h1.det_pos.ne'.isUnit, one_mulVec]
  have e0 : approxPoint *ᵥ (approxPoint⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h0.det_pos.ne'.isUnit, one_mulVec]
  generalize hermitianRight⁻¹ *ᵥ p = y at e1 ⊢
  generalize approxPoint⁻¹ *ᵥ p = z at e0 ⊢
  have hs : approxPointᵀ = approxPoint := by simpa using h0.isHermitian.eq
  have e2 : z ⬝ᵥ approxPoint *ᵥ y = p ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]
  have hPosSemidef := h0.posSemidef.dotProduct_mulVec_nonneg (y - κ • z)
  have hYApplied := h y
  rw [e1, dotProduct_comm y p] at hYApplied
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_comm y p, dotProduct_comm z p] at hPosSemidef
  have hKappaMul : κ * (p ⬝ᵥ y) ≤ κ * (κ * (p ⬝ᵥ z)) := by nlinarith
  exact le_of_mul_le_mul_left hKappaMul hκ

theorem hodge_form_eq_sum_squares (τ : CoordinateFamily g) (hs : τ.IsSymm) (a b : Fin g → ℝ) : quadraticForm3 τ (Sum.elim a b) =
    (a - τ.map re *ᵥ b) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (a - τ.map re *ᵥ b) + b ⬝ᵥ τ.map im *ᵥ b := by
  have hX : (τ.map re)ᵀ = τ.map re := by rw [← transpose_map, hs.eq]
  have e : ∀ z, b ⬝ᵥ τ.map re *ᵥ z = (τ.map re *ᵥ b) ⬝ᵥ z := fun z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX]
  unfold quadraticForm3 extendModuli hcLe2
  rw [neg_mulVec, ← mulVec_mulVec, Matrix.J, fromBlocks_mulVec, fromBlocks_mulVec, dotProduct_neg,
    sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, neg_mulVec, one_mulVec, add_mulVec, ← mulVec_mulVec,
    zero_add, add_zero, dotProduct_add, dotProduct_neg, e, mulVec_sub, dotProduct_sub, sub_dotProduct]
  ring

theorem sym_isSymm3 (v : Point3 g) : (sym v).IsSymm := by
  ext i j
  simp only [transpose_apply, sym, of_apply]
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
  · obtain rfl := le_antisymm h1 h2
    rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

theorem sym_sub_coords (v : Point3 g) (S : CoordinateFamily g) (hS : S.IsSymm) : sym (v - upperTriangularCoords S) = sym v - S := by
  ext i j
  simp only [sym, upperTriangularCoords, of_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs
  · rfl
  · rw [hS.apply]

theorem hodge_form_invariant_action (hStep53 : AnalyticUniformization.hJCube) (γ : SubFamily g) (v : Point3 g) (hWitness : v ∈ heightSubmodule g) (x : SymplecticIndex g → ℝ) :
    quadraticForm3 (sym (act5 γ v)) (repMatrix ℝ γ *ᵥ x) = quadraticForm3 (sym v) x := by
  have e : hcLe2 (sym (act5 γ v)) = conjAction3 ℝ γ (hcLe2 (sym v)) := ((hStep53 g).2.2 γ).2 v hWitness
  have hm : ∀ a b : MatrixFamily g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have e1 : repMatrix ℝ γ⁻¹ * repMatrix ℝ γ = 1 := by
    unfold repMatrix
    rw [← hm, ← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (by simp) (by simp)
  have hIndexJ : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  have e2 : (repMatrix ℝ γ)ᵀ * J (Fin g) ℝ * repMatrix ℝ γ = J (Fin g) ℝ := by
    unfold repMatrix
    rw [← hIndexJ, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]
  unfold quadraticForm3 extendModuli
  rw [e, ← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec]
  congr 2
  unfold conjAction3
  calc _ = -((repMatrix ℝ γ)ᵀ * J (Fin g) ℝ * repMatrix ℝ γ * hcLe2 (sym v) * (repMatrix ℝ γ⁻¹ * repMatrix ℝ γ)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = _ := by rw [e1, e2, Matrix.mul_one]

theorem harnack_hodge_form_bound (hA7 : HarnackUpperHalfPlane) (a : SubmoduleReindexing g) (ha : a.IsAnalyticDisc) (t : ℂ) (ht : t ∈ ball a.c a.R) (p : Fin g → ℝ) :
    quadraticForm3 (sym (a.β t)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * quadraticForm3 (sym (a.β a.c)) (Sum.elim p 0) ∧
    quadraticForm3 (sym (a.β a.c)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * quadraticForm3 (sym (a.β t)) (Sum.elim p 0) := by
  obtain ⟨hR, han, hm⟩ := ha
  have hr : 0 < a.R - ‖t - a.c‖ := by simpa [dist_eq_norm] using ht
  have hκ : 0 < (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) := by positivity
  have hP : ∀ u ∈ ball a.c a.R, ((sym (a.β u)).map im).PosDef := fun u hu => (hm hu).2
  have key : ∀ y : Fin g → ℝ,
      y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β t)).map im *ᵥ y) ∧
      y ⬝ᵥ (sym (a.β t)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y) := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    have hImEq9 : ∀ u, (∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j).im = y ⬝ᵥ (sym (a.β u)).map im *ᵥ y := by
      intro u
      simp [dotProduct, mulVec]
    have hd : ∀ i j, DifferentiableOn ℂ (fun u => sym (a.β u) i j) (ball a.c a.R) := by
      intro i j
      simp only [sym, of_apply]
      split_ifs
      · exact differentiableOn_pi.1 han.differentiableOn _
      · exact differentiableOn_pi.1 han.differentiableOn _
    have := hA7 (fun u => ∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j) a.c a.R
      (DifferentiableOn.fun_sum fun i _ => (DifferentiableOn.fun_sum fun j _ => (hd i j).mul_const _).const_mul _)
      (fun u hu => by
        change 0 < Complex.im _
        rw [hImEq9]
        simpa using (hP u hu).dotProduct_mulVec_pos hy) t ht
    simp only [hImEq9] at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hr, le_div_iff₀ hr]
    constructor <;> linarith [this.1, this.2]
  simp only [hodge_form_eq_sum_squares _ (sym_isSymm3 _), mulVec_zero, sub_zero, dotProduct_zero, add_zero]
  exact ⟨inverse_form_comparison _ _ (hP _ (mem_ball_self hR)) (hP _ ht) _ hκ (fun y => (key y).1) p,
    inverse_form_comparison _ _ (hP _ ht) (hP _ (mem_ball_self hR)) _ hκ (fun y => (key y).2) p⟩

theorem exists_symm_mul_vec_eq (p q : Fin g → ℝ) (hqNe8 : q ≠ 0) : ∃ S : Matrix (Fin g) (Fin g) ℝ, S.IsSymm ∧ S *ᵥ q = p := by
  have hn : q ⬝ᵥ q ≠ 0 := fun h => hqNe8 (dotProduct_self_eq_zero.1 h)
  refine ⟨(q ⬝ᵥ q)⁻¹ • (vecMulVec p q + vecMulVec q p) - ((p ⬝ᵥ q) / (q ⬝ᵥ q) ^ 2) • vecMulVec q q, ?_, ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
    ring
  · have e : ∀ a b : Fin g → ℝ, vecMulVec a b *ᵥ q = (b ⬝ᵥ q) • a := by
      intro a b
      ext i
      simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [sub_mulVec, smul_mulVec, smul_mulVec, add_mulVec, e, e, e]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring

theorem haAux6 : DiscDistortionReduction := by
  intro _ hArg hStep53 hA7 g a ha t ht x
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  generalize x ∘ Sum.inl = p at hx
  generalize x ∘ Sum.inr = q at hx
  subst hx
  by_cases hqNe8 : q = 0
  · subst hqNe8
    exact harnack_hodge_form_bound hA7 a ha t ht p
  obtain ⟨S, hS, hSSpec⟩ := exists_symm_mul_vec_eq p q hqNe8
  have hSc : (S.map ofReal).IsSymm := hS.map _
  have hImEq9 : ∀ τ : CoordinateFamily g, (τ - S.map ofReal).map im = τ.map im := fun τ => by ext i j; simp
  have hMapRe : ∀ τ : CoordinateFamily g, (τ - S.map ofReal).map re = τ.map re - S := fun τ => by ext i j; simp
  have hmem : ∀ v ∈ heightSubmodule g, v - upperTriangularCoords (S.map ofReal) ∈ heightSubmodule g := fun v hWitness =>
    ⟨sym_isSymm3 _, by rw [sym_sub_coords _ _ hSc, hImEq9]; exact hWitness.2⟩
  let γ : SubFamily g := SymplecticGroup.symJ (Fin g) ℤ
  have hγ : repMatrix ℝ γ *ᵥ Sum.elim 0 q = Sum.elim (-q) 0 := by
    have hIndexJ : repMatrix ℝ γ = J (Fin g) ℝ := by
      ext (i | i) (j | j) <;> simp [repMatrix, γ, Matrix.J, Matrix.one_apply]
    rw [hIndexJ, Matrix.J, fromBlocks_mulVec]
    simp [neg_mulVec]
  have hWitness : ∀ v ∈ heightSubmodule g, quadraticForm3 (sym v) (Sum.elim p q) = quadraticForm3 (sym (act5 γ (v - upperTriangularCoords (S.map ofReal)))) (Sum.elim (-q) 0) := by
    intro v hWitness
    rw [← hγ, hodge_form_invariant_action hStep53 γ _ (hmem v hWitness), hodge_form_eq_sum_squares _ (sym_isSymm3 _), hodge_form_eq_sum_squares _ (sym_isSymm3 _), sym_sub_coords _ _ hSc, hImEq9, hMapRe,
      sub_mulVec, hSSpec, zero_sub, neg_sub]
  have hInvariant : SubmoduleReindexing.IsAnalyticDisc ⟨a.c, a.R, fun u => act5 γ (a.β u - upperTriangularCoords (S.map ofReal))⟩ :=
    ⟨ha.1, ((hStep53 g).2.2 γ).1.comp (ha.2.1.sub analyticOnNhd_const) fun u hu => hmem _ (ha.2.2 hu),
      fun u hu => ((hArg g).2.2.2 γ _ (hmem _ (ha.2.2 hu))).2.1⟩
  have := harnack_hodge_form_bound hA7 _ hInvariant t ht (-q)
  rw [← hWitness _ (ha.2.2 ht), ← hWitness _ (ha.2.2 (mem_ball_self ha.1))] at this
  exact this

end Siegel2.uniformHeightOrSubspace
