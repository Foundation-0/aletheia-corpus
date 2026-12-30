import ZilberPink.Siegel.HeightBound.GenericPoint.Steps.Part04
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
variable {g : ℕ}

theorem eq1_mul (γ δ : Sp g) : spR ℝ (γ * δ) = spR ℝ γ * spR ℝ δ := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem eq1_one : spR ℝ (1 : Sp g) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem eq1_J (γ : Sp g) : (spR ℝ γ)ᵀ * J (Fin g) ℝ * spR ℝ γ = J (Fin g) ℝ := by
  have hm : ∀ a b : Mat g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have hJ : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  unfold spR
  rw [← hJ, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]

theorem eq1_act (l2 : L2) (γ : Sp g) (τ : Pt g) (hτ : τ ∈ siegel g) (x : SymplecticIndex g → ℝ) :
    hq (act γ.1 τ) (spR ℝ γ *ᵥ x) = hq τ x := by
  have e0 : toR (toQ γ.1) = spR ℝ γ := by ext i j; simp [toR, toQ, spR]
  have e1 : spR ℝ γ⁻¹ * spR ℝ γ = 1 := by rw [← eq1_mul, inv_mul_cancel, eq1_one]
  have e := (((l2 g).2.2.2 _ ((l2 g).2.1 γ).1).2 τ hτ).2.1
  rw [← (l2 g).1, e0, inv_eq_left_inv e1] at e
  have e3 : (spR ℝ γ)ᵀ * (qf (act γ.1 τ) * spR ℝ γ) = qf τ := by
    unfold qf
    rw [e]
    calc _ = -((spR ℝ γ)ᵀ * J (Fin g) ℝ * spR ℝ γ * cx τ * (spR ℝ γ⁻¹ * spR ℝ γ)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = _ := by rw [e1, eq1_J, Matrix.mul_one]
  unfold hq
  rw [← e3, mulVec_mulVec, ← mulVec_mulVec x (spR ℝ γ)ᵀ, dotProduct_mulVec x, vecMul_transpose]

theorem Bd_of_posDef_of_diag_le {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) (B : ℝ)
    (h : ∀ i, Q i i ≤ B) : Bd B Q := by
  intro i j
  have hs : Q j i = Q i j := by simpa using hQ.isHermitian.apply i j
  have h1 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, hs] at h1 h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h i, h j]

theorem eq1_left (B : ℝ) (A : Mat g ℝ) (h : Bd B A) : Bd B (J (Fin g) ℝ * A) := by
  rintro (i | i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inr i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inl i) j

theorem eq1_right (B : ℝ) (A : Mat g ℝ) (h : Bd B A) : Bd B (A * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inr j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inl j)

theorem eq1_diag (τ : Pt g) (i : SymplecticIndex g) : hq τ (Pi.single i 1) = qf τ i i := by simp [hq]

theorem eq1_diag_le (τ : Pt g) (B : ℝ) (h : Bd B (cx τ)) (i : SymplecticIndex g) : hq τ (Pi.single i 1) ≤ B := by
  rw [eq1_diag]
  exact (neg_le_abs _).trans (eq1_left B _ h i i)

theorem eq1_cs (l1 : L1) (τ : Pt g) (hτ : τ ∈ siegel g) (B : ℝ) (h : Bd B (cx τ)) (y : SymplecticIndex g → ℝ) (i : SymplecticIndex g) :
    0 < B ∧ y i ^ 2 ≤ B * hq τ y := by
  obtain ⟨h1, -, hP, -⟩ := (l1 g).1 τ hτ
  have hB : 0 < B := lt_of_lt_of_le (by rw [eq1_diag]; exact hP.diag_pos) (eq1_diag_le τ B h i)
  have e : qf τ * -(cx τ * J (Fin g) ℝ) = 1 := by
    unfold qf
    rw [neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (cx τ), h1, neg_one_mul, Matrix.mul_neg, J_squared, neg_neg]
  have e0 : qf τ *ᵥ (-(cx τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) = Pi.single i 1 := by rw [mulVec_mulVec, e, one_mulVec]
  have hz : (-(cx τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) i ≤ B := by
    rw [mulVec_single_one]
    exact (neg_le_abs _).trans (eq1_right B _ h i i)
  generalize -(cx τ * J (Fin g) ℝ) *ᵥ Pi.single i 1 = z at e0 hz
  have hs : (qf τ)ᵀ = qf τ := by simpa using hP.isHermitian.eq
  have e2 : z ⬝ᵥ qf τ *ᵥ y = y i := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]; simp
  have e3 := hP.posSemidef.dotProduct_mulVec_nonneg (B • y - y i • z)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_single, mul_one, Pi.sub_apply, Pi.smul_apply] at e3
  refine ⟨hB, le_of_mul_le_mul_left ?_ hB⟩
  unfold hq
  nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (y i))]

theorem eq1_op (l1 : L1) (τ τ' : Pt g) (hτ' : τ' ∈ siegel g) (B μ : ℝ) (A : Mat g ℝ) (hμ : 0 ≤ μ) (h : Bd B (cx τ))
    (h' : Bd B (cx τ')) (hA : ∀ x, hq τ' (A *ᵥ x) ≤ μ ^ 2 * hq τ x) (C : ℝ) (hC : 1 ≤ C) : Bd (C * B * μ) A := by
  intro i j
  obtain ⟨hB, h1⟩ := eq1_cs l1 τ' hτ' B h' (A *ᵥ Pi.single j 1) i
  have h2 := (hA (Pi.single j 1)).trans (mul_le_mul_of_nonneg_left (eq1_diag_le τ B h j) (sq_nonneg μ))
  have h3 : A i j ^ 2 ≤ (B * μ) ^ 2 := by
    have e : (A *ᵥ Pi.single j 1) i = A i j := by simp
    rw [e] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hB.le]
  have h4 := abs_le_of_sq_le_sq' h3 (by positivity)
  have h5 : B * μ ≤ C * B * μ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC
  rw [Real.norm_eq_abs]
  exact (abs_le.2 h4).trans h5

theorem eq1_pt (τ : Pt g) (hτ : τ ∈ siegel g) (B : ℝ) (hB : 1 ≤ B) (h : Bd B (cx τ)) : Bd ((g + 1) * B ^ 2) τ := by
  have hY : Bd B (τ.map im) := by
    refine Bd_of_posDef_of_diag_le _ hτ.2 B fun i => le_trans ?_ (eq1_diag_le τ B h (.inr i))
    have e : (Pi.single (.inr i) 1 : SymplecticIndex g → ℝ) = Sum.elim (0 : Fin g → ℝ) (Pi.single i 1) := by
      ext (j | j) <;> simp [Pi.single_apply]
    have := hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg (0 - τ.map re *ᵥ Pi.single i 1)
    rw [star_trivial] at this
    rw [e, ha2_form τ hτ.1]
    refine le_add_of_nonneg_of_le this (le_of_eq ?_)
    simp
  intro i j
  have e : τ.map re = τ.map re * (τ.map im)⁻¹ * τ.map im := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hτ.2.det_pos.ne'.isUnit, Matrix.mul_one]
  have hX : |(τ i j).re| ≤ g * B ^ 2 := by
    have e1 : (τ i j).re = ∑ k, (τ.map re * (τ.map im)⁻¹) i k * τ.map im k j := congrFun (congrFun e i) j
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ 2) fun k _ => ?_).trans (by simp))
    rw [abs_mul, sq]
    exact mul_le_mul (h (.inl i) (.inl k)) (hY k j) (abs_nonneg _) (by linarith)
  have hY' : |(τ i j).im| ≤ B := hY i j
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  nlinarith

theorem eq1 : HodgeFormComparisonOfParts := by
  intro l1 l2 g
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ siegel g, ∀ x, 0 ≤ hq τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : Sp g) (x : SymplecticIndex g → ℝ), spR ℝ γ *ᵥ (spR ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← eq1_mul, mul_inv_cancel, eq1_one, one_mulVec]
  have hZ : ∀ (γ : Sp g) (B : ℝ), Bd B (spR ℝ γ) → Bd B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, hC, fun τ hτ => ⟨fun γ x => eq1_act l2 γ τ hτ x, eq1_pt τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => eq1_op l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' hE' x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨hZ _ _ ?_, hZ _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (hE' x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (hE' x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change hq _ _ ≤ κ * hq _ _ ∧ hq _ _ ≤ κ * hq _ _
    rw [← hx γ x, eq1_act l2 γ τ hτ, eq1_act l2 γ τ' hτ']
    exact hE _
  · have e : cx τ' = J (Fin g) ℝ * qf τ' := by
      unfold qf
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine eq1_left _ _ (Bd_of_posDef_of_diag_le _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← eq1_diag]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (eq1_diag_le τ B h i) (by linarith))
  · refine eq1_op l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : hq τ _ ≤ κ * hq τ' _ := (hE (spR ℝ γ *ᵥ x)).2
    rw [e, eq1_act l2 γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine eq1_op l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← eq1_act l2 γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))

end SiegelZilberPink.SiegelHeightBound
