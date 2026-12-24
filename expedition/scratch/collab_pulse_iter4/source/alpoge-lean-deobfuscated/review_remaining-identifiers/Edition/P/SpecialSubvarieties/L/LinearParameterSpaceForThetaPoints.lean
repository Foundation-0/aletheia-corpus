/- Reading edition
Defines a real parameter space and defining matrix equations cut out by degree three
polynomials, and describes how the symplectic action transforms the grid components and
parameters.
-/

import P.AdditionalResults.E.EffectiveOptimalSubvarietyInputs
import P.SpecialSubvarieties.P.PolynomialCutoutSetsAndAnalyticPropagation
import P.Siegel.S.SymplecticFrameHeightAndEntryBounds

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.ProjectiveVarieties2
open Matrix Complex MvPolynomial Filter Topology
open Siegel2 MixedShimura2 Siegel2.ThetaAndLieBounds.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev W (g r : ℕ) := MatrixFamily g ℝ × IsPowerProductForm g r ℝ × ReducedFourVertexData r ℝ
def IsTranslationBound (w : W g r) (T : CoordinateFamily (g + r)) : Prop := T ∈ siegelBlockMatrices g r ∧ CommutesWithRealPart w.1 (tau2 T) ∧ lowerUnit T = w.2.1 ∧ hSignSq T = local_rules w.2.2
abbrev HomogeneousMatrixIndex (G : ℕ) := Unit ⊕ EuclideanPlane G
def matrixOfCoordinates {G : ℕ} (x : HomogeneousMatrixIndex G → ℂ) : CoordinateFamily G := of fun i j => x (.inr (i, j))
def DefiningMatrices (w u : W g r) (d : ℂ) (T : CoordinateFamily (g + r)) : Prop :=
  (periodGraphQuotient 0 + -(tau2 T * fromCols (0 : CoordinateFamily g) (1 : CoordinateFamily g))) * (local_rules w.1 + d • local_rules u.1) * (periodGraphInclusion 0 + fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g) * tau2 T) = (0 : CoordinateFamily g) ∧ Tᵀ = T ∧
    traceOrthogonalCenter T = (periodGraphQuotient 0 + -(tau2 T * fromCols (0 : CoordinateFamily g) (1 : CoordinateFamily g))) * (local_rules w.2.1 + d • local_rules u.2.1) ∧
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + (2 : ℂ)⁻¹ • ((local_rules w.2.1.toRows₂ + d • local_rules u.2.1.toRows₂)ᵀ * traceOrthogonalCenter T +
      (traceOrthogonalCenter T)ᵀ * (local_rules w.2.1.toRows₂ + d • local_rules u.2.1.toRows₂)) = local_rules w.2.2 + d • local_rules u.2.2

theorem definingMatrices_cutOut_degree_three (w u : W g r) : IsCutOutInDegree 3 {x | DefiningMatrices w u (x (.inl ())) (matrixOfCoordinates x)} := by
  have a : HasPolynomialEntries 1 fun x => tau2 (matrixOfCoordinates (G := g + r) x) := HasPolynomialEntries.coord3 _
  have b : HasPolynomialEntries 1 fun x => traceOrthogonalCenter (matrixOfCoordinates (G := g + r) x) := HasPolynomialEntries.coord3 _
  have c : HasPolynomialEntries 1 fun x => matrixOfCoordinates (G := g + r) x := HasPolynomialEntries.coord3 _
  have e : HasPolynomialEntries 1 fun x => (matrixOfCoordinates (G := g + r) x).submatrix (Fin.natAdd g) (Fin.natAdd g) := HasPolynomialEntries.coord3 _
  have l := (HasPolynomialEntries.const (periodGraphQuotient 0)).add (a.mul (HasPolynomialEntries.const (k := 0) (fromCols (0 : CoordinateFamily g) (1 : CoordinateFamily g)))).neg2
  exact (((l.mul (HasPolynomialEntries.ratio_scalar_descends _ _ _)).mul ((HasPolynomialEntries.const _).add ((HasPolynomialEntries.const (k := 0) _).mul a))).cut2 (HasPolynomialEntries.const _)).conj2
    ((c.translateWitt.mono.cut2 c.mono).conj2 ((b.mono.cut2 (l.mul (HasPolynomialEntries.ratio_scalar_descends _ _ _)).mono).conj2 ((e.mono.add
      ((((HasPolynomialEntries.ratio_scalar_descends _ _ _).translateWitt.mul b).add (b.translateWitt.mul (HasPolynomialEntries.ratio_scalar_descends _ _ _))).smul _).mono).cut2 (HasPolynomialEntries.ratio_scalar_descends _ _ _).mono)))

theorem defining_matrices_iff_segment_relation (h1 : coefficientNorm2) (hLevelProps : MixedCoordinateStatement) (w u : W g r) (s : ℝ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    DefiningMatrices w u s T ↔ IsTranslationBound (w + s • u) T := by
  have e : ∀ {m n : Type} (A B : Matrix m n ℝ), local_rules A + (s : ℂ) • local_rules B = local_rules (A + s • B) := fun A B => by
    ext; simp [local_rules]
  have hFromColsTauEq : periodGraphQuotient 0 + -(tau2 T * fromCols (0 : CoordinateFamily g) (1 : CoordinateFamily g)) = periodGraphQuotient (tau2 T) := by rw [mul_fromCols]; ext i (j | j) <;> simp [periodGraphQuotient]
  have hFromRowsTauEq : periodGraphInclusion 0 + fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g) * tau2 T = periodGraphInclusion (tau2 T) := by rw [fromRows_mul]; ext (i | i) j <;> simp [periodGraphInclusion]
  have z : ∀ (τ : CoordinateFamily g) (v : IsPowerProductForm g r ℝ) S, traceOrthogonalCenter (point2 τ v S) = periodGraphQuotient τ * local_rules v := fun τ v S => by ext; simp [traceOrthogonalCenter, point2]
  have k : ∀ v, traceOrthogonalCenter T = periodGraphQuotient (tau2 T) * local_rules v ↔ lowerUnit T = v := fun v => ⟨fun h => by
    obtain ⟨-, a, b, -⟩ := (hLevelProps g r).2.1 (tau2 T) hT.2 v 0 isSymm_zero
    rw [← b, lowerUnit, lowerUnit, a, z, h], fun h => by rw [← h, ← z _ _ (hSignSq T), ((hLevelProps g r).1 T hT).1]⟩
  rw [DefiningMatrices, hFromColsTauEq, hFromRowsTauEq, e, e, e, e, k]
  refine ⟨fun h => ⟨hT, (commutes_iff_graph_annihilates h1 hT.2).2 h.1, h.2.2.1, ?_⟩, fun h => ⟨(commutes_iff_graph_annihilates h1 hT.2).1 h.2.1, hT.1, h.2.2.1, ?_⟩⟩
  · rw [hSignSq, h.2.2.1]; exact h.2.2.2
  · have := h.2.2.2
    rwa [hSignSq, h.2.2.1] at this

theorem scaledBoxBudget_isSymm (p q : IsPowerProductForm g r ℝ) : (scaledBoxBudget p q).IsSymm := by
  simp only [scaledBoxBudget, IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel
theorem inverse_scale_bound_of_entry_bound (h1 : coefficientNorm2) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {a c : ℝ} (q : ∀ i k, |extendModuli τ i k| ≤ a) (c0 : 0 < c) (ha : a ≤ c)
    (hc : Fintype.card (SymplecticIndex g) * a ≤ c) : LaurentPoly c⁻¹ (extendModuli τ) fun _ => 1 := by
  refine ⟨isHermitian_iff_isSymm.1 ((h1 g).1 τ h).2.2.1.1, fun _ => one_pos,
    fun i k => inv_mul_le_one_of_le₀ ((q i k).trans ha) c0.le, fun m => ?_⟩
  have := (positive_margin_of_entry_bound h1 h (fun i k => J_mul_hodgeMetric τ ▸ (abs_J_mul_entry_le q i k).1) c0 hc).2.dotProduct_mulVec_nonneg m
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, sub_nonneg] at this
  simp only [one_mul, sq]
  exact this
theorem mul_inverse_block_eq_transpose_action_mul (h2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (hs : (extendModuli (act2 γ.1 τ)).IsSymm) :
    extendModuli τ * intMatrixToReal2 γ⁻¹.1 = (extendModuli (act2 γ.1 τ) * intMatrixToReal2 γ.1)ᵀ := by
  have hGammaSymplectic : (intMatrixToReal2 γ.1)ᵀ * J (Fin g) ℝ * intMatrixToReal2 γ.1 = J (Fin g) ℝ := by
    have := congrArg intMatrixToReal2 (SymplecticGroup.mem_iff'.1 γ.2)
    rw [intMatrixToReal_mul3, intMatrixToReal_mul3, ← toR_intCast2 (J _ _), intToRat_J, toR_J] at this
    exact this
  rw [transpose_mul, hs.eq, extendModuli, extendModuli, periodComplexStructure_action h2 γ h]
  linear_combination (norm := noncomm_ring) hGammaSymplectic * hcLe2 τ * intMatrixToReal2 γ⁻¹.1
theorem abs_J_entry_le_one : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := fun i k => by
  simpa only [mul_one] using (abs_J_mul_entry_le (A := 1) (a := 1) (fun i k => by rw [one_apply]; split_ifs <;> simp) i k).1

variable (f : ThetaAndLieBounds.Frame) (routing_lower_bound : JacobiGroupLiftStatement) (hLevelProps : MixedCoordinateStatement)
include f hLevelProps

theorem action_on_grid_components {γ : SubFamily (g + r)} {γ₀ : SubFamily g} {b c} (hc : c.IsSymm) (e : intToRat γ.1 = jacobiBlockMatrix (intToRat γ₀.1) b c) {T : CoordinateFamily (g + r)}
    (hT : T ∈ siegelBlockMatrices g r) : act2 γ.1 T ∈ siegelBlockMatrices g r ∧ tau2 (act2 γ.1 T) = act2 γ₀.1 (tau2 T) ∧
      lowerUnit (act2 γ.1 T) = intMatrixToReal2 γ₀.1 * lowerUnit T + realMatrix b ∧
      hSignSq (act2 γ.1 T) = hSignSq T + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (intMatrixToReal2 γ₀.1 * lowerUnit T)) := by
  obtain ⟨a1, a2, -⟩ := (hLevelProps g r).1 T hT
  have s := ((f.hL2 g).2.1 γ₀).1
  have := ((hLevelProps g r).2.1 _ hT.2 (lowerUnit T) _ a2).2.2.2.2 _ s b c hc
  rw [show T.submatrix _ _ = tau2 T from rfl, a1, ← e, ← (f.hL2 _).1, ← (f.hL2 _).1, toR_intCast2] at this
  rw [this]
  refine ((hLevelProps g r).2.1 _ ((f.hL2 g).1 _ _ ▸ (((f.hL2 g).2.2.2 _ s).2 _ hT.2).1) _ _ (a2.add (IsSymm.map
    ((hc.map _).add (IsSymm.smul ?_ _)) _))).imp_right (And.imp_right (And.imp_right And.left))
  exact scaledBoxBudget_isSymm _ _

include routing_lower_bound
omit f hLevelProps in
theorem symm_of_fixes_low {γ : SubFamily (g + r)} (h : FixesLowVectors γ) {γ₀ b c} (e : intToRat γ.1 = jacobiBlockMatrix γ₀ b c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', s, e'⟩ := (((routing_lower_bound g r).1 ℚ).1 _).1 ((routing_lower_bound g r).2.2.1 γ h).1
  have k := (reindex _ _).injective (e.symm.trans e')
  rw [fromBlocks_inj, fromBlocks_inj] at k
  obtain rfl := (fromCols_inj k.2.1).2
  rwa [sub_left_injective k.2.2.2.2.1]

theorem move {γ : SubFamily (g + r)} (h : FixesLowVectors γ) (w u : W g r) : ∃ w' u' : W g r, ∀ s : ℝ, ∀ T ∈ siegelBlockMatrices g r,
    IsTranslationBound (w' + s • u') (act2 γ.1 T) ↔ IsTranslationBound (w + s • u) T := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (routing_lower_bound g r).2.2.1 γ h
  have hc := symm_of_fixes_low routing_lower_bound h e
  generalize b.map (Int.cast : ℤ → ℚ) = b, (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c at e hc
  refine ⟨(intMatrixToReal2 γ₀.1 * w.1 * intMatrixToReal2 γ₀⁻¹.1, intMatrixToReal2 γ₀.1 * w.2.1 + realMatrix b, w.2.2 + (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b)
    (intMatrixToReal2 γ₀.1 * w.2.1))), (intMatrixToReal2 γ₀.1 * u.1 * intMatrixToReal2 γ₀⁻¹.1, intMatrixToReal2 γ₀.1 * u.2.1, u.2.2 + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b)
    (intMatrixToReal2 γ₀.1 * u.2.1)), fun s T hT => ?_⟩
  obtain ⟨a1, a2, a3, hMulLeftLe⟩ := action_on_grid_components f hLevelProps hc e hT
  have hGammaZeroSpec := intMatrixToReal_inv_mul γ₀
  have hTauActionEq : hcLe2 (tau2 (act2 γ.1 T)) = _ := a2 ▸ periodComplexStructure_action f.hL2 γ₀ hT.2
  generalize intMatrixToReal2 γ₀.1 = A, intMatrixToReal2 γ₀⁻¹.1 = A' at *
  have e1 : lowerUnit (act2 γ.1 T) = A * w.2.1 + realMatrix b + s • (A * u.2.1) ↔ lowerUnit T = w.2.1 + s • u.2.1 := by
    rw [a3, add_right_comm, add_left_inj, ← Matrix.mul_smul, ← Matrix.mul_add]
    exact ⟨fun h => by simpa [← Matrix.mul_assoc, hGammaZeroSpec] using congrArg (A' * ·) h, congrArg _⟩
  refine and_congr (iff_of_true a1 hT) (and_congr (and_congr (iff_of_true a1.2 hT.2) ?_)
    ((and_congr_left' e1).trans (and_congr_right fun h => ?_)))
  · show _ * (_ + s • _) = (_ + s • _) * _ ↔ hcLe2 (tau2 T) * (_ + s • _) = (_ + s • _) * hcLe2 (tau2 T)
    rw [hTauActionEq, ← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add]
    generalize w.1 + s • u.1 = t
    change A * hcLe2 (tau2 T) * A' * _ = _ * (A * hcLe2 (tau2 T) * A') ↔ _
    have k : ∀ x y, A * x * A' * (A * y * A') = A * (x * y) * A' := fun x y => by
      linear_combination (norm := noncomm_ring) A * x * hGammaZeroSpec * y * A'
    rw [k, k, (IsUnit.of_mul_eq_one _ hGammaZeroSpec).mul_left_inj, (IsUnit.of_mul_eq_one_right _ hGammaZeroSpec).mul_right_inj]
  · rw [hMulLeftLe, h, ← add_left_inj (local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (A * (w.2.1 + s • u.2.1)))) (b := hSignSq T)]
    refine Eq.congr_right ?_
    ext
    simp [local_rules, scaledBoxBudget, Matrix.mul_add, Matrix.add_mul]
    ring

theorem exists_finite_reducing_set {M R : ℕ} (G : GrowthBounds.Good g M R) (hr : r ≤ R) : ∃ Γ : Finset (SubFamily (g + r)), Γ.card ≤ GrowthBounds.E 12 R ∧
    ∀ T ∈ siegelBlockMatrices g r, (extendModuli (tau2 T)).trace ≤ R → (∀ i j, |lowerUnit T i j| ≤ R) → (∀ i j, |(hSignSq T i j).re| ≤ R) →
      ∃ γ ∈ Γ, FixesLowVectors γ ∧ JordanSl2Decomposition (act2 γ.1 T) := by
  obtain ⟨hR, hκ⟩ := GrowthBounds.large_base_and_genus_le_of_growth G
  obtain ⟨c, -, -, hConstSpec, c0, hcR, -⟩ := GrowthBounds.exists_bounded_theta_constants G
  obtain ⟨c', hNewConstSpec, c1, hNewConstBound⟩ := explicit_reduced_metric_bounds g c c0 R hR hκ hcR
  have p2 : (0 : ℝ) < GrowthBounds.E 2 R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 2))
  obtain ⟨C, hConstBound, hMatrixEstimate⟩ := paired_lie_bounds_of_inputs (κ := SymplecticIndex g) f.nestedBound4 (inv_pos.2 p2) (hR.E 2) (GrowthBounds.up (GrowthBounds.le_E_one_of_Le hR (by
    simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))) (inv_inv _).le
  rw [GrowthBounds.E_comp] at hConstBound
  obtain ⟨Γ, S1, hGammaFamilySpec⟩ := count2 (GrowthBounds.E 10 R) (fun (d : SymplecticIndex g × SymplecticIndex g ⊕ SymplecticIndex g × Fin r ⊕ Fin r × Fin r → ℤ) (γ : SubFamily (g + r)) =>
    intToRat γ.1 = jacobiBlockMatrix (intToRat (of fun i j => d (.inl (i, j)))) ((of fun i j => d (.inr (.inl (i, j)))).map Int.cast)
      ((2 : ℚ)⁻¹ • (of fun i j => d (.inr (.inr (i, j)))).map Int.cast))
    fun d p q a b => Subtype.ext (intToRat_injective (a.trans b.symm))
  have io := GrowthBounds.hMeetEstimate hR hκ
  have hTowerZero := GrowthBounds.le_E 0 R
  refine ⟨Γ, S1.trans (GrowthBounds.le_E_succ_of_Le (k := 11) hR (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := GrowthBounds.le_E_of_le 11 hκ; have := GrowthBounds.le_E_of_le 11 hr; have := GrowthBounds.up (k := 11) (le_refl (GrowthBounds.E 10 R)); repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)), fun T hT t1 t2 hInputSpec => ?_⟩
  obtain ⟨γ, hγ, j⟩ : ∃ γ, FixesLowVectors γ ∧ JordanSl2Decomposition (act2 γ.1 T) := by
    obtain ⟨γ₀, j⟩ := G.red.1 _ hT.2
    obtain ⟨γ, hγ, c, e, hc⟩ := (routing_lower_bound g r).2.2.2 γ₀ (-(intMatrixToReal2 γ₀.1 * lowerUnit T).map Int.floor) ((hSignSq T).map re + (2 : ℝ)⁻¹ • scaledBoxBudget
      (realMatrix ((-(intMatrixToReal2 γ₀.1 * lowerUnit T).map Int.floor).map Int.cast)) (intMatrixToReal2 γ₀.1 * lowerUnit T)) ((((hLevelProps g r).1 T hT).2.1.map _).add
      ((scaledBoxBudget_isSymm _ _).smul _))
    obtain ⟨a1, a2, a3, hMulLeftLe⟩ := action_on_grid_components f hLevelProps (symm_of_fixes_low routing_lower_bound hγ e) e hT
    refine ⟨γ, hγ, a1, a2 ▸ j, fun i k => ?_, fun i k => le_trans (le_of_eq ?_) ((hc i k).trans (by norm_num))⟩
    · rw [a3]
      generalize intMatrixToReal2 γ₀.1 * lowerUnit T = X
      show |X i k + (((-⌊X i k⌋ : ℤ) : ℚ) : ℝ)| ≤ 1
      push_cast
      exact abs_le.2 ⟨by linarith [Int.floor_le (X i k)], by linarith [Int.lt_floor_add_one (X i k)]⟩
    · rw [hMulLeftLe]
      exact congrArg abs ((add_assoc (hSignSq T i k).re (c i k) _).symm.trans (add_right_comm _ _ _))
  obtain ⟨-, γ₀, b, x, -, e⟩ := (routing_lower_bound g r).2.2.1 γ hγ
  obtain ⟨-, a2, a3, hMulLeftLe⟩ := action_on_grid_components f hLevelProps (symm_of_fixes_low routing_lower_bound hγ e) e hT
  obtain ⟨-, -, q, -⟩ := (f.hOneLeL4 g).1 (tau2 T) hT.2
  have hEntryBound := fun i k => (abs_entry_le_trace_of_posSemidef q.posSemidef i k).trans t1
  have hReducedTauAction : IsReduced3 c (act2 γ₀.1 (tau2 T)) := hConstSpec ▸ G.red.2.1 _ (a2 ▸ j.2.1)
  have hGammaEntryBound : ∀ i k, |intMatrixToReal2 γ₀.1 i k| ≤ GrowthBounds.E 8 R := fun i k => (hMatrixEstimate (extendModuli (tau2 T)) _ (fun _ => 1) _ γ₀.1 γ₀⁻¹.1
    (2 * Fintype.card (SymplecticIndex g) + 1) (inverse_scale_bound_of_entry_bound f.hOneLeL4 hT.2 hEntryBound p2 (GrowthBounds.real_le_E_of_le_base 2 le_rfl) (GrowthBounds.real_le_E_succ_of_abs_le (k := 1) hR (by
      have := GrowthBounds.up (k := 1) hTowerZero; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)))
    ((f.nestedBound4 _ Unit _ _ _ c1 (hNewConstBound _ hReducedTauAction).1).1 _ (inv_pos.2 p2) (inv_le_of_inv_le₀ c1 hNewConstSpec)) (by positivity)
    (mul_inverse_block_eq_transpose_action_mul f.hL2 γ₀ hT.2 (hNewConstBound _ hReducedTauAction).1.1) (by rw [intMatrixToReal_inv_mul, trace_one]; linarith) i k).trans
    (GrowthBounds.mul_le_E_succ (k := 7) hR (GrowthBounds.real_le_E_of_le_E hConstBound) (by positivity) (by have := GrowthBounds.up (k := 7) io; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  have hProductEntryBound := abs_mul_entry_le_card_mul hGammaEntryBound t2
  have hTowerLeSelf := le_refl (GrowthBounds.E 8 R)
  have hBEntryBound : ∀ i k, |realMatrix (b.map Int.cast) i k| ≤ GrowthBounds.E 9 R := fun i k => by
    rw [← sub_eq_of_eq_add' a3]
    exact ((abs_sub _ _).trans (add_le_add (j.2.2.1 i k) (hProductEntryBound i k))).trans (GrowthBounds.real_le_E_succ_of_abs_le (k := 8) hR (by have := GrowthBounds.up (k := 8) io; have := GrowthBounds.up (k := 8) hTowerZero; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  have hDimAux := abs_J_entry_le_one (g := g)
  refine ⟨γ, hGammaFamilySpec (Sum.elim (fun p => γ₀.1 p.1 p.2) (Sum.elim (fun p => b p.1 p.2) fun p => x p.1 p.2)) γ ?_ e, hγ, j⟩
  rintro (p | p | ⟨i, k⟩)
  · exact GrowthBounds.real_le_E_of_le_E (hGammaEntryBound p.1 p.2)
  · exact GrowthBounds.real_le_E_of_le_E ((congrArg abs (Rat.cast_intCast (b p.1 p.2))).ge.trans (hBEntryBound p.1 p.2))
  have hAbsSubBound := (abs_sub _ _).trans (add_le_add (abs_mul_entry_le_card_mul (abs_mul_entry_le_card_mul (A := (intMatrixToReal2 γ₀.1 * lowerUnit T)ᵀ) (fun i k => hProductEntryBound k i) hDimAux) hBEntryBound i k)
    (abs_mul_entry_le_card_mul (abs_mul_entry_le_card_mul (A := (realMatrix (b.map Int.cast))ᵀ) (fun i k => hBEntryBound k i) hDimAux) hProductEntryBound i k))
  have hXEntryEq : (x i k : ℝ) = 2 * (hSignSq (act2 γ.1 T) i k).re - 2 * (hSignSq T i k).re - scaledBoxBudget (realMatrix (b.map Int.cast)) (intMatrixToReal2 γ₀.1 * lowerUnit T) i k := by
    rw [hMulLeftLe]
    generalize scaledBoxBudget (realMatrix (b.map Int.cast)) (intMatrixToReal2 γ₀.1 * lowerUnit T) = y
    show _ = 2 * ((hSignSq T i k).re + ((((2 : ℚ)⁻¹ * (x i k : ℚ) : ℚ) : ℝ) + 2⁻¹ * y i k)) - _ - _
    push_cast
    ring
  refine (congrArg abs hXEntryEq).trans_le (((abs_sub _ _).trans (add_le_add (b := 2 + 2 * (R : ℝ)) ?_ hAbsSubBound)).trans
    (GrowthBounds.real_le_E_succ_of_abs_le (k := 9) hR (by have := le_refl (GrowthBounds.E 9 R); have := GrowthBounds.up (k := 9) io; have := GrowthBounds.up (k := 9) hTowerZero; have := GrowthBounds.up (k := 9) hTowerLeSelf; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)))
  have := abs_le.1 (j.2.2.2 i k)
  have := abs_le.1 (hInputSpec i k)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end ZilberPink3.ProjectiveVarieties2
