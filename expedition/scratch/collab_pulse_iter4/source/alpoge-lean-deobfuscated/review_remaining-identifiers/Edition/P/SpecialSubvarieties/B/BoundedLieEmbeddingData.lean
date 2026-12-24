/- Reading edition
Constructs bounded Lie algebra embeddings with integral adjoints, bounds coordinates of
points whose images are bounded, and produces a bounded family of characters attached to a
bounded point.
-/

import P.SpecialSubvarieties.B.BoundedCoordinateInstances

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace ShimuraComponentBounds.E
open Matrix PureShimura2 PureShimura2.L MixedShimura3 PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight Filter
open MixedShimura3.S hiding exists_symplectic_basis_of_nondegenerate2 ArithmeticCompatibleForms
open PureShimuraBounds2 (ScaleAtLeast65536 A flagWeightsSatisfy hasBoundedCoords FiniteCoords lexKey realOrder)
variable {s : Sc} {n m g r i j l R : ℕ} {D : ActionCompatibilityData n}

theorem exists_bounded_lie_embedding [u : BoxRow s D.L 0] [smallCols ℚ s D.w 0] : ∃ (m : ℕ) (L' : LieLattice2 m), ∃ α β, IntegralAdjoints D L' α β ∧ BoxRow s L' 60 ∧ smallCols ℚ s α 60 := by
  have := u.dim
  obtain ⟨M, _, hM⟩ : ∃ M : Matrix (Fin n × Fin n) (Fin n) ℚ, smallCols ℚ s M 11 ∧ ∀ x, M *ᵥ x = 0 ↔ jNumeratorPoly2 D ℚ * ad D.L ℚ x = 0 :=
    ⟨of fun p k => (jNumeratorPoly2 D ℚ * (D.L.c k).map (Int.cast : ℤ → ℚ)) p.1 p.2, ⟨degreeBlock s _⟩, fun x => by
      simp [funext_iff, ← Matrix.ext_iff, ad, Matrix.mul_sum, Matrix.sum_apply, mulVec, dotProduct, mul_comm (x _)]⟩
  obtain ⟨m, l, p, d, a⟩ := exists_row_submatrix_with_same_kernel M
  have : levelPowerOperator s m 0 := ⟨l.trans (le_affineLineGrading_of_le s _ 0)⟩
  have : smallCols ℚ s (M.submatrix p id) 11 := ⟨degreeBlock s _⟩
  replace a := fun x => (a x).trans (hM x)
  generalize M.submatrix p id = α at *
  obtain ⟨β, _, b⟩ : ∃ β : Matrix (Fin n) (Fin m) ℚ, smallCols ℚ s β 22 ∧ α * β = 1 :=
    have : smallCols ℚ s (α * αᵀ) 13 := ⟨degreeBlock s _⟩
    ⟨αᵀ * (α * αᵀ)⁻¹, ⟨degreeBlock s _⟩, by rw [← Matrix.mul_assoc, mul_nonsing_inv _ d]⟩
  choose c hc using fun i j k => den everyAtom.algebraic_height_properties (flagWeightsSatisfy_of_poly s 31 (q := (α * ad D.L ℚ (β *ᵥ Pi.single i 1) * β) j k))
  have hPos13 : ((s.affineLineGrading 31).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have : smallCols ℚ s ((s.affineLineGrading 31).factorial : ℚ) 33 := inferInstance
  generalize ((s.affineLineGrading 31).factorial : ℚ) = N at *
  have b' : (N⁻¹ • α) * (N • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hPos13, b]
  have a' : ∀ x, (N⁻¹ • α) *ᵥ x = 0 ↔ _ := fun x => by rw [smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero hPos13), a]
  obtain ⟨L', q⟩ := exists_lie_lattice_of_integral_quotient (L := D.L) b' (fun x y h => by
    rw [a'] at h ⊢
    rw [ad_bracket_eq_commutator, mul_sub, ← mul_assoc, ← mul_assoc, h, ← projZero_ad_projZero, mul_assoc _ _ (ad _ _ y), h]; simp) (fun i => of (c i)) fun i => by
      rw [smul_mulVec, ad_smul, Matrix.smul_mul, Matrix.mul_smul α, inv_smul_smul₀ hPos13, Matrix.mul_smul]
      exact Matrix.ext (hc i)
  refine ⟨m, L', _, jNumeratorPoly2 D ℚ * (N • β), ⟨by rw [← Matrix.mul_assoc, invariant_under_grade_zero_projection fun x => (a' x).2, b'], by rw [← Matrix.mul_assoc, projZero_idempotent], a', q⟩,
    ⟨le_affineLineGrading_of_le s _ _, fun i j k => int_abs_le_of_height_bound everyAtom.algebraic_height_properties ?_⟩, ⟨degreeBlock s _⟩⟩
  have := flagWeightsSatisfy_of_poly s 60 (q := (N⁻¹ • α * ad D.L ℚ ((N • β) *ᵥ Pi.single i 1) * N • β) j k)
  rw [q, mulVec_mulVec, Matrix.mul_assoc, b', one_mulVec, Matrix.mul_one] at this
  simpa [ad, Pi.single_apply] using this
variable (B : ScaleAtLeast65536 R) [u : BoxRow (hcLe3 B) D.L 0] [smallCols ℚ (hcLe3 B) D.w 0] {y : Vec2 n ℝ} (h : IsHodgeGenerator D y)
include h
theorem sub_mem_comm {L' : LieLattice2 m} {α β} (a : IntegralAdjoints D L' α β) [smallCols ℚ (hcLe3 B) α 0] [smallCols ℝ (hcLe3 B) (hqMem3 ℝ α *ᵥ y) 0] : hasBoundedCoords ℝ (A 60 R) y := by
  have := u.dim
  have := everyAtom.real_equivalence_extension.hcLe3 B
  have d : ∃ k ≤ 50, IsBoundedDefinable realOrder (hcLe3 B) (fun _ (p : Vec2 n ℝ × Unit) => IsHodgeGenerator D p.1 ∧ hqMem3 ℝ α *ᵥ p.1 = hqMem3 ℝ α *ᵥ y) k := by
    unfold MixedShimura3.IsHodgeGenerator
    refine ⟨_, ?_, inferInstance⟩
    decide
  obtain ⟨k, l, d⟩ := d
  have : levelPowerOperator (hcLe3 B) (lexKey ℝ (Vec2 n ℝ)) 55 := ⟨le_affineLineGrading_of_le _ _ _⟩
  refine (output everyAtom.real_fiber_witnesses everyAtom.coordinate_height_transfer B (d.comp _ _ _ (h' := modular_uniform_below_budget d.c)).up ⟨h, rfl⟩ ?_).al
  have f : ∀ x, Continuous fun z => (1 + ad D.L ℝ (z - x) ^ 2).det := fun x => (continuous_const.add
    (((adLinear D.L ℝ).continuous_of_finiteDimensional.comp (continuous_sub_right x)).pow 2)).matrix_det
  obtain ⟨t, -, c, e⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun x => {x})
    (s := {z | IsHodgeGenerator D z ∧ hqMem3 ℝ α *ᵥ z = hqMem3 ℝ α *ᵥ y}) fun x m => eventually_nhdsWithin_iff.2
      (((f x).continuousAt.eventually_ne (y := 0) (by simp [ad_zero])).mono fun z o m' => by
      have q : hqMem3 ℝ α *ᵥ (z - x) = 0 := by rw [mulVec_sub, m.2, m'.2, sub_self]
      have e : ad D.L ℝ (z - x) = 0 := ((isUnit_iff_isUnit_det _).2 o.isUnit).mul_left_eq_zero.1 (by
        linear_combination (norm := noncomm_ring) a.ResidueVector m'.1 m.1 q)
      exact sub_eq_zero.1 (a.matrixCentralizer h (sub_mem (S := Submodule ℝ _) m'.1.1 m.1.1) q (by simp [killing_eq_trace_ad_mul, e]) (by simp [killing_eq_trace_ad_mul, e])))
  exact c.mono (e.trans (Set.biUnion_of_singleton t).le)
theorem exists_bounded_characters [smallCols ℝ (hcLe3 B) y 0] : ∃ r ≤ n + 1, ∃ χ : Fin r → Vec2 n ℚ, (∀ j, S.ArithmeticCompatibleForms D y (splitting_map ℝ (χ j))) ∧ SeparatedByPoints D χ ∧ hasBoundedCoords ℚ (A 45 R) χ := by
  have := u.dim
  have := everyAtom.real_equivalence_extension.hcLe3 B
  obtain w | w := normalizedDeviationSum h
  · exact ⟨0, Nat.zero_le _, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩, fun j => j.1.elim0⟩
  obtain ⟨χ, c, p⟩ := everyAtom.exists_finite_valuation_conditions (Fin n) _ (S.ArithmeticCompatibleForms D y) ((hcLe3 B).exists_model_with_given_periods 30) (le_affineLineGrading_of_le _ _ _) (predicate_bound_of_prod_unit (hcLe3 B) 30 (S := fun _ χ =>
    ∀ v ∈ inducedMap D.L D.w ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v))
    ⟨_, mem_interior_iff_mem_nhds.2 (compatibleForms_eventually_near fun u q => (h.2.2.1.choose_spec u q).2)⟩
  rw [show A 5 ((hcLe3 B).affineLineGrading 30) = (hcLe3 B).affineLineGrading 35 from ackIterate_add 5 30 R] at c p
  have : smallCols ℚ (hcLe3 B) χ 35 := ⟨fun y => c y.1⟩
  have hPos13 : 0 < (hcLe3 B).affineLineGrading 35 := P.eq_zero_of_zsmul_eq_zero ((hcLe3 B).exists_model_with_given_periods _)
  have : levelPowerOperator (hcLe3 B) ((hcLe3 B).affineLineGrading 35) 35 := inferInstance
  generalize (hcLe3 B).affineLineGrading 35 = N at *
  refine ⟨n + 1, le_rfl, Fin.cons χ fun i => χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1, Fin.cases (p _ ((dist_self _).trans_le (by positivity)))
    fun i => p _ ((dist_pi_le_iff (by positivity)).2 fun j => ?a), .inr ⟨n.succ_ne_zero, w, N, fun i => ⟨i.succ, 0, fun x => ?b⟩⟩,
    fun ⟨j, z⟩ => Fin.cases (flagWeightsSatisfy_of_poly (hcLe3 B) 45 (q := χ z.1)) (fun i => flagWeightsSatisfy_of_poly (hcLe3 B) 45 (q := (χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1 : Vec2 n ℚ) z.1)) j⟩
  case a =>
    by_cases e : j = i <;> simp [MixedShimura3.splitting_map, e]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    field_simp; ring
end ShimuraComponentBounds.E
