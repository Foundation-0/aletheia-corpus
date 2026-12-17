/- Reading edition
Combines arithmetic action identities, Killing determinant estimates and bounded coset
representatives to derive the torsion bound from period generation hypotheses.
-/

import P.SpecialPoints.A.ArithmeticBoundsForIntegralDescent
import P.PureShimura.G.GradedAutomorphicFunctionAlgebra
import P.PureShimura.L.LieDomainTransportUnderIsomorphism

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Ackermann2
open PureShimura2 PureShimura2.Datum2 Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.ModularFunctionBounds.GradedRelations Setup6
open W (SubFamily isIrreducibleDatum domainComplexDimension reindexRat)

variable {D : Datum2}

theorem arithmetic_action_one (y : Vec2 D.n ℝ) : act2 (1 : IntGL D.n) y = y := by
  simp [act2, Matrix.map_one]
theorem arithmetic_action_mul (a b : IntGL D.n) (y : Vec2 D.n ℝ) : act2 (a * b) y = act2 a (act2 b y) := by
  rw [← reindex_eq_action, intMatrixToRat_mul, reindexRat_mul, reindex_eq_action, reindex_eq_action]
theorem level_three_action_mem_domain {γ : IntGL D.n} (h : γ ∈ D.level2 3) {y : Vec2 D.n ℝ} (m : y ∈ D.X) : act2 γ y ∈ D.X :=
  reindex_eq_action γ y ▸ (isAutomorphism_of_congruence h).2.2.2 y m
theorem derivation_eq_bot_map_equivariant {α : SquareMatrix D.n ℚ} (a : D.EquivariantBasisChanges D α) {U : RationalSubspace D.n} (h : D.shiftDerivation U = ⊥) :
    D.shiftDerivation (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : RationalSubspace D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem level_three_action_preserves_point {γ : IntGL D.n} (h : γ ∈ D.level2 3) {x : Vec2 D.n ℝ} (c : D.IsSpecialPoint x) : D.IsSpecialPoint (act2 γ x) := by
  have a := isAutomorphism_of_congruence h
  obtain ⟨-, -, -, m, -⟩ := lie_domain_transport_by_isomorphism2 D D (queryKey γ) _ x a (compatible_of_admissible (admissible_minimal_subspace c.1))
  refine ⟨level_three_action_mem_domain h c.1, ?_⟩
  rw [← reindex_eq_action]
  change D.shiftDerivation (D.partner (realMatrix (queryKey γ) *ᵥ x)) = ⊥
  rw [m]
  exact derivation_eq_bot_map_equivariant a c.2
theorem killing_det_nat_abs_add_one_le {B : ℕ} (exists_model_with_given_periods : ScaleAtLeast65536 B) (z : Setup6.SizeAtMost2 D B) : (killingMatrix2 D.L ℤ).det.natAbs + 1 ≤ A 6 B := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (fun i j => (abs_killing_matrix_entry_le3 z i j))
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
  have h' : (killingMatrix2 D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n := by
    have : ((killingMatrix2 D.L ℤ).det.natAbs : ℤ) ≤ ((D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast at h ⊢; exact h
    exact_mod_cast this
  have n1 : D.n ≤ A 0 B := z.1
  have hBLeAZero : B ≤ A 0 B := le_rfl
  have m1 : B * B ≤ A 1 B := segmentProfile exists_model_with_given_periods hBLeAZero hBLeAZero
  have hNMulBSqLeATwo : D.n * (B * B) ≤ A 2 B := segmentProfile exists_model_with_given_periods (up n1) m1
  have hNSqMulBSqLeAThree : D.n * (D.n * (B * B)) ≤ A 3 B := segmentProfile exists_model_with_given_periods (up n1) hNMulBSqLeATwo
  have hProductPowLeAFour : (D.n * (D.n * (B * B))) ^ D.n ≤ A 4 B := scale2 exists_model_with_given_periods hNSqMulBSqLeAThree (up n1)
  have hFactorialLeAFour : D.n.factorial ≤ A 4 B := up (toPoint2 exists_model_with_given_periods n1)
  have hProductBound := segmentProfile exists_model_with_given_periods hFactorialLeAFour hProductPowLeAFour
  exact (Nat.add_le_add_right h' 1).trans (ad exists_model_with_given_periods hProductBound (constantLift exists_model_with_given_periods (by decide)))
theorem identity_map_killing_det_bound : W.AdmissibleExtension D D 1 ((killingMatrix2 D.L ℤ).det.natAbs + 1) ((killingMatrix2 D.L ℤ).det.natAbs + 1) := by
  refine ⟨⟨1, one_pos, by omega, fun i j => ?_⟩, by simp, fun x => by simp, fun y m => by simpa [reindexRat] using m, ?_,
    fun v _ => Submodule.subset_span ⟨1, v, fun z => by simp, by simp⟩⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · push_cast; rw [Int.abs_eq_natAbs]; omega
theorem bounded_coords_arithmetic_action {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {B k c : ℕ} (exists_model_with_given_periods : ScaleAtLeast65536 B) (hn : D.n ≤ B) (hk : k ≤ B) (hc : c ≤ F B)
    (hX : (killingMatrix2 D.L ℤ).det.natAbs + 1 ≤ A 6 B) {t : IntGL D.n} {w : Vec2 D.n ℝ}
    (st : CellAssignment ((D.n * F B + 1) ^ B) t)
    (al : hasBoundedCoords ℝ (F (((killingMatrix2 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B)) w) : hasBoundedCoords ℝ (hxPolar F B) (act2 t w) := by
  have hContains5 : ScaleAtLeast65536 (F B) := exists_model_with_given_periods.trans (le_apply_of_ground_relation g B)
  have a1 : (killingMatrix2 D.L ℤ).det.natAbs + 1 + B ≤ A 7 B := ad exists_model_with_given_periods hX (standardProductBasis le_rfl)
  have a2 : (killingMatrix2 D.L ℤ).det.natAbs + 1 + B + k ≤ A 8 B := ad exists_model_with_given_periods a1 (standardProductBasis hk)
  have a3 : (killingMatrix2 D.L ℤ).det.natAbs + 1 + B + k + 2 ≤ A 0 (F B) := (up (ad exists_model_with_given_periods a2 (constantLift exists_model_with_given_periods (by decide))) (by decide : 9 ≤ 9)).trans (g.le B)
  have hDetPowAddBLeATwo : ((killingMatrix2 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B ≤ A 2 (F B) := ad hContains5 (scale2 hContains5 a3 hc) (standardProductBasis (le_apply_of_ground_relation g B))
  have hFDetBoundLeTripleF : F (((killingMatrix2 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B) ≤ F (F (F B)) :=
    g.mono ((up hDetPowAddBLeATwo (by decide : 2 ≤ 9)).trans (g.le _))
  have s1 : D.n * F B ≤ A 1 (F B) := segmentProfile hContains5 (hn.trans (le_apply_of_ground_relation g B)) le_rfl
  have s2 : D.n * F B + 1 ≤ A 2 (F B) := ad hContains5 s1 (constantLift hContains5 (by decide))
  have hPowBLeAThree : (D.n * F B + 1) ^ B ≤ A 3 (F B) := scale2 hContains5 s2 (standardProductBasis (le_apply_of_ground_relation g B))
  have hPowBLeTripleF : (D.n * F B + 1) ^ B ≤ F (F (F B)) := ((up hPowBLeAThree (by decide : 3 ≤ 9)).trans (g.le _)).trans (le_apply_of_ground_relation g _)
  have hTripleFBound : ScaleAtLeast65536 (F (F (F B))) := (hContains5.trans (le_apply_of_ground_relation g _)).trans (le_apply_of_ground_relation g _)
  have K2 : 2 ≤ F (F (F B)) := (show 2 ≤ 65536 by decide).trans hTripleFBound
  have fin : A 1 (F (F (F B))) ≤ hxPolar F B := outputMatrix g (i := 3) (j := 1) le_rfl
  intro j
  change flagWeightsSatisfy (hxPolar F B) (∑ l, ((t.1 j.1 l : ℤ) : ℝ) * w l)
  have hm : ∀ l ∈ (Finset.univ : Finset (Fin D.n)), flagWeightsSatisfy (AlgebraicHeight.scale2^[4] (F (F (F B)))) (((t.1 j.1 l : ℤ) : ℝ) * w l) := fun l _ =>
    AlgebraicHeight.bounded_mul6 (AlgebraicHeight.of_int_cast_abs_le ((st j.1 l).1.trans (by exact_mod_cast hPowBLeTripleF)) (by omega)) (AlgebraicHeight.alg_bound_mono (al (l, ())) hFDetBoundLeTripleF) K2
  have hs := AlgebraicHeight.bounded_sum4 (s := Finset.univ) (by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (hn.trans ((le_apply_of_ground_relation g B).trans ((le_apply_of_ground_relation g _).trans (le_apply_of_ground_relation g _)))).trans (AlgebraicHeight.ground_le_iterated_scale 4 _)) hm
  exact AlgebraicHeight.alg_bound_mono hs (by rw [← Function.iterate_add_apply]; exact (AlgebraicHeight.iterate_le_A_one_of_large hTripleFBound).trans fin)
theorem torsion_bound_from_period_generation : IrreducibleFormBoundsFromRowSchedules := fun cos F g red consequence_of_torsion_point_inputs dim hDimAux D R s hSCondition => by
  have e0 : ∀ B, F B ≤ hxPolar F B := fun B => nat_le_iterate_of_bound g (j := 0) (by decide)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro B hB Γ k n f lv sec li
    have hDim12 := bounded_datum_mono4 s hB
    have exists_model_with_given_periods : ScaleAtLeast65536 B := hDim12.1
    obtain ⟨c, hc, e⟩ := dim D B hDim12 hSCondition
    have h := e D 1 _ Γ B k n (fun i y => f y i) hSCondition le_rfl identity_map_killing_det_bound lv sec li
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have hContains5 : ScaleAtLeast65536 (F B) := exists_model_with_given_periods.trans (le_apply_of_ground_relation g B)
    have x0 : (killingMatrix2 D.L ℤ).det.natAbs + 1 + 2 ≤ A 0 (F B) :=
      (up (ad exists_model_with_given_periods (killing_det_nat_abs_add_one_le exists_model_with_given_periods (size_at_most_of_bounded_datum hDim12)) (constantLift exists_model_with_given_periods (by decide))) (by decide : 7 ≤ 9)).trans (g.le B)
    have p1 : ((killingMatrix2 D.L ℤ).det.natAbs + 1 + 2) ^ c ≤ A 1 (F B) := scale2 hContains5 x0 hc
    exact (segmentProfile hContains5 p1 (standardProductBasis (le_apply_of_ground_relation g B))).trans (nat_le_iterate_of_bound g (by decide))
  · intro B hB Γ k hk f lv sec hf
    have hDim12 := bounded_datum_mono4 s hB
    have exists_model_with_given_periods : ScaleAtLeast65536 B := hDim12.1
    obtain ⟨c, hc, e⟩ := hDimAux D.n B exists_model_with_given_periods hDim12.2.1.1
    refine e D _ le_rfl hSCondition identity_map_killing_det_bound.2.2.2.2.1 Γ B k f lv sec fun y sp => ?_
    have hRLeDetPowAddB : R ≤ ((killingMatrix2 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B := hB.trans le_add_self
    obtain ⟨⟨γ, hγ, cm, al⟩, -⟩ := consequence_of_torsion_point_inputs D _ y (bounded_datum_mono4 s hRLeDetPowAddB) (ModularFunctionBounds.GaloisTransferData.mono27 sp le_self_add)
    have gen := (red D B hDim12).2.2 3 (by decide) ((show 3 ≤ 65536 by decide).trans exists_model_with_given_periods)
    obtain ⟨t, ht, st, hδ⟩ := cos D (F B) B Γ gen lv γ⁻¹ (inv_mem hγ)
    have hYMemDomain : y ∈ D.X := sp.1.1
    have hDoubleActionMemDomain : act2 t (act2 γ y) ∈ D.X := level_three_action_mem_domain ht (level_three_action_mem_domain hγ hYMemDomain)
    have ye : y = act2 (γ⁻¹ * t⁻¹) (act2 t (act2 γ y)) := by
      rw [← arithmetic_action_mul, ← arithmetic_action_mul, show γ⁻¹ * t⁻¹ * t * γ = 1 by group, arithmetic_action_one]
    have hSectionEq := (mem_coefficientSpace_iff2.1 sec).2 _ hδ _ hDoubleActionMemDomain
    rw [ye, hSectionEq, hf _ ⟨level_three_action_preserves_point ht cm, bounded_coords_arithmetic_action g exists_model_with_given_periods hDim12.2.1.1 hk hc (killing_det_nat_abs_add_one_le exists_model_with_given_periods (size_at_most_of_bounded_datum hDim12)) st al⟩, mul_zero]
  · intro B hB M lv
    obtain ⟨h1, h2⟩ := (red D B (bounded_datum_mono4 s hB)).2.2 M lv.1 lv.2.2
    have l := e0 B
    have sg : ∀ γ : IntGL D.n, CellAssignment (F B) γ → CellAssignment (hxPolar F B) γ := fun γ h i j =>
      ⟨(h i j).1.trans (by exact_mod_cast l), (h i j).2.trans (by exact_mod_cast l)⟩
    exact ⟨h1.trans (Subgroup.closure_mono fun γ h => ⟨h.1, sg γ h.2⟩), fun γ m => (h2 γ m).imp fun t h => ⟨sg t h.1, h.2⟩⟩
end PureShimuraBounds2.Ackermann2
