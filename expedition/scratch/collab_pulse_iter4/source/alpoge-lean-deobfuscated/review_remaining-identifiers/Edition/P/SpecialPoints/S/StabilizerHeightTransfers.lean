/- Reading edition
Compares iterates of a growth function with Ackermann-type bounds, proves monotonicity of
bounded data, and transfers height bounds to theta values and factorial-scaled algebraic
numbers.
-/

import P.SpecialPoints.Q.QuantitativeDoubleCosetConditions
import P.SpecialPoints.T.TorsionValueReductionStatements
import P.SpecialPoints.A.AckermannBoundMonotonicity
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.SpecialPoints.A.AckermannIterationScaleCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.EffectiveStabilizerBounds
open PureShimura2 Setup6 Matrix
variable {F : ℕ → ℕ} {S : Scheme2} {D : Datum2} {R R' a b i j : ℕ}
theorem nine_mul_level_le_iterate (g : MonotoneWithAckermannLowerBound F) (i x : ℕ) : A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← A_comp_eq_add]; exact (g.le _).trans (g.mono h)
theorem st' (g : MonotoneWithAckermannLowerBound F) (i k : ℕ) (h : a ≤ A j (F^[i] R)) (l : j + 9 * i ≤ 9 * k := by decide) : a ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show i ≤ k by omega)
  exact h.trans ((ack_iterate_mono_index (by omega)).trans ((nine_mul_level_le_iterate g m _).trans_eq (Function.iterate_add_apply F m i R).symm))
theorem flag_weights_satisfy_mono {K : Type} [CommRing K] {z : K} (h : flagWeightsSatisfy a z) (l : a ≤ b) : flagWeightsSatisfy b z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (by exact_mod_cast l), h.2.2.2⟩
theorem is_bounded_datum_mono3 (h : isBoundedDatum D a) (l : a ≤ b) : isBoundedDatum D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => flag_weights_satisfy_mono (h.2.2 j) l⟩
theorem size_at_most_of_bounded_datum (h : isBoundedDatum D R) : Setup6.SizeAtMost2 D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem theta_value_bound_of_torsion (g : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) {y} (sd : isBoundedDatum D R) (cm : ThetaCoordinateBounds.fiberTranslationCentralizer D R y) : ThetaCoordinateBounds.HasBoundedProjectiveCoords (A 5 (F R)) ((S.C D).θ 3 y) := by
  have exists_model_with_given_periods : ScaleAtLeast65536 (F R) := sd.1.trans ((standardProductBasis le_rfl).trans (g.le R))
  have lv : logT 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  have hR := (nm.nm D 3 R sd lv).r
  have h := nm.inducedMap D D 0 y 3 3 R sd sd lv lv (fun _ _ => ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using le_trans (by decide) sd.1,
    fun i => by
      have : (1 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) sd.1
      rw [Polynomial.coeff_X]; split_ifs <;> simp [this], by simp⟩) cm.2 ⟨fun x => by simp, ⟨by simp [realMatrix], cm.1.2⟩, fun x _ => by
        simpa [realMatrix] using cm.1.1⟩
  have c0 : lexKey ℂ Unit = 0 := Fintype.card_empty
  have c1 : lexKey ℂ ((Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card ((Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (Setup6.ad (j := 0) exists_model_with_given_periods hR hR)
  have c2 : lexKey ℂ (Unit × (Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card (Empty ⊕ (Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (Setup6.ad (j := 0) exists_model_with_given_periods hR hR)
  have d := (K.everyAtom.right_base_of_compatible_forms ℂ _ _ _ (hundred_le_lam (j := 1) exists_model_with_given_periods) c2 c1).2.2.2.2.2.2 complexEquality _ _ (K.everyAtom.right_base_of_compatible_forms ℂ _ _ _ (hundred_le_lam (j := 1) exists_model_with_given_periods) (c0.trans_le (Nat.zero_le _)) c1).2.2.1
    (fun w a w' a' e => h w a w' a' fun P Q p q => e P Q ⟨standardProductBasis p.1, fun m => height_bound_mono6 (p.2 m) (standardProductBasis le_rfl)⟩ ⟨standardProductBasis q.1, fun m => height_bound_mono6 (q.2 m) (standardProductBasis le_rfl)⟩)
  obtain ⟨b, ⟨x, -, s, s', -, s0, e⟩, hBSpec⟩ := (K.everyAtom.complex_fiber_witnesses _ _ _ (hundred_le_lam (j := 1) (hundred_le_lam (j := 1) exists_model_with_given_periods)) (c0.trans_le (Nat.zero_le _)) (standardProductBasis c1) _ d () ()
    (_, _) ⟨D.y₀, mem_connectedComponentIn D.mem, 1, 1, one_ne_zero, one_ne_zero, rfl⟩).1
  have a := K.everyAtom.coordinate_height_transfer.1 _ _ _ (hundred_le_lam (j := 2) (hundred_le_lam (j := 1) (hundred_le_lam (j := 1) exists_model_with_given_periods))) (c0.trans_le (Nat.zero_le _)) (standardProductBasis (standardProductBasis c1)) () b (fun j => j.elim) hBSpec
  subst e
  refine ⟨((S.C D).base 3 three_pos dvd_rfl).1.model.ne y cm.1.1, s', s0, fun i => ?_⟩
  have := a (.inr (i, ()))
  simp only [realMatrix, A_comp_eq_add, Matrix.map_zero _ Rat.cast_zero, zero_mulVec, zero_add] at this
  exact this
theorem factorial_scaled_integral_bound (exists_model_with_given_periods : ScaleAtLeast65536 b) {z : ℂ} (h : flagWeightsSatisfy b z) : W.IsBoundedAlgebraic (A 2 b : ℕ) (b.factorial * z) := ⟨(K.everyAtom.algebraic_height_properties b z h).2.2.2.2.1, fun σ => by
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (K.everyAtom.algebraic_height_properties b _ ((K.everyAtom.algebraic_height_properties b z h).2.2.2.1 σ)).1 (Nat.cast_nonneg _)).trans
    (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  exact_mod_cast segmentProfile exists_model_with_given_periods (toPoint2 (j := 0) exists_model_with_given_periods le_rfl) (Setup6.ad (j := 0) (b := 1) exists_model_with_given_periods le_rfl (constantLift exists_model_with_given_periods (by decide)))⟩
theorem theta_value_bound_iterated (g : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) (sp : ThetaCoordinateBounds.SubFamilyStable F) {y} (sd : isBoundedDatum D R) (h : W.SubFamily D R y) :
    W.HasBoundedRepresentative (A 7 (F^[2] R) : ℕ) ((S.C D).θ 3 y) := by
  obtain ⟨γ, m, c⟩ := (sp D R y sd h).1
  have l := J.le_ground_apply g R
  obtain ⟨-, s, s0, p⟩ := theta_value_bound_of_torsion g nm (is_bounded_datum_mono3 sd l) c
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨r, hrMem, e⟩ := (b.sep y h.1.1 _ c.1.1).2 ⟨γ, m, rfl⟩
  refine ⟨b.model.ne y h.1.1, _ * (s * r), mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) (mul_ne_zero s0 hrMem), fun i => ?_⟩
  have := factorial_scaled_integral_bound (hundred_le_lam ((sd.1.trans l).trans (J.le_ground_apply g _))) (p i)
  rwa [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc s, ← mul_assoc, A_comp_eq_add] at this
theorem bounded_field_point_existence (g : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) (cm : ValuationMatrixBounds.IsSpecialPoint F) : EffectiveBounds3.boundedFieldPointExistence S (hxPolar F) := fun D R b sd lb => by
  obtain ⟨y, m, c⟩ := cm D R _ sd le_rfl
  have l := J.le_ground_apply g R
  have l' := J.le_ground_apply g (F R)
  have exists_model_with_given_periods : ScaleAtLeast65536 (A 5 (F (F R))) := hundred_le_lam ((sd.1.trans l).trans l')
  obtain ⟨-, s, s0, p⟩ := theta_value_bound_of_torsion g nm (is_bounded_datum_mono3 sd l) ⟨⟨m.1, c.2⟩, c.1⟩
  have a : ∀ z ∈ insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i), flagWeightsSatisfy (A 5 (F (F R))) z :=
    Set.forall_mem_insert.2 ⟨flag_weights_satisfy_mono (nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩).ζ (standardProductBasis l'), Set.forall_mem_range.2 p⟩
  obtain ⟨-, -, ζ, -, i, e, -, f⟩ := K.everyAtom.kerFixedField _ _ exists_model_with_given_periods a
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i))) :=
    e ▸ IntermediateField.adjoin.finiteDimensional i.tower_top
  have u := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem ((S.C D).ζ 3)
    (Set.mem_range_self (f := fun i => s * (S.C D).θ 3 y i) i))
  refine ⟨y, _, ⟨m.1, fd, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _), fun i j => mul_div_mul_left _ _ s0 ▸ div_mem (u i) (u j)⟩,
    ⟨b.cast_nonneg, _ * s, mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) s0, fun i => ?_⟩,
    (st' g 2 99 ((@f ⟨⟩).1.trans_eq A_comp_eq_add)).trans lb⟩
  rw [mul_assoc]
  exact ⟨mul_mem (natCast_mem _ _) (u i), (factorial_scaled_integral_bound exists_model_with_given_periods (p i)).1, fun σ => ((factorial_scaled_integral_bound exists_model_with_given_periods (p i)).2 σ).trans
    (Real.exp_le_exp.2 (Nat.cast_le.2 ((st' g 2 99 A_comp_eq_add.le).trans lb)))⟩
end PureShimuraBounds2.EffectiveStabilizerBounds
