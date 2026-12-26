/- Reading edition
Bounds entries of idempotents commuting with the adjoint action, controls denominators of
rational relations and reduces matrix difference spans to bounded group elements.
-/

import P.SpecialPoints.M.MonotonicityOfTorsionValueBounds
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialPoints.S.ScaleBoundsForLieDomainOperations
import P.PureShimura.S.SpanProjectionOfDomain
import P.PureShimura.C.CoherentConjugatorSequenceConstruction

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.ThetaNormalization2
open PureShimura2 PureShimuraBounds2.K Matrix Filter Topology
variable {D : Datum2} {R : ℕ}
theorem countable_ad_commuting_idempotents : {p : SquareMatrix D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x}.Countable := by
  have : SecondCountableTopology (SquareMatrix D.n ℂ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℂ))
  have := (discreteTopology_subtype_iff (S := {p : SquareMatrix D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x})).2 fun p ⟨a, b⟩ => by
    have k : Continuous fun x : SquareMatrix D.n ℂ => (1 - (x - p) * (x - p)).det :=
      (continuous_const.sub ((continuous_id.sub continuous_const).matrix_mul (continuous_id.sub continuous_const))).matrix_det
    refine inf_principal_eq_bot.2 (eventually_nhdsWithin_iff.2 (((k.continuousAt (x := p)).eventually_ne (y := 0) (by simp)).mono
      fun x n m ⟨a', b'⟩ => m (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 n.isUnit).mul_left_eq_zero.1 ?_))))
    have c : p * x = x * p := scaleFactor5.SpanProjection.IsAdCompatible.mul_eq_smul_one_of_reverse b b'
    have e1 : x * (x * p) = x * p := by rw [← mul_assoc, a']
    have e2 : p * (x * p) = x * p := by rw [← c, ← mul_assoc, a]
    simp only [mul_sub, sub_mul, mul_one, a, a', c, e1, e2]
    abel
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
theorem commuting_idempotent_entry_bound (h : isBoundedDatum D R) {p : SquareMatrix D.n ℂ} (a : p * p = p) (b : ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x) (i j) : flagWeightsSatisfy (A 4 R) (p i j) := by
  have : BoxRow (hFrame7 h.1) D.L 0 := ⟨h.2.1⟩
  have d : coeffBound2 (A 1 R) fun q : Unit × SquareMatrix D.n ℂ => q.2 * q.2 = q.2 ∧ ∀ x, ad D.L ℂ x * q.2 = q.2 * ad D.L ℂ x := predicate_bound_ack_six h.1
  have c : lexKey ℂ (SquareMatrix D.n ℂ) ≤ A 1 R := le_ack_six_of_scale_bound h.1 _
  have r : firstRadius ℂ (A 2 (A 1 R)) () p := ((everyAtom.complex_fiber_witnesses Unit _ _ ((hcLe3 h.1).exists_model_with_given_periods 1) (Nat.zero_le _) c _ d () () p ⟨a, b⟩).2 countable_ad_commuting_idempotents).1
  rw [ack_iterate_comp] at r
  have t : hasBoundedCoords ℂ (A 1 (A 3 R)) p := everyAtom.coordinate_height_transfer.1 Unit _ _ ((hcLe3 h.1).exists_model_with_given_periods 3) (Nat.zero_le _) (c.trans (ack_iterate_mono_index2 (by omega) R)) _ _ (·.elim) r
  rw [ack_iterate_comp] at t
  exact t (i, j, ())
theorem projector_entry_bound_over_field (h : isBoundedDatum D R) {k : Type} [Field k] (f : k →+* ℂ) {p : SquareMatrix D.n k} (c : scaleFactor5.ProjectionAlgebra.IsAdCompatible p) (i j) : flagWeightsSatisfy (A 4 R) (p i j) :=
  P.bound_of_injective_map f (commuting_idempotent_entry_bound h (c.map f).id (fun x => ((c.map f).r x).trans ((c.map f).l x).symm) i j)
theorem domain_projection_entry_bounds (flip_conjugate_holds : scaleFactor5.CompactProjectionLaws) : DomainProjectionEntryBounds (A 20) := fun _ R _ h e i j => weight_mono4 (projector_entry_bound_over_field h Complex.ofRealHom (scaleFactor5.ProjectionLimits.slotOf flip_conjugate_holds e) i j) (ack_iterate_mono_index2 (by omega) R)

theorem rel {ι τ : Type} [Fintype ι] (b : ScaleAtLeast65536 R) (l : Fintype.card (Option ι) ≤ R) (w : Option ι → τ → ℚ) (hw : ∀ o t, flagWeightsSatisfy R (w o t))
    {c : ι → ℚ} (e : ∀ t, ∑ j, c j * w (some j) t = w none t) :
    ∃ c : ι → ℚ, (∀ t, ∑ j, c j * w (some j) t = w none t) ∧ ∀ j, ∃ z : ℤ, ((A 1 R).factorial : ℚ) * c j = z := by
  have u : ∀ x : Option ι → ℚ, (∀ l ∈ Set.range fun t o => (w o t : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔
      ∀ t, w none t * x none + ∑ j, w (some j) t * x (some j) = 0 := fun x => Set.forall_mem_range.trans (forall_congr' fun t => by
    rw [dotProduct, Fintype.sum_option]; norm_cast)
  obtain ⟨x, ⟨x1, hx2⟩, hxSpec⟩ := (everyAtom.bounded_integral_kernel (Option ι) R (Set.range fun t o => (w o t : ℂ)) b l (by
    rintro _ ⟨t, rfl⟩ o; exact P.height_bound_map (Rat.castHom ℂ) (hw o.1 t))).2 (.X none) (by
      rw [MvPolynomial.totalDegree_X]; exact le_trans (by norm_num) b) ⟨fun o => o.elim (-1) c, (u _).2 fun t => by
        simp only [Option.elim, mul_comm (w _ t), e]; ring, by simp⟩
  rw [MvPolynomial.eval_X, Rat.cast_ne_zero] at hxSpec
  choose y hy using fun o => (⟨_, (Rat.den_eq_one_iff _).1 (hx2 o).1⟩ : ∃ z : ℤ, (z : ℚ) = x o)
  refine ⟨fun j => -x (some j) / x none, fun t => ?_, fun j => ?_⟩
  · refine mul_right_cancel₀ hxSpec ?_
    rw [eq_neg_of_add_eq_zero_left ((u x).1 x1 t), Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  · have a := (hx2 none).2
    rw [← hy] at a hxSpec
    have a' : |y none| ≤ A 1 R := by exact_mod_cast a
    obtain ⟨q, hq⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (Int.cast_ne_zero.1 hxSpec))
      (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le a'))))
    refine ⟨-(q * y (some j)), ?_⟩
    show _ * (-x (some j) / x none) = _
    rw [← Int.cast_natCast, hq, ← hy none, ← hy (some j)]
    push_cast
    field_simp
theorem matrix_diff_span_le_bounded_span {n b : ℕ} {Γ : Subgroup (IntGL n)} (nb : n ≤ b) (exists_injective_family_of_distinct_fibers : 1 ≤ b) (gen : Γ ≤ Subgroup.closure {γ ∈ Γ | CellAssignment b γ}) :
    Submodule.span ℚ ((fun γ => castMap2 γ - 1) '' (Γ : Set (IntGL n))) ≤
      Submodule.span ℚ ((fun γ => castMap2 γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (n * n + 1) : ℕ)}) := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Submodule ℚ (SquareMatrix n ℚ), ∀ k, W k =
    Submodule.span ℚ ((fun γ => castMap2 γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (k + 1) : ℕ)}) := ⟨_, fun _ => rfl⟩
  have hMono : Monotone W := fun k l q => by
    rw [hW, hW]
    exact Submodule.span_mono (Set.image_mono fun γ m => ⟨m.1, fun i j => (m.2 i j).trans
      (Int.ofNat_le.2 (Nat.pow_le_pow_right (Nat.mul_pos exists_injective_family_of_distinct_fibers exists_injective_family_of_distinct_fibers) (Nat.succ_le_succ q)))⟩)
  obtain ⟨k, hkLe, hWStep⟩ : ∃ k ≤ n * n, W (k + 1) ≤ W k := by_contra fun z => by
    have a : ∀ k ≤ n * n + 1, k ≤ Module.finrank ℚ (W k) := fun k => k.rec (fun _ => Nat.zero_le _) fun k ih l =>
      (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (hMono k.le_succ) fun q => z ⟨k, by omega, q⟩))
    have := (a _ le_rfl).trans (Submodule.finrank_le _)
    simp [Module.finrank_matrix] at this
  have st : ∀ s ∈ Γ, (∀ i j, |s.1 i j| ≤ b) → ∀ γ, castMap2 γ - 1 ∈ W k → castMap2 (s * γ) - 1 ∈ W k := fun s m q γ x => by
    have s1 : castMap2 s - 1 ∈ W k := hMono k.zero_le (by
      rw [hW]
      exact Submodule.subset_span ⟨s, ⟨m, fun i j => (q i j).trans (Int.ofNat_le.2 (by simpa using Nat.le_mul_self b))⟩, rfl⟩)
    have id : ∀ γ, castMap2 (s * γ) - 1 = castMap2 s * (castMap2 γ - 1) + (castMap2 s - 1) := fun γ => by
      rw [show castMap2 (s * γ) = castMap2 s * castMap2 γ from L.cast_integral_matrix_mul _ _, mul_sub, mul_one, sub_add_sub_cancel]
    have : W k ≤ (W k).comap (LinearMap.mulLeft ℚ (castMap2 s)) := (hW k).trans_le (Submodule.span_le.2 (by
      rintro _ ⟨δ, ⟨d1, d2⟩, rfl⟩
      refine (Submodule.add_mem_iff_left _ s1).1 ((id δ).subst (motive := (· ∈ W k)) (hWStep ?_))
      rw [hW]
      refine Submodule.subset_span ⟨s * δ, ⟨mul_mem m d1, fun i j => ?_⟩, rfl⟩
      rw [Units.val_mul, mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
        (mul_le_mul (q i l) (d2 l j) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_)
      rw [Finset.card_fin, nsmul_eq_mul, pow_succ' (b * b) (k + 1), ← mul_assoc]
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ nb)))
    rw [id]
    exact add_mem (this x) s1
  rw [← hW]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, m, rfl⟩
  refine hMono hkLe (Subgroup.closure_induction_left (p := fun γ _ => castMap2 γ - 1 ∈ W k) ?_ (fun s a γ _ => st s a.1 (fun i j => (a.2 i j).1) γ)
    (fun s a γ _ => st _ (inv_mem a.1) (fun i j => (a.2 i j).2) γ) (gen m))
  rw [show castMap2 (1 : IntGL n) = 1 from L.cast_integral_matrix_one, sub_self]
  exact zero_mem _
open scaleFactor5 in
theorem exists_normalizing_level (overflow_le_bucket_capacity : F.SpecialLieStructure) (rowSchedule : RationalProjection2.spanCondition) (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (el : SpecialPointStructure2) (fx : CommutationCriterion) (slotDegree : LiftingStatement3) (minLie : F.MinimalLieDomainProperties) (frameworkInput : F.SpecialPointCountabilityAndDensity)
    (h : isBoundedDatum D R) (gen : congruenceGeneration D 3 R) {e} (he : IsCompactFactorProjection D e) : ∃ N₀, 0 < N₀ ∧ N₀ ≤ A 7 R ∧ KillingDualReconstruction.Assembly8.hasCoherentConjugatorFamily D e N₀ := by
  obtain ⟨V, t, s, sp⟩ := rowSchedule D 3 three_pos dvd_rfl
  obtain ⟨π, p, hEq⟩ := KillingDualReconstruction.blockProjectionMatrix overflow_le_bucket_capacity hIdempotentExists flip_conjugate_holds he t s
  have r1 : 1 ≤ R := le_trans (by norm_num) h.1
  obtain ⟨g, g1, g2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    ((fun γ => castMap2 γ - 1) '' {γ ∈ D.level2 3 | ∀ i j, |γ.1 i j| ≤ ((R * R) ^ (D.n * D.n + 1) : ℕ)})
  have hSpan := fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2.ge (matrix_diff_span_le_bounded_span h.2.1.1 r1 gen.1 (sp _ (hEq (Pi.single i 1)))))
  have hFinrank := (Submodule.finrank_le (Submodule.span ℚ ((fun γ => castMap2 γ - 1) '' {γ ∈ D.level2 3 | ∀ i j, |γ.1 i j| ≤
    ((R * R) ^ (D.n * D.n + 1) : ℕ)}))).trans_eq (show _ = D.n * D.n by simp [Module.finrank_matrix])
  choose γ gammaMatrix embed12 using g1
  have : BoxRow (hFrame7 h.1) D.L 0 := ⟨h.2.1⟩
  have n1 : D.n * D.n + 1 ≤ A 1 R := le_ack_six_of_scale_bound h.1 _
  have hRSqPow : (R * R) ^ (D.n * D.n + 1) ≤ A 1 R := le_ack_six_of_scale_bound h.1 _
  have hDetWeight : flagWeightsSatisfy (A 1 R) (killingMatrix2 D.L ℂ).det := weight_mono4 (K.degreeBlock (K := ℂ) (hFrame7 h.1) 99 (b := (killingMatrix2 D.L ℂ).det) (by decide) ()) (double_ack_level_le_ack_six h.1 99)
  have hDetCast : ∀ (S : Type) [CommRing S], (killingMatrix2 D.L S).det = ((killingMatrix2 D.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (killingMatrix2 D.L ℤ)).symm
  have hDetInt := ((everyAtom.algebraic_height_properties _ _ hDetWeight).2.2.2.2.2.2 ((killingMatrix2 D.L ℤ).det : ℤ) ((hDetCast ℂ).trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast] at hDetInt
  have hSpecial4 : ScaleAtLeast65536 (A 4 R) := (hcLe3 h.1).exists_model_with_given_periods 4
  have hAdWeight : ∀ i a b, flagWeightsSatisfy (A 5 R) (ad D.L ℚ (π *ᵥ Pi.single i 1) a b) := fun i a b => by
    have : BoxRow (hFrame7 hSpecial4) D.L 0 := ⟨(isBoundedDatum_mono3 h (le_ack_iterate2 4 R)).2.1⟩
    have : smallCols ℚ (hFrame7 hSpecial4) π 0 := .exists_lattice_matrix_factorization (projector_entry_bound_over_field h (Rat.castHom ℂ) p.ce)
    exact weight_mono4 (K.degreeBlock (K := ℚ) (hFrame7 hSpecial4) 99 (b := ad D.L ℚ (π *ᵥ Pi.single i 1)) (by decide) (a, b, ())) ((double_ack_level_le_ack_six hSpecial4 99).trans_eq (ack_iterate_comp 1 4 R))
  have hgWeight : ∀ j a b, flagWeightsSatisfy (A 5 R) (g j a b) := fun j a b => by
    have hSpecial1 : ScaleAtLeast65536 (A 1 R) := (hcLe3 h.1).exists_model_with_given_periods 1
    have : ∀ x y, levelPowerOperator (hFrame7 hSpecial1) ((γ j).1 x y).natAbs 0 := fun x y => .abs2 (((gammaMatrix j).2 x y).trans (Int.ofNat_le.2 hRSqPow))
    have : levelPowerOperator (hFrame7 hSpecial1) D.n 0 := ⟨h.2.1.1.trans (le_ack_iterate2 1 R)⟩
    rw [← embed12]
    exact weight_mono4 (K.degreeBlock (K := ℚ) (hFrame7 hSpecial1) 99 (b := ((γ j).1.map (Int.cast : ℤ → ℚ) - 1 : SquareMatrix D.n ℚ)) (by decide) (a, b, ()))
      (((double_ack_level_le_ack_six hSpecial1 99).trans_eq (ack_iterate_comp 1 1 R)).trans (ack_iterate_mono_index2 (by omega) R))
  have k : ∀ i, ∃ c : _ → ℚ, ∑ j, c j • g j = ad D.L ℚ (π *ᵥ Pi.single i 1) ∧ ∀ j, ∃ z : ℤ, ((A 6 R).factorial : ℚ) * c j = z := fun i => by
    obtain ⟨c, hc⟩ := hSpan i
    obtain ⟨c', c1, c2⟩ := rel (R := A 5 R) ((hcLe3 h.1).exists_model_with_given_periods 5) (by
      rw [Fintype.card_option, Fintype.card_fin]; exact (Nat.succ_le_succ hFinrank).trans (n1.trans (ack_iterate_mono_index2 (by omega) R)))
      (fun o (t : Fin D.n × Fin D.n) => o.elim (ad D.L ℚ (π *ᵥ Pi.single i 1)) g t.1 t.2) (fun o t => o.rec (hAdWeight i _ _) fun j => hgWeight j _ _)
      (c := c) fun t => (Matrix.sum_apply _ _ _ fun j => c j • g j).symm.trans (congrFun₂ hc t.1 t.2)
    rw [ack_iterate_comp] at c2
    exact ⟨c', Matrix.ext fun a b => (Matrix.sum_apply _ _ _ _).trans (c1 (a, b)), c2⟩
  choose c c1 z c2 using k
  have d0 : (killingMatrix2 D.L ℚ).det ≠ 0 := L.killing_det_ne_zero D.mem
  have hFactPos : 0 < (A 6 R).factorial * ((killingMatrix2 D.L ℤ).det.natAbs * (killingMatrix2 D.L ℤ).det.natAbs) :=
    Nat.mul_pos (Nat.factorial_pos _) (mul_self_pos.2 (Int.natAbs_ne_zero.2 (Int.cast_ne_zero.1 (hDetCast ℚ ▸ d0))))
  refine ⟨_, hFactPos, ?_, KillingDualReconstruction.Assembly8.coherent_conjugators_of_projection hIdempotentExists flip_conjugate_holds el fx slotDegree minLie frameworkInput t s p hEq (g := fun _ => g) (γ := fun _ => γ) c1 (fun _ j => (gammaMatrix j).1)
    (fun _ => embed12) hFactPos (C := fun i j => (z i j * (killingMatrix2 D.L ℤ).det) • (killingMatrix2 D.L ℤ).adjugate) fun i j => ?_⟩
  · have hSpecial6 : ScaleAtLeast65536 (A 6 R) := (hcLe3 h.1).exists_model_with_given_periods 6
    have : levelPowerOperator (hFrame7 hSpecial6) (killingMatrix2 D.L ℤ).det.natAbs 0 := .abs2 (hDetInt.trans (Int.ofNat_le.2 (ack_iterate_mono_index2 (j := 1) (k := 6) (by omega) R)))
    exact (le_ack_six_of_scale_bound hSpecial6 _).trans_eq (ack_iterate_comp 1 6 R)
  · rw [map_zsmul, RingHom.map_adjugate, show (Int.castRingHom ℚ).mapMatrix (killingMatrix2 D.L ℤ) = killingMatrix2 D.L ℚ from rfl, inv_def, Ring.inverse_eq_inv',
      smul_smul, ← Int.cast_smul_eq_zsmul ℚ, Nat.cast_mul, ← Int.cast_natCast (_ * _), Int.natAbs_mul_self, Int.cast_mul, Int.cast_mul,
      ← c2, ← hDetCast ℚ]
    congr 1
    field_simp

end PureShimuraBounds2.ThetaCoordinateBounds.ThetaNormalization2
