/- Reading edition
Expresses matrix vanishing conditions as linear equations in matrix coefficients with
polynomial dependence of degree at most two on a frame.
-/

import P.SpecialPoints.P.PeriodDomainHeightComparisonStatements
import P.PureShimura.H.HeightCountingAffineChart
import P.PureShimura.S.StructureConstantAdjointAlgebra
import P.AdditionalResults.A.AnalyticBranchWitnessConstruction
import P.AdditionalResults.W.WeierstrassDivisionInstantiation
import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.AdditionalResults.D.DifferentialAlgebraOfFunctionSpans

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.CountingBranch
open PureShimura2 Matrix MvPolynomial Filter Topology
open PureShimura2.N.HeightCounting (matrixOfPairs exists_scale_ball holomorphic)
variable {n q a a' c : ℕ}

theorem hFlatRep {P : scaleFactor7 n a} {Q : scaleFactor7 n a'} (h : ∀ u, ∃ u', Q *ᵥ u' = P *ᵥ u) {Y : scaleFactor7 c n} (e : Y * Q = 0) : Y * P = 0 :=
  Matrix.ext_of_mulVec_single fun i => by
    obtain ⟨u, k⟩ := h (Pi.single i 1)
    rw [← mulVec_mulVec, ← k, mulVec_mulVec, e, zero_mulVec, zero_mulVec]
theorem transpose_pairing_eq_zero_iff {κ P P' Q v : weights5 n} {Y : scaleFactor7 n a} {Y' : scaleFactor7 n a'} (u : κ.det ≠ 0) (e : κ * P = P'ᵀ * κ)
    (h1 : ∀ Z : weights5 n, Z * Q = 0 ↔ Z * Y = 0) (h2 : ∀ Z : scaleFactor7 a n, Z * P' = 0 ↔ Z * Y' = 0) : (κ * v * Y)ᵀ * Y' = 0 ↔ P * v * Q = 0 := by
  have k : ((κ * v * Y)ᵀ * P')ᵀ = κ * (P * v * Y) := by
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e]
    simp only [Matrix.mul_assoc]
  rw [h1, ← h2, ← transpose_eq_zero, k]
  exact ⟨fun h => by rw [← nonsing_inv_mul_cancel_left κ (P * v * Y) u.isUnit, h, Matrix.mul_zero], fun h => by rw [h, Matrix.mul_zero]⟩
theorem ratio_scalar_descends (κ : weights5 n) (S : scaleFactor7 q a) (i : Fin n) (j : Fin a) : ∃ P : MvPolynomial (Fin n × Fin q) ℂ, P.IsHomogeneous 1 ∧
    ∀ G : scaleFactor7 n q, eval (fun p => G p.1 p.2) P = (κ * (G * S)) i j :=
  ⟨∑ p, C (κ i p.1 * S p.2 j) * X p, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun G => by
    simp only [map_sum, map_mul, eval_C, eval_X, mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring⟩
theorem exists_quadratic_coeffs_for_pairing (κ : weights5 n) (S : scaleFactor7 q a) (S' : scaleFactor7 q a') : ∃ k : Fin a × Fin a' → Fin n × Fin n → MvPolynomial (Fin n × Fin q) ℂ,
    (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ (G : scaleFactor7 n q) d, (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔
      (κ * matrixOfPairs d * (G * S))ᵀ * (G * S') = 0 := by
  choose P p1 p2 using ratio_scalar_descends (1 : weights5 n) S
  choose Q cartanForm_map_one complement_mul_add using ratio_scalar_descends κᵀ S'
  refine ⟨fun l p => P p.2 l.1 * Q p.1 l.2, fun l p => ((p1 _ _).mul (cartanForm_map_one _ _)).totalDegree_le, fun G d => ?_⟩
  rw [← Matrix.ext_iff, Prod.forall, transpose_mul, transpose_mul κ, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [map_mul, p2, complement_mul_add, Matrix.one_mul]
  generalize κᵀ * (G * S') = W
  generalize G * S = Y
  refine forall₂_congr fun i j => Eq.congr ?_ rfl
  simp only [mul_apply, transpose_apply, Finset.mul_sum, Fintype.sum_prod_type, matrixOfPairs, of_apply]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
theorem exists_quadratic_coeffs_for_step_constraints (D : Datum2) (S₀ : weights5 q) (S₁ : scaleFactor7 q D.n) : ∃ k : (Fin q × Fin D.n) ⊕ Fin D.n × Fin q → Fin D.n × Fin D.n →
    MvPolynomial (Fin D.n × Fin q) ℂ, (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ y ∈ D.X, ∀ G, TriBits D S₀ S₁ y G → ∀ d,
      (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔ D.PreservesPeriodFlag (matrixOfPairs d) y := by
  obtain ⟨⟨k, k1_2, k2⟩, k', hLower8, hPowEq19⟩ := And.intro (exists_quadratic_coeffs_for_pairing (killingMatrix2 D.L ℂ) S₀ S₁) (exists_quadratic_coeffs_for_pairing (killingMatrix2 D.L ℂ) S₁ S₀)
  refine ⟨Sum.elim k k', Sum.rec k1_2 hLower8, fun y h G f d => Sum.forall.trans ?_⟩
  have mm : D.pm y * D.pm y = D.pm y := N.ComplexStructureProjections.minusProj_idempotent (N.ComplexStructureProjections.ResidueVector h)
  have hIdempotent : D.bracket2 y * D.bracket2 y = D.bracket2 y := N.ComplexStructureProjections.mul_plusProj_of_mul_eq_I (N.ComplexStructureProjections.padic_cast_mul (N.ComplexStructureProjections.ResidueVector h))
  have t : (D.pm y)ᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * D.bracket2 y := N.ComplexStructureProjections.transpose_minusProj_mul_killing _
  have t' := congrArg transpose t
  rw [transpose_mul, transpose_mul, transpose_transpose, L.killing_matrix_transpose] at t'
  have hKerIff : ∀ {c} (Z : scaleFactor7 c D.n), Z * (1 - D.pm y) = 0 ↔ Z * (G * S₀) = 0 := fun Z =>
    ⟨hFlatRep fun u => ⟨(G * S₀) *ᵥ u, by rw [sub_mulVec, one_mulVec, (f.2.2 _).2 ⟨u, rfl⟩, sub_zero]⟩,
      hFlatRep fun u => (f.2.2 _).1 (by rw [mulVec_mulVec, mul_sub, mul_one, mm, sub_self, zero_mulVec])⟩
  have r1 : ∀ {c} (Z : scaleFactor7 c D.n), Z * D.bracket2 y = 0 ↔ Z * (G * S₁) = 0 := fun Z =>
    ⟨hFlatRep fun u => ⟨_, (f.2.1 _).2 ⟨u, rfl⟩⟩, hFlatRep fun u => (f.2.1 _).1 (by rw [mulVec_mulVec, hIdempotent])⟩
  exact and_congr ((k2 G d).trans (transpose_pairing_eq_zero_iff (L.killing_det_ne_zero D.mem) t' hKerIff r1)) ((hPowEq19 G d).trans (transpose_pairing_eq_zero_iff (L.killing_det_ne_zero D.mem)
    (by rw [transpose_sub, transpose_one, mul_sub, sub_mul, t, mul_one, one_mul]) r1 hKerIff))
theorem slotDegree_eq_head_add (k x : ℕ) : slotDegree k x = GrowthBounds.slotDegree k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (2 ^ ·) ih
theorem discriminant_estimates_le_bound {b : ℕ} (δ e : ℕ) (B : ScaleAtLeast65536 b) (h : n ≤ b) : ∃ x, n * n + b ≤ x ∧ 2 * (δ * b) ≤ x ∧ 1 + 2 * b + (1 + 2 * b) ≤ x ∧ e ≤ x ∧
    PfaffianCounting.slotDegree (n * n + 14 + 11) x ≤ slotDegree (n ^ 2 + 40) (δ + e + b) := by
  obtain ⟨x, hx⟩ : ∃ x, δ + e + b = x := ⟨_, rfl⟩
  have b1 : 65536 ≤ b := B
  have h1 := Nat.mul_le_mul (show n ≤ x by omega) (show n ≤ x by omega)
  have h2 := Nat.mul_le_mul (show δ ≤ x by omega) (show b ≤ x by omega)
  have h3 := Nat.mul_le_mul_right x (show 4 ≤ x by omega)
  have h4 : GrowthBounds.Le 2 x (2 * (x * x)) := .mul .discriminant_estimates_le_bound (.mul (.pairSub le_rfl) (.pairSub le_rfl))
  refine ⟨2 * (x * x), by omega, by omega, by omega, by omega, ?_⟩
  rw [hx, slotDegree_eq_head_add, ← GrowthBounds.slotDegree_eq_head_add, sq]
  exact ((GrowthBounds.tower_mono_base _ (h4 (show 65536 ≤ x by omega))).trans (GrowthBounds.tower_comp _ 2 x).le).trans (GrowthBounds.tower_mono_height (by omega) x)

theorem counting_bound_on_lift_image (auxProp : GrowthBounds.ComplexDegreeClosureRules) (netParams : EffectiveModularRelations.existsCountingInput) : CountingBoundOnLiftImage := by
  classical
  rintro D κ _ θ M b a m q y T g ι G S₀ S₁ B hn hRemaining hAlgCoord aG hz ⟨J, _, _, L, K, ζ, c1, c2, hFiniteness, hSlotLabels, hWidthFactor, hPowerLower⟩ δ e _ he ⟨𝒢, hSpecializations, rfl⟩ Y S v hT hS hc
  have al := PfaffianCounting.A.function_span_algebra
  obtain ⟨F, f1, f2⟩ := GrowthBounds.C.exists_finset_same_zero_locus 𝒢
  obtain ⟨k, k1_2, k2⟩ := exists_quadratic_coeffs_for_step_constraints D S₀ S₁
  obtain ⟨x, x1, hScaledBound, hCubicLeN, hDeltaLe, hNPos⟩ := discriminant_estimates_le_bound δ e B hn
  have cd : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have hZetaMem : ∀ t, ζ t ∈ BoundedWittIndex a := fun t => hWidthFactor.le ⟨t, rfl⟩
  have hSubset : BoundedWittIndex a ⊆ shiftedUpperHalfSpace 1 a := fun z h j => lt_trans (by norm_num) (h j).2
  have op : IsOpen (BoundedWittIndex a) := by
    rw [BoundedWittIndex, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  choose r hLower8 hPowEq19 using fun P : F => (hSpecializations P.1 (f1 P.2)).1
  have hVanishIff : ∀ z ∈ BoundedWittIndex a, (∀ P : F, eval (fun i => g z (ι i)) P.1 = 0) ↔ ∀ P ∈ 𝒢, eval (θ (y z)) P = 0 := fun z h => by
    obtain ⟨s, s0, u⟩ := (hz z h).1
    have : ∀ P : F, eval (θ (y z)) P.1 = 0 ↔ eval (fun i => g z (ι i)) P.1 = 0 := fun P => by
      rw [show θ (y z) = _ from funext u, GrowthBounds.C.toFiltration_smul2 (hPowEq19 P), mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
    exact ⟨fun w => f2 _ fun P => (this P).2 (w P), fun w P => (this P).1 (w _ (f1 P.2))⟩
  have hRemainingApply := fun z h => k2 _ (hRemaining.2.1 (hSubset h)) _ (hz z h).2.1
  choose! tt ht using fun p hp => show ∃ t, y (ζ t) = p from let ⟨_, u, w⟩ := (hS p hp).2.1; let ⟨t, o⟩ := hWidthFactor.ge u; ⟨t, (congrArg y o).trans w⟩
  obtain ⟨_, a1, _, a2, d, η, h1, h2, h3, h4, h5, hSixth, h7⟩ := GrowthBounds.C.count2 (φ := fun (P : F) z => eval (fun i => g z (ι i)) P.1)
    (cf := fun l p z => eval (fun r : Fin D.n × Fin q => G z r.1 r.2) (k l p)) GrowthBounds.C.weierstrass_division_holds al netParams K hFiniteness hSlotLabels
    (fun P t => (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 (hAlgCoord _ (hZetaMem t)) (ι i)))
    (fun l p t => (AnalyticOnNhd.eval_mvPolynomial (k l p) _ trivial).comp (analyticAt_pi_iff.2 fun r => aG r.1 r.2 _ (hZetaMem t)))
    (u := ∑ P : F, fun t => ‖eval (fun i => g (ζ t) (ι i)) P.1‖ ^ 2) (sum_mem fun P _ => (al.1 J L 0 _).1 x hScaledBound
      ((auxProp J L _ 0 _ 0).2.2.1 ((auxProp J L b δ 0 0).2.2.2.1 _ (fun i t => g (ζ t) (ι i)) P.1 (fun i => hPowerLower (.inl (ι i)))
        ((hPowEq19 P).totalDegree_le.trans (hLower8 P)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      exact forall_congr' fun P => by simp)
    (fun l p => (auxProp J L b 2 0 0).2.2.2.1 _ (fun (r : Fin D.n × Fin q) t => G (ζ t) r.1 r.2) (k l p) (fun r => hPowerLower (.inr r)) (k1_2 l p)) hCubicLeN
    (c2 _ .inr x (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t p => v (y (ζ t)) p.1 p.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [hVanishIff _ (hZetaMem _), hRemainingApply _ (hZetaMem _), ht p hp]
      exact ⟨(hS p hp).1.2, (hS p hp).2.2.1, fun _ => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp p' hp' h => (ht p hp).symm.trans ((congrArg (fun t => y (ζ t)) h).trans (ht p' hp')), cd]
      exact (mul_le_mul (Nat.cast_le.2 hNPos) (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 hDeltaLe))) (Real.rpow_nonneg (zero_le_one.trans hT) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 a1) (Finset.mem_image.1 a2)
  choose H H0 hH using h7
  rw [← h3] at h5
  have hEtaMem : η 0 ∈ BoundedWittIndex a := h3 ▸ hZetaMem _
  have b1 : AnalyticAt ℂ (fun s => D.co D.y₀ (y (η s))) 0 :=
    AnalyticAt.comp (g := fun z => D.co D.y₀ (y z)) (f := η) (hRemaining.2.2.1 _ (hSubset hEtaMem)) h2
  obtain ⟨ρ, r1, r2⟩ := exists_scale_ball (b1.eventually_analyticAt.and (h1.eventually_analyticAt.and ((h2.continuousAt.eventually
    ((op.eventually_mem hEtaMem).and (eventually_nhdsWithin_iff.1 (hz _ hEtaMem).2.2))).and
      (hSixth.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have hRemFun := fun t ht => hRemaining.2.1 (hSubset (r1 t ht).2.2.1.1)
  refine ⟨p, hp, p', hp', fun t => y (η (ρ * t)), fun t => matrixOfPairs (d (ρ * t)), ⟨holomorphic fun t ht => (r1 t ht).1, hRemFun,
    by_contra fun o => h5 (r2 (fun s => η s = η 0) fun t ht => by_contra fun w =>
      o ⟨t, ht, by simpa only [mul_zero] using (r1 t ht).2.2.1.2 w⟩)⟩, holomorphic (f := d) fun t ht => (r1 t ht).2.1, ?_, ?_,
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨⟨hRemFun t ht, (hVanishIff _ (r1 t ht).2.2.1.1).1 (r1 t ht).2.2.2.1.1⟩,
      (hRemainingApply _ (r1 t ht).2.2.1.1 _).1 (r1 t ht).2.2.2.1.2⟩⟩
  · change y (η (ρ * 0)) = p
    rw [mul_zero, h3, ht p hp]
  · change matrixOfPairs (d (ρ * 0)) = _
    rw [mul_zero, h4, ht p' hp']
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl
end PureShimuraBounds2.HeightSizeComparisons.CountingBranch
