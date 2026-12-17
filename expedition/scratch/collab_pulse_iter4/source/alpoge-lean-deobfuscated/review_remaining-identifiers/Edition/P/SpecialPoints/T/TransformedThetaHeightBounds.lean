/- Reading edition
Bounds the action of rational matrices on vectors and transformed theta coordinates, then
combines reduction and coordinate estimates to derive projective height laws.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.PureShimura.S.SlashActionAndCosetFiniteness
import P.PureShimura.A.AutomorphicFormsAndChartDerivations
import P.PureShimura.R.RationalMatrixActionsAndCongruence

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.TransformedThetaBounds
open PureShimura2 PureShimura2.Datum2 Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.K
open TangentSymplecticCorrespondence.Q (controlled_approx_of_same_point hom_of_projective_height factor_ne_zero_and_cocycle slash_cocycle slash_invariant_congruence finite_slash_orbit)
open EntrywiseAnalyticAt (blockMinGram)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open Transfer4 (queryKey)
variable {D : Datum2} {R d k a b e K W L : ℕ} {α : SquareMatrix D.n ℚ} {f : Vec2 D.n ℝ → ℂ} {x y : Vec2 D.n ℝ}

theorem representativeOrZero {ι : Type} (T : Finset ι) (u : ι → ℂ) : ∃ c ≤ T.card, ∀ t ∈ T, 1 ≤ ‖(2 * c : ℂ) - u t‖ := by
  by_contra! h
  have : Nonempty ι := ⟨(h 0 (Nat.zero_le _)).choose⟩
  choose! g g1 g2 using h
  obtain ⟨p, p1, q, hqMem, n, z⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (T.card + 1)) (t := T) (f := g)
    (by simp) fun c m => g1 c (Finset.mem_range_succ_iff.1 m)
  have u1 := g2 p (Finset.mem_range_succ_iff.1 p1)
  have hLeMul3 := g2 q (Finset.mem_range_succ_iff.1 hqMem)
  have := norm_sub_le_norm_sub_add_norm_sub (2 * p : ℂ) (u (g q)) (2 * q)
  rw [norm_sub_rev (u _), show (2 * p - 2 * q : ℂ) = ((2 * p - 2 * q : ℤ) : ℂ) by push_cast; rfl, Complex.norm_intCast] at this
  rw [z] at u1
  have w : |(2 * p - 2 * q : ℤ)| < 2 := by exact_mod_cast (by linarith : |((2 * p - 2 * q : ℤ) : ℝ)| < 2)
  rw [abs_lt] at w
  omega
theorem one2 {ι : Type} {S : Finset ι} {w : ι → ℝ} {τ c : ℝ} (t : 0 < τ) (h : ∀ i ∈ S, τ ≤ w i) {i} (m : i ∈ S)
    (l : ∏ i ∈ S, w i ≤ c * τ ^ S.card) : w i ≤ c * τ := by
  classical
  rw [← Finset.mul_prod_erase _ _ m, ← Finset.card_erase_add_one m, pow_succ', ← mul_assoc] at l
  refine le_of_mul_le_mul_right (le_trans (mul_le_mul_of_nonneg_left ?_ (t.le.trans (h i m))) l) (pow_pos t _)
  exact (Finset.prod_const τ).ge.trans (Finset.prod_le_prod₀ (fun _ _ => t.le) fun j n => h j (Finset.mem_of_mem_erase n))
theorem cellsFromWires {E : Type} {s : Set E} {u : E → ℝ} (c : BddAbove (u '' s)) :
    (∀ p ∈ s, u p ≤ 0) ∨ ∃ q ∈ s, 0 < u q ∧ ∀ p ∈ s, u p ≤ 2 * u q := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  obtain ⟨p, m, v⟩ := h
  have l := fun p (m : p ∈ s) => le_csSup c (Set.mem_image_of_mem u m)
  obtain ⟨_, ⟨q, n, rfl⟩, w⟩ := exists_lt_of_lt_csSup ⟨_, Set.mem_image_of_mem u m⟩ (half_lt_self (v.trans_le (l p m)))
  exact ⟨q, n, by linarith [l p m], fun p m => by linarith [l p m]⟩

theorem entry_and_degree_bounds (B : ScaleAtLeast65536 R) (n : D.n ≤ R) (h : HasBoundedDenominator2 D R α) : (∀ i j, |(α i j : ℝ)| ≤ R + 1) ∧ ∃ d ≤ A 6 R, IsBoundedIsogeny D D d α := by
  have l := fun i j => PureShimuraBounds2.K.everyAtom.algebraic_height_properties R _ (PureShimuraBounds2.K.P.height_bound_map (Rat.castHom ℂ) (h.2 i j))
  have s : ∀ i j, |(α i j : ℝ)| ≤ R + 1 := fun i j => (Complex.norm_ratCast _).ge.trans (l i j).1
  obtain ⟨Z, z⟩ := (mem_all_valuation_iff_integral (d := R.factorial) (α := α)).1 fun i j => by
    obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos ((l i j).2.2.2.2.2.2 (α i j) rfl).1
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  have u := PureShimura2.Z.logT.isUnit_det_of_basisChange h.1
  have d0 : Z.det ≠ 0 := fun o => by
    have : (queryKey Z).det = 0 := (Int.cast_det Z).symm.trans (by rw [o, Int.cast_zero])
    rw [z, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 R.factorial_ne_zero)) u.ne_zero this
  have c : ((R.factorial * Z.det.natAbs ^ 2 : ℕ) : ℚ) = Z.det ^ 2 * R.factorial := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm]
  have hCastSmul : ∀ (t : ℤ) (Y : SquareMatrix D.n ℤ), queryKey (t • Y) = (t : ℚ) • queryKey Y := fun t Y => Matrix.ext fun _ _ => Int.cast_mul _ _
  have j : (R.factorial : ℚ) • queryKey Z.adjugate = (Z.det : ℚ) • α⁻¹ := by
    have := congrArg (α⁻¹ * queryKey ·) Z.mul_adjugate
    simp only [castIntMatrix_mul, hCastSmul, castIntMatrix_one, z] at this
    rwa [smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_one, ← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  refine ⟨s, R.factorial * Z.det.natAbs ^ 2, ?_, absoluteHeight_iff.2 ⟨mul_pos R.factorial_pos (pow_pos (Int.natAbs_pos.2 d0) 2),
    mul_nonsing_inv _ u, h.1.2.2, (PureShimura2.Z.logT.basisChange_inv h.1).2.2, ⟨Z.det ^ 2 • Z, ?_⟩, (Z.det * R.factorial * R.factorial) • Z.adjugate, ?_⟩⟩
  · have f := Setup6.toPoint2 B (j := 0) le_rfl
    have t := det_le (A := Z) (abv := AbsoluteValue.abs) (x := (R.factorial * (R + 1) : ℕ)) fun i j => by
      have v : ((Z i j : ℤ) : ℝ) = R.factorial * (α i j : ℝ) := by exact_mod_cast (congrFun₂ z i j : ((Z i j : ℤ) : ℚ) = R.factorial * α i j)
      have w := mul_le_mul_of_nonneg_left (s i j) (Nat.cast_nonneg R.factorial)
      rw [← Nat.abs_cast R.factorial, ← abs_mul, ← v, Nat.abs_cast] at w
      rw [AbsoluteValue.abs_apply]
      exact_mod_cast w
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, Int.abs_eq_natAbs] at t
    exact Setup6.segmentProfile B (Setup6.up f) (Setup6.scale2 B (le_trans (by exact_mod_cast t) (Setup6.segmentProfile B (Setup6.up (Setup6.toPoint2 B (j := 0) n))
      (Setup6.scale2 B (Setup6.segmentProfile B f (Setup6.ad B (j := 0) le_rfl (Setup6.constantLift B (by decide)))) (Setup6.standardProductBasis n)))) (Setup6.constantLift B (by decide)))
  · rw [hCastSmul, z, c, smul_smul, Int.cast_pow]
  · rw [hCastSmul, c, Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_smul, j, smul_smul]
    congr 1
    ring
theorem norm_rat_matrix_action_le_sq (h : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) : ‖translateWitt (D' := D) α x‖ ≤ e ^ 2 * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le .univ fun j => (α i j : ℝ) * x j).trans
    ((Finset.sum_le_card_nsmul _ _ (e * ‖x‖) fun j _ => ?_).trans ?_)
  · exact (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) e.cast_nonneg)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two, mul_assoc]
    gcongr

variable (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance)
include cn
theorem inducedMap (h : IsBoundedIsogeny D D d α) (m : x ∈ D.X) : blockMinGram D (translateWitt α x) * ‖D.idx5 (ratMatrixToComplex α) x‖ ^ 2 = blockMinGram D x := by
  have a : N.isAutomorphismMatrix D (realMatrix α) := ⟨isUnit_det_of_right_inverse (B := realMatrix α⁻¹) (by rw [← PureShimura2.L.ratMatrixToReal_mul, admissible_mul_inv h, PureShimura2.L.realMatrix_one]),
    PureShimura2.L.realMatrix_mul_ad_eq_ad_mul h.2.1⟩
  have u := (LinearGroup.Ab.automorphism_map_of_real a).1
  have := ((cn D).1 _ (LinearGroup.Ab.automorphism_map_of_real a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)).2.2
  rw [show (realMatrix α).map Complex.ofReal = ratMatrixToComplex α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this u
  rwa [show (ratMatrixToComplex α).map star = ratMatrixToComplex α from Matrix.ext fun i j => star_ratCast _, mul_assoc, nonsing_inv_mul _ u, mul_one] at this
variable (sl : LinearGroup.SL)
include sl
theorem homogeneous_transform_level_mul_sq (h : IsBoundedIsogeny D D d α) (w : D.IsAutomorphicForm 3 k f) : D.IsAutomorphicForm (3 * d ^ 2) k (TangentSymplecticCorrespondence.Q.exists_lattice_matrix_factorization k α f) := by
  refine ⟨(((sl D _ (hom_of_projective_height h)).1 3 three_pos).choose_spec.2 k f w).1, fun γ g y m => ?_⟩
  obtain ⟨Z, z⟩ := (absoluteHeight_iff.1 h).2.2.2.2.1
  obtain ⟨δ, u, v⟩ := controlled_approx_of_same_point (M := 3) ((mul_one d).subst (motive := fun d => IsBoundedIsogeny D D d _) (isogeny_trans h (height_of_mem_congruence g))) h (A := Z * γ.1)
    (by rw [castIntMatrix_mul, z, smul_mul_assoc]; rfl) z fun i j => by
      rw [← mul_sub_one, mul_apply]
      exact Finset.dvd_sum fun l _ => ((mem_principalCongruence_iff.1 g).2 l j).mul_left _
  rw [← mulVec_castInt_eq, slash_cocycle cn (height_of_mem_congruence g) m, v, slash_invariant_congruence cn w u h m, complexCast_castInt]

theorem norm_transformed_theta_le (hyPolar : heightSubmodule.AuxiliaryPolynomialExistence4) {C : D.ThetaFamilyData} (h : IsBoundedIsogeny D D d α) (s : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) (bs : scaleFactor5.ExpansionTermIndex 3 k (C.θ 3))
    (hCongGen : congruenceGeneration D (3 * d ^ 2) b) (hCompat38 : HomogeneousGrowthBound D b) (co : CoordinateGrowthBounds D b) (cm : ThetaPolynomialComparison a e C) (l1 : b ≤ a) (routing_lower_bound : a ≤ e)
    (exists_singleton_norm_lower_bound : ((2 * b + 1) ^ D.n) ^ D.n ≤ a) (locUnif : (b * (1 + e ^ 5)) ^ b ≤ K) (overflow_le_bucket_capacity : K ^ (k + 1) ≤ W) (hStabFinite : 2 * a ≤ W)
    (hLBound12 : e * (4 * W ^ 2) ^ a + W ≤ L) (m : y ∈ D.X) (i) : ‖TangentSymplecticCorrespondence.Q.exists_lattice_matrix_factorization k α (C.θ 3 · i) y‖ ≤ L * ‖C.θ 3 y‖ := by
  classical
  obtain ⟨-, hBsBase, hThetaProp, -, hBsFam⟩ := bs
  have : Nonempty _ := ⟨i⟩
  obtain ⟨o, hoMax⟩ := Finite.exists_max fun i => ‖C.θ 3 y i‖
  have t : ‖C.θ 3 y‖ = ‖C.θ 3 y o‖ := ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hoMax).antisymm (norm_le_pi_norm _ o)
  have t0 : 0 < ‖C.θ 3 y o‖ := t ▸ norm_pos_iff.2 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  obtain z | ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := cellsFromWires (s := boundedLocus D b) (u := fun x => ‖C.θ 3 x‖) (by
    choose c p q using fun i => (hThetaProp i).1.2
    refine ⟨∑ i, |c i| * (1 + b) ^ p i, ?_⟩
    rintro _ ⟨x, v, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => le_trans ((q i x v.1).trans ?_)
      (Finset.single_le_sum (f := fun i => |c i| * (1 + b : ℝ) ^ p i) (fun _ _ => by positivity) (Finset.mem_univ i))
    have := v.2
    gcongr
    exact le_abs_self _)
  · exact absurd (hCompat38 k _ 0 (hThetaProp o) (fun p v => (norm_le_pi_norm _ o).trans (z p v)) y m) (by rw [zero_mul]; exact t0.not_ge)
  let T := Fintype.piFinset fun _ : Fin D.n => Fintype.piFinset fun _ : Fin D.n => Finset.Icc (-(b : ℤ)) b
  have hTCardLe : T.card ≤ a := by
    refine le_trans (le_of_eq ?_) exists_singleton_norm_lower_bound
    simp only [T, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 2
    omega
  obtain ⟨c, c1, c2⟩ := representativeOrZero T fun Z => TangentSymplecticCorrespondence.Q.exists_lattice_matrix_factorization k (α * queryKey Z) (C.θ 3 · i) y / C.θ 3 y o
  have hNormTwoCLe : ‖(2 * c : ℂ)‖ ≤ W := by exact_mod_cast (by omega : 2 * c ≤ W)
  have hThetaI := homogeneous_transform_level_mul_sq cn sl h (hThetaProp i)
  have fg : D.IsAutomorphicForm (3 * d ^ 2) k fun p => 2 * c * C.θ 3 p o - TangentSymplecticCorrespondence.Q.exists_lattice_matrix_factorization k α (C.θ 3 · i) p :=
    have u := ModelValuationsAndHeights.K.homogeneous_const_mul (2 * c) (ModelValuationsAndHeights.K.homogeneous_of_dvd_level (hThetaProp o) (dvd_mul_right 3 (d ^ 2)))
    ⟨(EntrywiseAnalyticAt.P.relMatrix D).sub_mem u.1 hThetaI.1, fun γ g p v => (congrArg₂ (· - ·) (u.2 γ g p v) (hThetaI.2 γ g p v)).trans (mul_sub ..).symm⟩
  obtain ⟨S, s0, s1, s2⟩ := finite_slash_orbit cn sl (mul_pos three_pos (pow_pos h.1 2)) fg
  obtain ⟨P, -, p1, p2, hPSpec⟩ := hyPolar D 3 k 1 _ _ S ⟨hBsBase, fun j f => ⟨hBsFam j f, fun ⟨P, u, v⟩ => ModelValuationsAndHeights.K.homogeneous_congr
    (ModelValuationsAndHeights.K.homogeneous_eval_weighted (wt := 1) (fun o => (mul_one k).symm.subst (motive := fun k => D.IsAutomorphicForm 3 k _) (hThetaProp o)) u) v⟩⟩ (by rw [mul_one]; exact s2)
  have hNormEvalProd : ∀ p : D.X, ‖MvPolynomial.eval (C.θ 3 p) (P.coeff 0)‖ = ∏ G ∈ S, ‖G p‖ := fun p => by
    rw [← Polynomial.eval₂_at_zero, hPSpec, norm_prod]
    simp only [zero_sub, norm_neg]
  have hExistsZ : ∀ G ∈ S, ∃ Z ∈ T, IsBoundedIsogeny D D 1 (queryKey Z) ∧
      G = D.X.restrict fun p => 2 * c * C.θ 3 p o - TangentSymplecticCorrespondence.Q.exists_lattice_matrix_factorization k (α * queryKey Z) (C.θ 3 · i) p := fun G v => by
    obtain ⟨γ, g, rfl⟩ := (s0 G).1 v
    obtain ⟨τ, u1, -, hLeMul3⟩ := hCongGen.2 γ⁻¹ (inv_mem (roundedWeight_le_scaled (one_dvd 3) g))
    have hTauInvMem : τ⁻¹ ∈ D.level2 3 := by simpa using mul_mem (roundedWeight_le_scaled (dvd_mul_right 3 _) hLeMul3) g
    refine ⟨τ⁻¹.1, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (abs_le.1 (u1 i j).2),
      height_of_mem_congruence hTauInvMem, funext fun p => ?_⟩
    have u4 := slash_invariant_congruence cn fg (inv_mem hLeMul3) (height_of_mem_congruence hTauInvMem) p.2
    rw [← castGL_mul, show (τ⁻¹ * γ⁻¹)⁻¹ * τ⁻¹ = γ by group] at u4
    refine u4.trans ((div_eq_iff (pow_ne_zero _ (factor_ne_zero_and_cocycle cn (height_of_mem_congruence hTauInvMem) p.2).1)).2 ?_)
    have hThetaAct : C.θ 3 (act2 τ⁻¹ p) o = _ * C.θ 3 p o := (hThetaProp o).2 _ hTauInvMem p p.2
    beta_reduce
    rw [slash_cocycle cn (height_of_mem_congruence hTauInvMem) p.2, mulVec_castInt_eq, hThetaAct, complexCast_castInt]
    change _ = (2 * c * C.θ 3 p o - TangentSymplecticCorrespondence.Q.exists_lattice_matrix_factorization k (α * castMap2 τ⁻¹) (C.θ 3 · i) p) * _
    ring
  have Sc : S.card ≤ a := (Finset.card_le_card fun G v => let ⟨Z, u, _, w⟩ := hExistsZ G v
    Finset.mem_image.2 ⟨Z, u, w.symm⟩).trans (Finset.card_image_le.trans hTCardLe)
  have e1 : 1 ≤ e := ((Nat.one_le_pow _ _ (by positivity)).trans exists_singleton_norm_lower_bound).trans routing_lower_bound
  have hPointBounds : ∀ p ∈ D.X, ‖p‖ ≤ (e ^ 5 : ℕ) → bracket2 b p ≤ K ∧ ∀ j, ‖C.θ 3 p j‖ ≤ 2 * ‖C.θ 3 x‖ * W := fun p v w =>
    ⟨growth_le_of_norm_le w locUnif, fun j => (hCompat38 k _ _ (hThetaProp j) (fun q u => (norm_le_pi_norm _ j).trans (cubic_constant_bound_le_n q u)) p v).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ growth_pos.le (growth_le_of_norm_le w locUnif) _).trans (by exact_mod_cast overflow_le_bucket_capacity)) (by positivity))⟩
  have := cm S.card Sc (P.coeff 0) ((4 * W ^ 2 * ‖C.θ 3 x‖) ^ S.card) (by simpa [p1] using p2 0) (fun p v => by
    refine (hNormEvalProd ⟨p, v.1⟩).trans_le ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun G u => ?_).trans_eq (Finset.prod_const _))
    obtain ⟨Z, u1, hLeMul3, rfl⟩ := hExistsZ G u
    have q := isogeny_trans h hLeMul3
    obtain ⟨hLeK, hNormThetaLe⟩ := hPointBounds p v.1 (v.2.trans (Nat.cast_le.2 (Nat.le_self_pow (by decide) e)))
    have hActBounds := (hPointBounds (translateWitt (α * queryKey Z) p) (q.2.1.2 p v.1) (by
      rw [rational_action_mul]
      refine (norm_rat_matrix_action_le_sq s n).trans ((mul_le_mul_of_nonneg_left ((norm_rat_matrix_action_le_sq (fun i j => ?_) n).trans
        (mul_le_mul_of_nonneg_left v.2 (by positivity))) (by positivity)).trans_eq (by push_cast; ring))
      have := (abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 u1 i) j))).trans (Nat.cast_le.2 (l1.trans routing_lower_bound))
      change |(((Z i j : ℤ) : ℚ) : ℝ)| ≤ _
      exact_mod_cast this)).2 i
    obtain ⟨_, _, finalCost, -⟩ := (cn D).2.2.2.2
    have g1 := inducedMap cn q v.1
    have g2 := (finalCost _ (q.2.1.2 p v.1)).2.1
    have hCoLe := (co.1 p v.1).2.1.trans (mul_le_mul_of_nonneg_right hLeK (finalCost p v.1).1.le)
    have hNormPos := norm_pos_iff.2 (factor_ne_zero_and_cocycle cn q v.1).1
    have K1 : (1 : ℝ) ≤ K := one_le_growth.trans hLeK
    have hOneLeWMul : 1 ≤ W * ‖D.idx5 (ratMatrixToComplex (α * queryKey Z)) p‖ ^ k := by
      refine le_trans (le_trans (one_le_pow₀ ?_) (mul_pow _ _ _).le) (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ K1 k.le_succ).trans (by exact_mod_cast overflow_le_bucket_capacity)) (by positivity))
      replace hCoLe := hCoLe.trans (mul_le_mul_of_nonneg_left (g1.ge.trans (mul_le_of_le_one_left (sq_nonneg _) g2)) K.cast_nonneg)
      by_contra! w
      nlinarith
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_mul _ _).trans_le (mul_le_mul hNormTwoCLe (hNormThetaLe o) (norm_nonneg _) W.cast_nonneg))
      (show _ ≤ 2 * ‖C.θ 3 x‖ * W * W from ?_)).trans_eq (by ring))
    rw [TangentSymplecticCorrespondence.Q.exists_lattice_matrix_factorization, norm_div, norm_pow, div_le_iff₀ (pow_pos hNormPos k), mul_assoc]
    exact hActBounds.trans (le_mul_of_one_le_right (by positivity) hOneLeWMul)) x (boundedSet_mono l1 x1) y m
  rw [hNormEvalProd ⟨y, m⟩, mul_pow, ← mul_assoc, mul_right_comm, t] at this
  have r := one2 t0 (fun G u => by
    obtain ⟨Z, u1, -, rfl⟩ := hExistsZ G u
    have := mul_le_mul_of_nonneg_right (c2 Z u1) t0.le
    rwa [one_mul, ← norm_mul, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.1 t0)] at this) s1 (le_of_mul_le_mul_right this (pow_pos scaled_C_zero_add_beta_le_C_zero_aux _))
  have hOneLeW : 1 ≤ W := by have := (Nat.one_le_pow _ _ (by positivity)).trans exists_singleton_norm_lower_bound; omega
  have l : (e * (4 * W ^ 2) ^ S.card + W : ℝ) ≤ L := by
    exact_mod_cast le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (by positivity) Sc)) W) hLBound12
  rw [t]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l t0.le)
  rw [add_mul, ← sub_sub_cancel (2 * c * C.θ 3 y o) (TangentSymplecticCorrespondence.Q.exists_lattice_matrix_factorization ..), add_comm]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right hNormTwoCLe t0.le)) r)

theorem height_properties_of_number_field_eq (hyPolar : heightSubmodule.AuxiliaryPolynomialExistence4) {F : ℕ → ℕ} {S : Scheme2} (g : MonotoneWithAckermannLowerBound F) (red : AdaptedPolynomialBasis F) (co : ProjectiveThetaImageInvariance F) (hCompat38 : growthEstimate2 F) (cm : HolomorphicCoordinateHeightComparison F S) : ProjectiveHeightLaws (hxPolar F) S := by
  intro D R b s l α q k hkCond bs y m
  obtain ⟨a1, d, d1, h⟩ := entry_and_degree_bounds s.1 s.2.1.1 q
  have B := (bounded_datum_iterate g s 4).1
  have hStepTwo := (bounded_datum_iterate g s 2).1
  have r : ∀ j, R ≤ F^[j] R := fun j => J.ground_iterate_mono_count g j.zero_le R
  have hNLeATwo : ∀ j, D.n ≤ A j (F^[2] R) := fun j => Setup6.standardProductBasis (s.2.1.1.trans (r 2))
  have hIterTwoLeA : ∀ j, F^[2] R ≤ A j (F^[4] R) := fun j => Setup6.standardProductBasis (J.ground_iterate_mono_count g (by decide) R)
  have hIterThreeLeA : ∀ j, F^[3] R ≤ A j (F^[4] R) := fun j => Setup6.standardProductBasis (J.ground_iterate_mono_count g (by decide) R)
  have c := norm_transformed_theta_le cn sl hyPolar (K := A 4 (F^[4] R)) (W := A 5 (F^[4] R)) (L := A 10 (F^[4] R)) h
    (fun i j => (a1 i j).trans (by exact_mod_cast (Setup6.ad s.1 (j := 0) le_rfl (Setup6.constantLift s.1 (by decide))).trans (A_iterate_le_iterate g (i := 0) (k := 4) R)))
    (s.2.1.1.trans (r 4)) bs
    ((red D _ (bounded_datum_iterate g s 1)).2.2 _ (mul_pos three_pos (pow_pos h.1 2))
      ((Setup6.segmentProfile s.1 (Setup6.constantLift s.1 (by decide)) (Setup6.scale2 s.1 d1 (Setup6.constantLift s.1 (by decide)))).trans (A_iterate_le_iterate g (i := 0) (k := 1) R)))
    (forAllPeriodPoints.at hCompat38 g s 0 2) (forAllPeriodPoints.at co g s 0 2) (forAllPeriodPoints.at cm g s 3 4) (J.ground_iterate_mono_count g (a := 2) (by decide) R) (hIterThreeLeA 0)
    ((Setup6.scale2 hStepTwo (Setup6.scale2 hStepTwo (Setup6.ad hStepTwo (Setup6.segmentProfile hStepTwo (j := 0) (Setup6.constantLift hStepTwo (by decide)) le_rfl) (Setup6.constantLift hStepTwo (by decide))) (hNLeATwo _)) (hNLeATwo _)).trans
      (A_iterate_le_iterate g (i := 2) (k := 3) R))
    (Setup6.scale2 B (Setup6.segmentProfile B (hIterTwoLeA _) (Setup6.ad B (Setup6.constantLift B (by decide)) (Setup6.scale2 B (j := 0) le_rfl (Setup6.constantLift B (by decide))))) (hIterTwoLeA _))
    (Setup6.scale2 B le_rfl (Setup6.ad B (Setup6.standardProductBasis (hkCond.trans (r 4))) (Setup6.constantLift B (by decide)))) (Setup6.segmentProfile B (Setup6.constantLift B (by decide)) (hIterThreeLeA _))
    (Setup6.ad B (Setup6.segmentProfile B (Setup6.standardProductBasis le_rfl) (Setup6.scale2 B (Setup6.segmentProfile B (Setup6.constantLift B (by decide)) (Setup6.scale2 B le_rfl (Setup6.constantLift B (by decide)))) (hIterThreeLeA _)))
      (Setup6.up le_rfl)) m
  have u : ((A 10 (F^[4] R) : ℕ) : ℝ) ^ 2 ≤ b := by
    exact_mod_cast ((Setup6.scale2 B le_rfl (Setup6.constantLift B (by decide : 2 ≤ _))).trans (A_iterate_le_iterate g (i := 4) (k := 6) R)).trans (iterate_le_of_scale_le g l)
  obtain ⟨_, _, finalCost, -⟩ := (cn D).2.2.2.2
  have hAtY := (finalCost y m).1
  have g1 := (finalCost _ (h.2.1.2 y m)).1
  have v : ‖(S.C D).θ 3 (translateWitt α y)‖ ≤ A 10 (F^[4] R) * ‖(S.C D).θ 3 y‖ * ‖D.idx5 (ratMatrixToComplex α) y‖ ^ k :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have := c i
      rwa [TangentSymplecticCorrespondence.Q.exists_lattice_matrix_factorization, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (factor_ne_zero_and_cocycle cn h m).1) k)] at this
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) v 2) (pow_pos g1 k).le).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right u (by positivity)))
  rw [← inducedMap cn h m]
  change _ * blockMinGram D (translateWitt α y) ^ k = _
  ring

end PureShimuraBounds2.ValuationMatrixBounds.TransformedThetaBounds
