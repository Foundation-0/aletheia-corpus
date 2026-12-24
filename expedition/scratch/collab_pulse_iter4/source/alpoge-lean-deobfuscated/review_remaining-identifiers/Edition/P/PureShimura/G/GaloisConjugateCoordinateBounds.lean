/- Reading edition
Studies Galois conjugates of a special point's coordinates in the Lie algebra. Killing
form orthogonality, commuting adjoint cubes and integrality give finitely many conjugates,
bounded traces and explicit denominators.
-/

import P.PureShimura.G.GaloisStableSetsAndSmallSplittingPrimes
import P.PureShimura.C.CompatibleLiftComposition
import P.PureShimura.N.NonarchimedeanAbsoluteValueLemmas
import P.PureShimura.S.SpecialPointTorsionIntegrality
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.G.GaloisDensityAndEigenvectorLemmas
import P.PureShimura.G.GaloisRestrictionAndFrobeniusRoots

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ZilberPinkStatement2
open Matrix Module Complex PureShimura2.L PureShimura2.Top.U
open hasTranslationInvariantSize (IsIntegralAutomorph minpolyRootSet)
open Transfer4 (RulePiece)
variable {n : ℕ} {D : Datum2} {x y : Vec2 D.n ℝ} {U V : RationalSubspace D.n} {a b : Vec2 D.n ℂ}

theorem mul_det_mem_of_mulVec_mem {R : Subring ℂ} {G : SquareMatrix n ℤ} {e : ℂ} {w : Vec2 n ℂ} (h : ∀ i, e * (G.map (Int.cast : ℤ → ℂ) *ᵥ w) i ∈ R) (i) :
    e * G.det * w i ∈ R := by
  have : G.adjugate.map (Int.castRingHom ℂ) *ᵥ G.map (Int.castRingHom ℂ) *ᵥ w = (G.det : ℂ) • w := by
    rw [mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, ← RingHom.mapMatrix_apply, map_zsmul, map_one, smul_mulVec, one_mulVec,
      Int.cast_smul_eq_zsmul]
  rw [mul_assoc, show (G.det : ℂ) * w i = _ from (congrFun this i).symm, mulVec, dotProduct, Finset.mul_sum]
  exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (intCast_mem R _) (h j)
def On2 {ν : AbsoluteValue ℂ ℝ} (add7 : IsNonarchimedean ν) : Subring ℂ where
  carrier := {a | ν a ≤ 1}
  mul_mem' a b := (ν.map_mul _ _).trans_le (mul_le_one₀ a (ν.nonneg _) b)
  one_mem' := ν.map_one.le
  add_mem' a b := (add7 _ _).trans (max_le a b)
  zero_mem' := ν.map_zero.trans_le zero_le_one
  neg_mem' a := (ν.map_neg _).trans_le a
theorem den_coprime_of_le_one {p : ℕ} (v : RulePiece p) {t : ℚ} (h : v.ν t ≤ 1) : t.den.Coprime p := ((Nat.Prime.coprime_iff_not_dvd v.hp.1).2 fun ⟨s, e⟩ => by
  have u := Top.RealRootApproximation.scaleParameter v.add7 v.hp.1 (hasTranslationInvariantSize.nu_lt_one v) (t := t.num) fun d => v.hp.1.one_lt.ne'
    (Nat.eq_one_of_dvd_coprimes t.reduced (Int.natCast_dvd.1 d) ⟨s, e⟩)
  rw [show (t.num : ℂ) = p * (s * t) by rw [← mul_assoc, ← Nat.cast_mul, ← e]; exact_mod_cast t.den_mul_eq_num.symm, map_mul] at u
  exact ((mul_le_of_le_one_right (v.ν.nonneg _) ((On2 v.add7).mul_mem (natCast_mem (On2 v.add7) s) h)).trans_lt (hasTranslationInvariantSize.nu_lt_one v)).ne u).symm
theorem additional_joint_input_proof (a2 : Siegel2.F.GaloisTransitivity) {η : SquareMatrix n ℚ} {H : SquareMatrix n ℂ} (s : (minpoly ℚ η).Separable) (u : ∀ a ∈ minpolyRootSet η, ‖a‖ = 1) {p p' j : ℕ}
    (v : RulePiece p) (v' : RulePiece p') (h : ∀ a ∈ minpolyRootSet η, v.ν (p * a) ≤ 1) (h' : ∀ a ∈ minpolyRootSet η, v'.ν (p' * a) ≤ 1) {A : SquareMatrix n ℤ}
    (hA : A.map (Int.cast : ℤ → ℂ) = ((p * p' : ℕ) : ℂ) ^ j • η.map (Rat.cast : ℚ → ℂ)) {κ : ℂ → ℤ}
    (e : ∀ (a : ℂ) z, η.map (Rat.cast : ℚ → ℂ) *ᵥ z = a • z → H *ᵥ z = (κ a : ℂ) • z) :
    ∃ E : ℤ, E ≠ 0 ∧ E.natAbs ≤ ((p * p' * 2) ^ n) ^ n ∧ ∀ i k, E * H i k ∈ ReducedFourVertexData (p * p') := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ, ∀ a, a ∈ T ↔ a ∈ minpolyRootSet η := ⟨_, fun _ => ((minpoly ℚ η).rootSet_finite ℂ).mem_toFinset⟩
  have hCardTLe : T.card ≤ n := by
    rw [← Set.ncard_coe_finset, show (T : Set ℂ) = minpolyRootSet η from Set.ext hT]
    exact (Polynomial.ncard_rootSet_le _ ℂ).trans ((Polynomial.natDegree_le_of_dvd η.minpoly_dvd_charpoly
      η.charpoly_monic.ne_zero).trans_eq (η.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n)))
  have t : ∀ a ∈ T, a ∈ ReducedFourVertexData (p * p') := fun a m =>
    let ⟨z, z0, w⟩ := mem_minpoly_rootSet_iff_eigenvalue.1 ((hT a).1 m); ⟨j, isIntegral_of_eigenvalue_int_matrix ⟨z, z0, by rw [hA, smul_mulVec, w, smul_smul]⟩⟩
  have l := discriminant_mul_entry_mem s (fun a m => (hT a).2 (mem_minpoly_rootSet_iff_eigenvalue.2 m)) t (fun i k => ⟨j, (congrArg (IsIntegral ℤ) (congrFun₂ hA i k)).mp
    (isIntegral_intCast _)⟩) (p * p') e
  have m : ∀ R : Subring ℂ, (∀ a ∈ T, ((p * p' : ℕ) : ℂ) * a ∈ R) → ∏ a ∈ T, ∏ b ∈ T.erase a, (((p * p' : ℕ) : ℂ) * (a - b)) ∈ R :=
    fun R h => prod_mem fun a m => prod_mem fun b m' => mul_sub (α := ℂ) _ a b ▸ sub_mem (h a m) (h b (Finset.mem_of_mem_erase m'))
  have q0 := mul_pos v.hp.1.pos v'.hp.1.pos
  obtain ⟨r, hr⟩ := scaleFactor5.SpecialPointStructure.rational_of_galois_fixed a2 (c := ∏ a ∈ T, ∏ b ∈ T.erase a, (((p * p' : ℕ) : ℂ) * (a - b))) fun σ => by
    have w : ∀ a, a ∈ T ↔ σ a ∈ T := fun a => by
      rw [hT, hT]; exact ⟨hasTranslationInvariantSize.mem_rootSet_of_galois σ, fun m => σ.symm_apply_apply a ▸ hasTranslationInvariantSize.mem_rootSet_of_galois σ.symm m⟩
    simp only [map_prod]
    exact Finset.prod_equiv σ.toEquiv w fun a _ => Finset.prod_equiv σ.toEquiv (fun b => by simp [← w]) fun b _ => by simp
  have d := den_eq_one_of_coprime (hr ▸ m _ fun a b => mul_mem (natCast_mem _ _) (t a b)) (Nat.Coprime.mul_right
    (den_coprime_of_le_one v (hr ▸ m (On2 v.add7) fun a b => by
      rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (h a ((hT a).1 b)) (natCast_mem _ _)))
    (den_coprime_of_le_one v' (hr ▸ m (On2 v'.add7) fun a b => by
      rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (h' a ((hT a).1 b)))))
  rw [← Rat.coe_int_num_of_den_eq_one d, Rat.cast_intCast] at hr
  refine ⟨r.num, Int.cast_ne_zero (α := ℂ).1 (hr ▸ Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b m =>
    mul_ne_zero (Nat.cast_ne_zero.2 q0.ne') (sub_ne_zero.2 (Finset.ne_of_mem_erase m).symm)), ?_, hr ▸ l⟩
  have k : ∀ (S : Finset ℂ) (f : ℂ → ℂ) (B : ℕ), 0 < B → S.card ≤ n → (∀ a ∈ S, ‖f a‖ ≤ B) → ‖∏ a ∈ S, f a‖ ≤ (B ^ n : ℕ) :=
    fun S f B b c g => by
      rw [norm_prod, Nat.cast_pow]
      refine le_trans ?_ (pow_le_pow_right₀ (Nat.one_le_cast.2 b) c)
      rw [← Finset.prod_const]
      gcongr with a m
      exact g a m
  have := k T _ _ (by positivity) hCardTLe fun a m => k (T.erase a) (fun b => ((p * p' : ℕ) : ℂ) * (a - b)) (p * p' * 2) (by positivity)
    (Finset.card_erase_le.trans hCardTLe) fun b m' => by
      rw [norm_mul, norm_natCast, Nat.cast_mul (p * p')]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by
        rw [u a ((hT a).1 m), u b ((hT b).1 (Finset.mem_of_mem_erase m'))]; norm_num)) (Nat.cast_nonneg _)
  rw [← hr, norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this

def logHeight2 (x : Vec2 n ℝ) (σ : IsIntegralAutomorph) : Vec2 n ℂ := σ ∘ (I • permutationTags x)
theorem ad_conjugate_eq_map (σ : IsIntegralAutomorph) : ad D.L ℂ (logHeight2 x σ) = σ.toRingHom.mapMatrix (iSmulAd D.L (permutationTags x)) := by
  rw [iSmulAd, ← ad_smul]; exact (H.SpecialPointTorsion.ad_map_ringHom σ.toRingHom (I • permutationTags x)).symm
theorem ad_cube_eq_self (h : x ∈ D.X) (σ : IsIntegralAutomorph) : ad D.L ℂ (logHeight2 x σ) * ad D.L ℂ (logHeight2 x σ) * ad D.L ℂ (logHeight2 x σ) = ad D.L ℂ (logHeight2 x σ) := by
  rw [ad_conjugate_eq_map, ← map_mul, ← map_mul]; exact congrArg _ (tripotent_of_mem_period (PrimeFiltrationFamily.mem_period_points_of_mem_domain h))
theorem logHeight_mem_degreeBlock (h : x ∈ project2 U) (σ : IsIntegralAutomorph) : logHeight2 x σ ∈ degreeBlock U := mem_rationalSpan_iff_forall_functional.2 fun φ => mem_real_span_iff_rho_add_central.1 h (φ ∘ₗ σ.toRingHom.toRatAlgHom.toLinearMap ∘ₗ
  LinearMap.mulLeft ℚ I ∘ₗ ofRealHom.toRatAlgHom.toLinearMap)
theorem cast_mem_complexSpan2 {u} (h : u ∈ U) : padicVal ℂ u ∈ degreeBlock U := Submodule.subset_span ⟨u, h, rfl⟩
theorem ad_mulVec_eq_zero_of_span (h : ∀ u ∈ U, ∀ v ∈ V, ad D.L ℚ u *ᵥ v = 0) (m : a ∈ degreeBlock U) (m' : b ∈ degreeBlock V) : ad D.L ℂ a *ᵥ b = 0 := by
  have k : ∀ {W : RationalSubspace D.n} {a b}, (∀ v ∈ W, ad D.L ℂ a *ᵥ padicVal ℂ v = 0) → b ∈ degreeBlock W → ad D.L ℂ a *ᵥ b = 0 := fun {W a b} e c =>
    Submodule.span_le (p := LinearMap.ker (ad D.L ℂ a).mulVecLin).2 (Set.forall_mem_image.2 e) c
  refine k (fun v c => ?_) m'
  rw [ad_mul_vec_antisymm, k (fun u d => ?_) m, neg_zero]
  rw [ad_mul_vec_antisymm, ad_ratCast_eq_ratCastMatrix_ad, ratCastMatrix_mulVec, h u d v c, neg_eq_zero]
  exact funext fun _ => Rat.cast_zero
theorem stabilizer_proj_eq_of_cond_indep (h : ad D.L ℂ a *ᵥ b = 0) : ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a :=
  sub_eq_zero.1 ((ad_bracket_eq_commutator a b).symm.trans (by rw [h, ad_zero]))
theorem killingMatrix_complex_eq_cast : killingMatrix2 D.L ℂ = hqMem3 ℂ (killingMatrix2 D.L ℚ) := Matrix.ext fun i j => by simp [killingMatrix2, hqMem3]
theorem killingMatrix_complex_eq_intCast : killingMatrix2 D.L ℂ = (killingMatrix2 D.L ℤ).map Int.cast := Matrix.ext fun i j => by simp [killingMatrix2]
theorem killing_orthogonal_span {S : Set (Vec2 D.n ℂ)} (h : ∀ u ∈ S, a ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ u = 0) (m : b ∈ Submodule.span ℂ S) : a ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ b = 0 :=
  (toBilin'_apply' _ _ _).symm.trans (Submodule.span_le (p := LinearMap.ker (toBilin' (killingMatrix2 D.L ℂ) a)).2
    (fun u c => (toBilin'_apply' _ _ _).trans (h u c)) m)
theorem killing_orthogonal_complexSpan {w} (h : ∀ u ∈ U, w ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ u = 0) (m : b ∈ degreeBlock U) : padicVal ℂ w ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ b = 0 :=
  killing_orthogonal_span (Set.forall_mem_image.2 fun u c => show _ ⬝ᵥ _ *ᵥ padicVal ℂ u = _ by
    rw [killingMatrix_complex_eq_cast, ratCastMatrix_mulVec, ← Rat.cast_zero, ← h u c]; simp [padicVal, dotProduct]) m
theorem eq_zero_of_killing_orthogonal2 (h : D.TorsionMatrixCompatibility U y) (m : b ∈ degreeBlock U) (o : ∀ a ∈ degreeBlock U, b ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ a = 0) : b = 0 := funext fun i =>
  (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (PrimeFiltrationFamily.trace_form_nondegenerate h (mem_rationalSpan_iff_forall_functional.1 m φ) fun u c => by
    have := congrArg φ (o _ (cast_mem_complexSpan2 c))
    rw [killingMatrix_complex_eq_cast, ratCastMatrix_mulVec, map_zero] at this
    simpa only [dotProduct, padicVal, map_sum, mul_comm (b _), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm _ (φ _),
      Function.comp_apply] using this) i
theorem ad_levelThetaCoord_eq_map (u : Vec2 D.n ℤ) : ad D.L ℂ (padicVal ℂ (matrixCentralizer u)) = (ad D.L ℤ u).map Int.cast :=
  ((H.SpecialPointTorsion.ad_map_ringHom (Int.castRingHom ℂ) u).trans (congrArg _ (funext fun _ => (Rat.cast_intCast _).symm))).symm
theorem levelThetaCoord_single (i : Fin n) : padicVal ℂ (matrixCentralizer (Pi.single i 1)) = Pi.single i 1 := funext fun j => by
  by_cases d : j = i <;> simp [padicVal, matrixCentralizer, d]
theorem killing_scaled_difference {N : ℕ} {u u' : Vec2 D.n ℤ} (h : ∀ z ∈ U, ((N : ℚ) • matrixCentralizer u - matrixCentralizer u') ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ z = 0) (m : b ∈ degreeBlock U) :
    N * (padicVal ℂ (matrixCentralizer u) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ b) = padicVal ℂ (matrixCentralizer u') ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ b := by
  have := killing_orthogonal_complexSpan h m
  rwa [show padicVal ℂ ((N : ℚ) • matrixCentralizer u - matrixCentralizer u') = (N : ℂ) • padicVal ℂ (matrixCentralizer u) - padicVal ℂ (matrixCentralizer u') from funext fun _ => by simp [padicVal],
    sub_dotProduct, smul_dotProduct, sub_eq_zero] at this
theorem killingMatrix_det_ne_zero2 (D : Datum2) : (killingMatrix2 D.L ℤ).det ≠ 0 := fun z => killing_det_ne_zero (R := ℂ) D.mem (by rw [killingMatrix_complex_eq_intCast, ← Int.cast_det, z, Int.cast_zero])

variable (c : D.IsSpecialPoint x)
include c
theorem ad_commute_of_mem_partner (m : a ∈ degreeBlock (D.partner x)) (m' : b ∈ degreeBlock (D.partner x)) : ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a :=
  stabilizer_proj_eq_of_cond_indep (ad_mulVec_eq_zero_of_span (fun u d v e => c.2.le (Submodule.subset_span ⟨u, d, v, e, rfl⟩)) m m')
theorem logHeight_mem_degreeBlock_partner (σ : IsIntegralAutomorph) : logHeight2 x σ ∈ degreeBlock (D.partner x) := logHeight_mem_degreeBlock (admissible_minimal_subspace c.1).2.2 σ
theorem span_le_conjugates : degreeBlock (D.partner x) ≤ Submodule.span ℂ (Set.range (logHeight2 x)) := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (I • permutationTags x))) := IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 fun i => (IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)).mul (H.SpecialPointTorsion.special_point_coords_integral c i))
  have : D.partner x ≤ D.partner x ⊓ ((Submodule.span ℂ (Set.range (logHeight2 x))).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _) :=
    sInf_le ⟨fun u d v e => bot_le (α := RationalSubspace D.n) (c.2.le (Submodule.subset_span ⟨u, d.1, v, e.1, rfl⟩)),
      mem_real_span_iff_rho_add_central.2 fun φ => ⟨mem_real_span_iff_rho_add_central.1 (admissible_minimal_subspace c.1).2.2 φ, (congrArg (· ∈ Submodule.span ℂ (Set.range (logHeight2 x)))
        (funext fun i => by simp [permutationTags])).mp (dual_apply_sum_mul_eval (z := I • permutationTags x) _ (ext' _)
          (fun i => IntermediateField.subset_adjoin ℚ (Set.range (I • permutationTags x)) ⟨i, rfl⟩) (φ ∘ₗ imLm.restrictScalars ℚ))⟩⟩
  exact Submodule.span_le.2 (Set.forall_mem_image.2 fun u d => (this d).2)
theorem exists_independent_logHeight_span : ∃ s ≤ D.n, ∃ τ : Fin s → IsIntegralAutomorph, LinearIndependent ℂ (logHeight2 x ∘ τ) ∧ degreeBlock (D.partner x) ≤ Submodule.span ℂ (Set.range (logHeight2 x ∘ τ)) ∧
    ∀ b ∈ degreeBlock (D.partner x), (∀ i, logHeight2 x (τ i) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ b = 0) → b = 0 := by
  obtain ⟨f, f1, f2, hSpanEq⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (logHeight2 x))
  choose τ hτ using f1
  obtain rfl : logHeight2 x ∘ τ = f := funext hτ
  have := (span_le_conjugates c).trans f2.ge
  exact ⟨_, (Submodule.finrank_le _).trans_eq (finrank_fin_fun ℂ), τ, hSpanEq, this, fun b m o => eq_zero_of_killing_orthogonal2 (compatible_of_admissible (admissible_minimal_subspace c.1)) m
    fun a d => killing_orthogonal_span (Set.forall_mem_range.2 fun i => (killing_symm _ _).trans (o i)) (this d)⟩
theorem blockMinGram (σ τ : IsIntegralAutomorph) : ∃ t : ℤ, |t| ≤ D.n ∧ logHeight2 x σ ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ logHeight2 x τ = t :=
  killing_eq_trace_ad_mul (logHeight2 x σ) (logHeight2 x τ) ▸ trace_mul_idempotent_bounded (ad_cube_eq_self c.1 σ) (ad_cube_eq_self c.1 τ) (ad_commute_of_mem_partner c (logHeight_mem_degreeBlock_partner c σ) (logHeight_mem_degreeBlock_partner c τ))
theorem logHeight_range_finite_card_le : (Set.range (logHeight2 x)).Finite ∧ (Set.range (logHeight2 x)).ncard ≤ (2 * D.n + 1) ^ D.n := by
  classical
  obtain ⟨s, l, τ, -, -, sp⟩ := exists_independent_logHeight_span c
  choose g g1 g2 using blockMinGram c
  have m : Set.MapsTo (fun w i => logHeight2 x (τ i) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ w) (Set.range (logHeight2 x))
      ((Fintype.piFinset fun _ : Fin s => Finset.Icc (-D.n : ℤ) D.n).image fun t i => (t i : ℂ)) := by
    rintro _ ⟨σ, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun i => g (τ i) σ, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (g1 _ _)),
      funext fun i => (g2 _ _).symm⟩)
  have i : Set.InjOn (fun w i => logHeight2 x (τ i) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ w) (Set.range (logHeight2 x)) := by
    rintro _ ⟨σ, rfl⟩ _ ⟨ρ, rfl⟩ e
    exact sub_eq_zero.1 (sp _ (sub_mem (logHeight_mem_degreeBlock_partner c σ) (logHeight_mem_degreeBlock_partner c ρ)) fun i => by
      rw [mulVec_sub, dotProduct_sub]; exact sub_eq_zero.2 (congrFun e i))
  refine ⟨(Finset.finite_toSet _).of_injOn m i, (Set.ncard_le_ncard_of_injOn _ m i).trans ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le.trans ?_))⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fin]
  exact (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) l)
variable {N : ℕ} (d : D.PrimePowerOrbitLocalSpec (D.partner x) N)
include d
theorem isIntegral_scaled_conjugate (σ : IsIntegralAutomorph) (i) : IsIntegral ℤ (N * (killingMatrix2 D.L ℤ).det * logHeight2 x σ i) :=
  mul_det_mem_of_mulVec_mem (R := (integralClosure ℤ ℂ).toSubring) (fun j => by
    obtain ⟨u, u1, hLeMul3⟩ := d.2 (Pi.single j 1)
    have := killing_scaled_difference hLeMul3 (logHeight_mem_degreeBlock_partner c σ)
    rw [levelThetaCoord_single, single_dotProduct, one_mul, killing_symm, killing_eq_trace_ad_mul] at this
    rw [← killingMatrix_complex_eq_intCast, this]
    exact trace_mul_mem_of_eigenvalues_mem (ad_cube_eq_self c.1 σ) (ad_commute_of_mem_partner c (logHeight_mem_degreeBlock_partner c σ) (cast_mem_complexSpan2 u1)) fun a e => isIntegral_of_eigenvalue_int_matrix (ad_levelThetaCoord_eq_map u ▸ e)) i
theorem conjugates_fixed_off_level : IsFixedByInertia {a | ∃ σ i, logHeight2 x σ i = a} ((2 * D.n).factorial * (N * (killingMatrix2 D.L ℤ).det).natAbs) := by
  refine ⟨mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2 (mul_ne_zero (Nat.cast_ne_zero.2 d.1.ne') (killingMatrix_det_ne_zero2 D))), ?_⟩
  rintro l O σ p v e z _ ⟨ρ, i, rfl⟩
  obtain ⟨s, -, τ, -, -, sp⟩ := exists_independent_logHeight_span c
  refine congrFun (sub_eq_zero.1 (sp _ (sub_mem (logHeight_mem_degreeBlock_partner c (ρ.trans σ)) (logHeight_mem_degreeBlock_partner c ρ)) fun j => ?_)) i
  obtain ⟨t, t1, t2⟩ := blockMinGram c (τ j) (ρ.trans σ)
  obtain ⟨t', hGramBound, hGramSpec⟩ := blockMinGram c (τ j) ρ
  have i := isIntegral_scaled_conjugate c d
  rw [← Int.cast_natCast, ← Int.cast_mul] at i
  generalize N * (killingMatrix2 D.L ℤ).det = m at *
  have k : logHeight2 x (τ j) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ (logHeight2 x (ρ.trans σ) - logHeight2 x ρ) = (t - t' : ℤ) := by
    rw [mulVec_sub, dotProduct_sub, t2, hGramSpec, Int.cast_sub]
  have := val_one2 O p v (t := m * (m * (t - t'))) (by
    rw [Int.cast_mul, Int.cast_mul, ← k, ← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul (m : ℂ) (logHeight2 x (τ j)), ← smul_dotProduct,
      ← mulVec_smul, dotProduct_mulVec]
    refine O.valuation.map_sum_lt one_ne_zero fun a _ => ?_
    rw [map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (sum_mem fun b _ =>
      mul_mem (mem_of_isIntegral O (i _ b)) (intCast_mem O _)))).trans_lt ?_
    simpa [logHeight2, mul_sub] using valuation_sub_lt_one_of_inertia e (i ρ a))
  have q := Nat.prime_iff_prime_int.1 p
  have z' : ¬ (l : ℤ) ∣ m := fun w => z ((Int.natCast_dvd.1 w).mul_left _)
  rw [k, Int.eq_zero_of_abs_lt_dvd ((q.dvd_or_dvd ((q.dvd_or_dvd this).resolve_left z')).resolve_left z') (by
    have := not_le.1 fun w => z ((p.dvd_factorial.2 w).mul_right _)
    have := abs_sub t t'
    omega), Int.cast_zero]
theorem den {q : ℕ} (co : N.Coprime q) {E : ℤ} (hENeZero : E ≠ 0) (h : ∀ i j, E * iSmulAd D.L (permutationTags x) i j ∈ ReducedFourVertexData q) :
    ∃ N' ≤ D.n.factorial * (D.n + 1) ^ D.n * (killingMatrix2 D.L ℤ).det.natAbs * E.natAbs ^ 2, D.PrimePowerOrbitLocalSpec (D.partner x) N' := by
  obtain ⟨s, l, τ, li, sp, hBasisAux⟩ := exists_independent_logHeight_span c
  choose g g1 g2 using blockMinGram c
  have kw : ∀ σ u, E * (padicVal ℂ (matrixCentralizer u) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ logHeight2 x σ) ∈ ReducedFourVertexData q := fun σ u => by
    simp only [killing_eq_trace_ad_mul, ad_levelThetaCoord_eq_map, ad_conjugate_eq_map, trace, diag_apply, mul_apply, Finset.mul_sum, mul_left_comm (E : ℂ)]
    exact sum_mem fun i _ => sum_mem fun j _ => mul_mem (intCast_mem _ _) (by simpa using galois_map_mem2 σ (h j i))
  have ww := fun σ => mul_det_mem_of_mulVec_mem (G := killingMatrix2 D.L ℤ) (w := logHeight2 x σ) fun j => by
    simpa only [levelThetaCoord_single, single_dotProduct, one_mul, killingMatrix_complex_eq_intCast] using kw σ (Pi.single j 1)
  have G : ∀ t i, ((of fun i j => g (τ i) (τ j)).map (Int.cast : ℤ → ℂ) *ᵥ t) i =
      logHeight2 x (τ i) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ∑ j, t j • (logHeight2 x ∘ τ) j := fun t i => by
    simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, Function.comp_apply, g2, smul_eq_mul, mul_comm (t _)]
    rfl
  have hAbsDetLe : |(of fun i j => g (τ i) (τ j)).det| ≤ _ := det_le (abv := AbsoluteValue.abs) fun i j => g1 (τ i) (τ j)
  generalize (of fun i j => g (τ i) (τ j)) = Γ at G hAbsDetLe
  have hDetNeZero : Γ.det ≠ 0 := fun z => by
    obtain ⟨t, t0, e⟩ := (exists_mulVec_eq_zero_iff (M := Γ.map (Int.cast : ℤ → ℂ))).2 (by rw [← Int.cast_det, z, Int.cast_zero])
    exact t0 (funext (Fintype.linearIndependent_iff.1 li t (hBasisAux _ (sum_mem fun j _ => Submodule.smul_mem _ _ (logHeight_mem_degreeBlock_partner c _))
      fun i => (G t i).symm.trans (congrFun e i))))
  have hRatNNeZero : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
  refine ⟨(E * Γ.det * (E * (killingMatrix2 D.L ℤ).det)).natAbs, ?_, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero hENeZero hDetNeZero) (mul_ne_zero hENeZero (killingMatrix_det_ne_zero2 D))),
    fun u => ?_⟩
  · have : Γ.det.natAbs ≤ D.n.factorial * (D.n + 1) ^ D.n := le_trans (by
      rw [Fintype.card_fin, ← Int.natCast_natAbs, nsmul_eq_mul] at hAbsDetLe; exact_mod_cast hAbsDetLe) (Nat.mul_le_mul (Nat.factorial_le l)
        ((Nat.pow_le_pow_left D.n.le_succ s).trans (Nat.pow_le_pow_right D.n.succ_pos l)))
    simp only [Int.natAbs_mul]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  obtain ⟨u', u1, hLeMul3⟩ := d.2 u
  obtain ⟨t, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp (cast_mem_complexSpan2 ((D.partner x).smul_mem (N : ℚ)⁻¹ u1)))
  have t1 := mul_det_mem_of_mulVec_mem (R := ReducedFourVertexData q) (G := Γ) (e := E) (w := t) fun i => by
    rw [G, e, killing_symm, show padicVal ℂ ((N : ℚ)⁻¹ • matrixCentralizer u') = (N : ℂ)⁻¹ • padicVal ℂ (matrixCentralizer u') from funext fun _ => by simp [padicVal], smul_dotProduct,
      ← killing_scaled_difference hLeMul3 (logHeight_mem_degreeBlock_partner c _), smul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 d.1.ne')]
    exact kw _ u
  have t2 : ∀ i, ((E * Γ.det * (E * (killingMatrix2 D.L ℤ).det) : ℤ) : ℂ) * padicVal ℂ ((N : ℚ)⁻¹ • matrixCentralizer u') i ∈ ReducedFourVertexData q := fun i => by
    rw [← e, Finset.sum_apply, Finset.mul_sum]
    exact sum_mem fun j _ => by
      convert mul_mem (t1 j) (ww (τ j) i) using 1
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]; push_cast; ring
  generalize E * Γ.det * (E * (killingMatrix2 D.L ℤ).det) = m at t2
  have hNumCastEq : matrixCentralizer (fun i => (((m.natAbs : ℚ) • (N : ℚ)⁻¹ • matrixCentralizer u') i).num) = (m.natAbs : ℚ) • (N : ℚ)⁻¹ • matrixCentralizer u' := funext fun i =>
    Rat.coe_int_num_of_den_eq_one (den_eq_one_of_coprime (q := q) (by
      rw [Nat.cast_natAbs]
      rcases abs_choice m with w | w <;> rw [w]
      · simpa [padicVal] using t2 i
      · simpa [padicVal] using t2 i) (co.coprime_dvd_left (den_dvd_of_isIntegral_mul (by
        convert isIntegral_intCast (R := ℤ) (B := ℂ) (m.natAbs * u' i) using 1
        have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
        simp only [matrixCentralizer, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_inv, Rat.cast_intCast, Int.cast_mul,
          Int.cast_natCast]
        field_simp))))
  refine ⟨_, hNumCastEq ▸ (D.partner x).smul_mem _ ((D.partner x).smul_mem _ u1), fun z w => ?_⟩
  rw [hNumCastEq, ← smul_sub, ← inv_smul_smul₀ hRatNNeZero (matrixCentralizer u), ← smul_sub, smul_dotProduct, smul_dotProduct, hLeMul3 z w, smul_zero, smul_zero]
end PureShimura2.ZilberPinkStatement2
