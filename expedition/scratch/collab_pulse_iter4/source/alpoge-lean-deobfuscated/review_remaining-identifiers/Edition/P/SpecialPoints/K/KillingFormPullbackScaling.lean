/- Reading edition
Shows exponentials of embedded elements fix vectors annihilated by the embedding and that
the pulled back quadratic form equals a rational multiple of the source form.
-/

import P.SpecialPoints.K.KillingFormRationalityUnderEmbedding
import P.SpecialPoints.C.CoordinateBoundsReductionLattices
import P.SpecialPoints.I.IteratedGrowthBoundConversions
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly
import P.PureShimura.C.CongruenceActionPairSubgroup

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.MatrixSubspaceSizeProperties
open PureShimura2 PureShimura2.Datum2 Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.U PureShimura2.ModularFunctionBounds.logDisc Submodule
open NormedSpace (exp)
open scoped PureShimura2.N.NilpotentOrbitDegeneration
variable {H D : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : Vec2 D.n ℝ} {q : ℚ}

theorem smul_up_eq_self (c : ad D.L ℝ z * realMatrix φ = 0) (x : Vec2 H.n ℝ) : exp (ad D.L ℝ (realMatrix φ *ᵥ x)) *ᵥ z = z := funext fun i => by
  have e : ad D.L ℝ (realMatrix φ *ᵥ x) *ᵥ z = 0 := by rw [ad_mul_vec_antisymm, mulVec_mulVec, c, zero_mulVec, neg_zero]
  have : _ * _ = _ * _ := exp_mem_subalgebra (intertwinerSubalgebra (replicateCol (Fin 1) z)) (A := ad D.L ℝ (realMatrix φ *ᵥ x)) (B := 0)
    (show _ * _ = _ * _ from Matrix.ext fun i j => (congrFun e i).trans (by simp))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at this
  exact congrFun (congrFun this i) 0
theorem form_pullback_eq (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (c : ad D.L ℝ z * realMatrix φ = 0) (k : φᵀ * killingMatrix2 D.L ℚ * φ = q • killingMatrix2 H.L ℚ)
    (y u : Vec2 H.n ℝ) : 𝐐[D, realMatrix φ *ᵥ y + z] (realMatrix φ *ᵥ u) (realMatrix φ *ᵥ u) = q * 𝐐[H, y] u u := by
  have t : twistMatrix D.L (realMatrix φ *ᵥ y + z) * realMatrix φ = realMatrix φ * twistMatrix H.L y :=
    intertwines_add intertwines_one2 (intertwines_smul _ (intertwines_sq (by rw [ad_add, Matrix.add_mul, real_ad_intertwine a, c, add_zero])))
  have k' : (realMatrix φ)ᵀ * killingMatrix2 D.L ℝ * realMatrix φ = (q : ℝ) • killingMatrix2 H.L ℝ := by
    rw [← ModularFunctionBounds.SameWeightHeightLe.realMatrix_killingMatrix, ← ModularFunctionBounds.SameWeightHeightLe.realMatrix_killingMatrix, show (realMatrix φ)ᵀ = realMatrix φᵀ from rfl, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, k, ModularFunctionBounds.SameWeightHeightLe.cast_smul6]
  show -((realMatrix φ *ᵥ u) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ twistMatrix D.L _ *ᵥ realMatrix φ *ᵥ u) = q * -(u ⬝ᵥ killingMatrix2 H.L ℝ *ᵥ twistMatrix H.L y *ᵥ u)
  rw [intertwines_mulVec t, ← vecMul_transpose _ u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, k', smul_mulVec, dotProduct_smul,
    smul_eq_mul, mul_neg]

theorem exists_int_lift_of_reduction {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (gatherAt : AdaptedPolynomialBasis F) : CongruenceLiftFixingCentralizer (hxPolar F) := fun H D φ z M R hRowJet hDBound hPhi lv sq az hm hRangeBound3 m0 => by
  obtain ⟨q, hq2⟩ := killing_form_pullback_proportional H D φ hPhi hm
  have hq := fun i j => K.EqualityExpansion.algebraic_height_properties R _ (K.EqualityExpansion.height_bound_map (Rat.castHom ℂ) (sq i j))
  choose k hk using fun i j => Nat.dvd_factorial (φ i j).den_pos ((hq i j).2.2.2.2.2.2 (φ i j) rfl).1
  obtain ⟨A, hA, hABound⟩ : ∃ A : Matrix (Fin D.n) (Fin H.n) ℤ, (∀ i j, (A i j : ℚ) = R.factorial * φ i j) ∧
      ∀ i j, |A i j| ≤ (R.factorial * R : ℕ) := ⟨of fun i j => k i j * (φ i j).num, fun i j => by
    rw [of_apply, hk i j]; push_cast; rw [← Rat.den_mul_eq_num]; ring, fun i j => by
    rw [of_apply, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ (hk i j).symm)))
      ((hq i j).2.2.2.2.2.2 (φ i j) rfl).2 (abs_nonneg _) (Nat.cast_nonneg _)⟩
  have d0 : (R.factorial : ℚ) ≠ 0 := by positivity
  have hAMapQ : A.map (Int.castRingHom ℚ) = (R.factorial : ℚ) • φ := Matrix.ext hA
  have hAMapR : A.map (Int.cast : ℤ → ℝ) = (R.factorial : ℝ) • realMatrix φ := Matrix.ext fun i j => by
    show ((A i j : ℤ) : ℝ) = R.factorial * (φ i j : ℝ)
    exact_mod_cast hA i j
  obtain ⟨a, haNe, a1, a2⟩ := tensor2 (M := R * (R * (R.factorial * R))) (Set.range fun (p : Fin D.n × Fin H.n) i => (D.L.c i * A) p.1 p.2) (by
    rintro _ ⟨p, rfl⟩ i
    show |∑ l, D.L.c i p.1 l * A l p.2| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R : ℤ) * (R.factorial * R : ℕ)) fun l _ =>
      (abs_mul _ _).trans_le (mul_le_mul (hDBound.2.1.2 ..) (hABound ..) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ hDBound.2.1.1) hDBound.2.1.1
  have e : ∀ (t : Vec2 D.n ℚ) (p : Fin D.n × Fin H.n), ∑ i, ((D.L.c i * A) p.1 p.2 : ℤ) * t i = R.factorial * (ad D.L ℚ t * φ) p.1 p.2 :=
    fun t p => by
      rw [ad, Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, hA, Matrix.map_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
  simp only [Set.forall_mem_range, e, mul_eq_zero_iff_left d0] at a1 a2
  replace a1 : ∀ j, ad D.L ℝ (frameZeroSet (a j)) * realMatrix φ = 0 := fun j => by
    rw [frameZeroSet, ad_rat_cast_real, ← ratMatrixToReal_mul]
    exact Matrix.ext fun i l => (congrArg Rat.cast (a1 j (i, l))).trans Rat.cast_zero
  replace hq := fun i j => (hq i j).1
  clear hk k e hA sq hPhi
  have n1 : R + 1 ≤ F R := (PureShimuraBounds2.N.ground_le_iterated_scale (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have hFactLe : R.factorial * R ≤ F R := (PureShimuraBounds2.N.ground_le_iterated_scale (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have hPowLe : (2 * (R * (R * (R * (R.factorial * R)))) + 1) ^ 2 ^ R ≤ F R := (PureShimuraBounds2.N.ground_le_iterated_scale (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have hIterLe : (2 * F R ^ (1 + ((23 + 1) * F R + (23 + 1) + 2) + 1) + 1) ^ ((R + R + R) * R) ≤ hxPolar F R :=
    have := PureShimuraBounds2.N.sc_of_ground_relation g; PureShimuraBounds2.N.ground_le_iterated_scale (F := F) (k := 99) (R := R) _
  have gatherAt := (gatherAt D R hDBound).1
  generalize F R = b at n1 hFactLe hPowLe hIterLe gatherAt
  have hRLarge : 65536 ≤ R := hDBound.1
  have hDAux := hDBound.2.1.1
  have hRowAux := hRowJet.2.1.1
  have t : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have r1 : (R : ℝ) + 1 ≤ b ^ 1 := by rw [pow_one]; exact_mod_cast n1
  have al : ∀ {n} {y : Vec2 n ℝ}, hasBoundedCoords ℝ R y → HasCoordinatePowerBound b 1 y := fun {n y} h i =>
    ((Complex.norm_real (y i)).ge.trans (K.EqualityExpansion.algebraic_height_properties R _ (K.EqualityExpansion.height_bound_map Complex.ofRealHom (h (i, ())))).1).trans r1
  have hQuadBound : ∀ {v : Vec2 D.n ℤ} {c : ℕ}, c ≤ b → (∀ i, |v i| ≤ c) → 𝐐[D, realMatrix φ *ᵥ H.y₀ + z] (frameZeroSet v) (frameZeroSet v) ≤ b ^ (23 + 1) := fun l h =>
    hDegBound7 (by exact_mod_cast (by omega : D.n ≤ b)) t (fun i j k => le_trans (by exact_mod_cast (hDBound.2.1.2 i j k).trans (lt_add_one _).le) r1)
      (fun i => (abs_add_le _ _).trans (add_bound (i := 3) t (det_eq_sum_vandermonde_div (i := 1) (j := 1) (by exact_mod_cast (by omega : H.n ≤ b)) (u := realMatrix φ i)
        (fun j => ((Complex.norm_ratCast (φ i j)).ge.trans (hq i j)).trans r1) (al hRowJet.2.2)) ((al az i).trans (pow_le_pow_of_le6 t (by norm_num)))))
      fun i => by rw [castIntVec_apply, pow_one]; exact_mod_cast (h i).trans (Nat.cast_le.2 l)
  let v : IntGL H.n → Fin H.n ⊕ Fin D.n → Vec2 D.n ℤ := fun γ => Sum.elim (fun j => A *ᵥ γ.1 *ᵥ Pi.single j 1) a
  have hCastMul : ∀ (γ : IntGL H.n) u, frameZeroSet (A *ᵥ γ.1 *ᵥ u) = realMatrix φ *ᵥ hgZero2 ℝ γ *ᵥ ((R.factorial : ℝ) • frameZeroSet u) := fun γ u => by
    rw [castVec_mulVec2, castVec_mulVec2, hAMapR, smul_mulVec, mulVec_smul, mulVec_smul]
  have key : ∀ γ : H.level2 3, ∃ δ ∈ D.level2 3, ∀ s, HasCoordinatePowerBound b (1 + ((23 + 1) * b + (23 + 1) + 2) + 1) (frameZeroSet (δ.1 *ᵥ v γ s)) := fun γ => by
    have hGamma := congruence_has_family_property γ.2
    obtain ⟨w, -, hw, -⟩ := PureShimura2.SubdataAndModularForms.A.exists_nonzero_coeff EntrywiseAnalyticAt.P.base_point_mem_domain (hGamma.2 _ EntrywiseAnalyticAt.P.base_point_mem_domain)
    have G := exp_ad_preserves_domain D (realMatrix φ *ᵥ w)
    have x1 : realMatrix φ *ᵥ hgZero2 ℝ γ.1 *ᵥ H.y₀ + z = exp (ad D.L ℝ (realMatrix φ *ᵥ w)) *ᵥ (realMatrix φ *ᵥ H.y₀ + z) := by
      rw [mulVec_add, smul_up_eq_self hRangeBound3, intertwines_mulVec (show exp (ad D.L ℝ (realMatrix φ *ᵥ w)) * realMatrix φ = realMatrix φ * exp (ad H.L ℝ w) from
        exp_mem_subalgebra (intertwinerSubalgebra (realMatrix φ)) (real_ad_intertwine hm w)), hw]
    refine exists_congruence_transform_bounded_coords (x := realMatrix φ *ᵥ hgZero2 ℝ γ.1 *ᵥ H.y₀ + z) gatherAt (by omega) t _ (x1 ▸ G.2 _ m0) (fun s => ?_) (add_mem ?_ ?_)
    · rcases s with j | j
      · have := hQuadBound (v := A *ᵥ (1 : IntGL H.n).1 *ᵥ Pi.single j 1) hFactLe fun i => by
          rw [Units.val_one, one_mulVec, mulVec_single_one]; exact hABound i j
        rw [hCastMul, cast_integral_matrix_one, one_mulVec, form_pullback_eq hm hRangeBound3 hq2, ← hodge_form_aut_invariant hGamma.1, ← form_pullback_eq hm hRangeBound3 hq2, ← hCastMul] at this
        exact this
      · have := hQuadBound hPowLe (haNe j)
        rw [← hodge_form_aut_invariant G.1, ← x1, smul_up_eq_self (a1 j)] at this
        exact this
    · rw [show H.y₀ = ∑ j, (H.y₀ j / R.factorial) • ((R.factorial : ℝ) • frameZeroSet (Pi.single j 1)) from funext fun i => by
        simp [Finset.sum_apply, Pi.single_apply, R.factorial_ne_zero], mulVec_sum, mulVec_sum]
      exact sum_mem fun j _ => by
        rw [mulVec_smul (hgZero2 ℝ γ.1), mulVec_smul (realMatrix φ), ← hCastMul]; exact smul_mem _ _ (subset_span ⟨.inl j, rfl⟩)
    refine (realSpan_le_iff (U := PureShimura2.N.NilpotentOrbitDegeneration.hbStep (span ℝ (Set.range fun s => frameZeroSet (v γ s))))).2 (fun _ => id) (mem_real_span_iff_rho_add_central.2 fun f => ?_)
    obtain ⟨c, hc⟩ := a2 (f ∘ z) fun p => by
      have := congrFun (functional_comp_ad_mulVec (L := D.L) f z (φ *ᵥ Pi.single p.2 1)) p.1
      rw [← realMatrix_mulVec_cast, mulVec_mulVec, hRangeBound3, zero_mulVec, mulVec_mulVec, mulVec_single_one] at this
      exact this.symm.trans (map_zero f)
    rw [hc]
    exact sum_mem fun j _ => smul_mem _ _ (show frameZeroSet (a j) ∈ span ℝ (Set.range fun s => frameZeroSet (v γ s)) from subset_span ⟨.inr j, rfl⟩)
  choose δ d1 d2 using key
  let Γ : Subgroup (IntGL H.n) :=
    { carrier := {γ ∈ H.level2 3 | ∃ γ' ∈ D.level2 M, castMap2 γ' * φ = φ * castMap2 γ ∧ ∀ t, ad D.L ℚ t * φ = 0 → castMap2 γ' *ᵥ t = t}
      mul_mem' := fun ⟨m, _, a, e, f⟩ ⟨m', _, a', e', f'⟩ => ⟨mul_mem m m', _, mul_mem a a', ModularFunctionBounds.SameWeightHeightLe.mul_intertwine2 e e', fun t c =>
        (congrArg (· *ᵥ t) (cast_integral_matrix_mul _ _)).trans ((mulVec_mulVec ..).symm.trans ((congrArg _ (f' t c)).trans (f t c)))⟩
      one_mem' := ⟨one_mem _, 1, one_mem _, by simp [castMap2], fun t _ => by simp [castMap2]⟩
      inv_mem' := fun ⟨m, γ', a, e, f⟩ => ⟨inv_mem m, _, inv_mem a, ModularFunctionBounds.SameWeightHeightLe.inv_intertwine e, fun t c => (congrArg _ (f t c).symm).trans
        ((mulVec_mulVec ..).trans ((congrArg (· *ᵥ t) (cast_integral_matrix_inv_products γ').2).trans (one_mulVec t)))⟩ }
  obtain ⟨hOneLeITwo, hAlphaLePowITwo⟩ := PureShimura2.SubdataAndModularForms.R.stepIndex Γ (H.level2 3) (b ^ (1 + ((23 + 1) * b + (23 + 1) + 2) + 1))
    (fun γ (p : ((Fin H.n ⊕ Fin D.n) ⊕ Fin D.n) × Fin D.n) => p.1.elim (fun s => (δ γ).1 *ᵥ v γ s) (fun i j => (δ γ).1 i j % M) p.2) (by
      rintro γ ⟨s | i, j⟩
      · rw [Nat.cast_pow]; exact (congrArg abs (castIntVec_apply _ j)).ge.trans (d2 γ s j)
      have M0 : (0 : ℤ) < M := Nat.cast_pos.2 lv.1
      have := (abs_of_nonneg (Int.emod_nonneg ((δ γ).1 i j) M0.ne')).trans_le ((Int.emod_lt_of_pos _ M0).le.trans
        (Nat.cast_le.2 ((lv.2.2.trans (by omega : R ≤ b)).trans (Nat.le_self_pow (Nat.succ_ne_zero (1 + ((23 + 1) * b + (23 + 1) + 2))) b))))
      exact_mod_cast this) fun γ γ' h => by
      have h1 : ∀ s, ((δ γ)⁻¹ * δ γ').1 *ᵥ v γ' s = v γ s := fun s => by
        rw [Units.val_mul, ← mulVec_mulVec, ← show (δ γ).1 *ᵥ v γ s = (δ γ').1 *ᵥ v γ' s from funext fun j => congrFun h (.inl s, j),
          mulVec_mulVec, (δ γ).inv_mul, one_mulVec]
      refine ⟨mul_mem γ.2 (inv_mem γ'.2), (δ γ)⁻¹ * δ γ', ((canonical_heights_holds3 D M).1 _).2 ⟨(((canonical_heights_holds3 D 3).1 _).1
        (mul_mem (inv_mem (d1 γ)) (d1 γ'))).1, fun i j => ?_⟩, ?_, fun t c => ?_⟩
      · rw [Units.val_mul, ← (δ γ).inv_mul, ← mul_sub, Matrix.mul_apply]
        exact Finset.dvd_sum fun l _ => (Int.ModEq.dvd (show (δ γ).1 l j % M = (δ γ').1 l j % M from congrFun h (.inr l, j))).mul_left _
      · generalize (δ γ)⁻¹ * δ γ' = ε at h1
        have h2 : ε.1 * A * γ'.1.1 = A * γ.1.1 := ext_of_mulVec_single fun j => by
          rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact h1 (.inl j)
        have h3 : ε.1 * A = A * (γ.1 * γ'.1⁻¹).1 := by
          rw [Units.val_mul, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, γ'.1.mul_inv, Matrix.mul_one]
        have : (ε.1 * A).map (Int.castRingHom ℚ) = (A * (γ.1 * γ'.1⁻¹).1).map (Int.castRingHom ℚ) := by rw [h3]
        rw [Matrix.map_mul, Matrix.map_mul, hAMapQ, Matrix.mul_smul, Matrix.smul_mul] at this
        exact smul_right_injective _ d0 this
      obtain ⟨c, rfl⟩ := a2 t fun p => by rw [c]; rfl
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => (mulVec_smul ..).trans (congrArg _ (funext fun i => ?_))
      exact ((Int.castRingHom ℚ).map_mulVec _ (a j) i).symm.trans (congrArg Int.cast (congrFun (h1 (.inr j)) i))
  refine ⟨Γ, ⟨fun _ m => m.1, hOneLeITwo, hAlphaLePowITwo.trans (le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_) hIterLe)⟩, fun _ m => m.2⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul (by omega) hDAux

end PureShimuraBounds2.ThetaCoordinateBounds.MatrixSubspaceSizeProperties
