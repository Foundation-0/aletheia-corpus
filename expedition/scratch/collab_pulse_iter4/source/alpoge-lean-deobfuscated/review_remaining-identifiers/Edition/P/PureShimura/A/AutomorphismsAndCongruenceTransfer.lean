/- Reading edition
Shows that each automorphism yields a self-embedding with zero offset and unit scale. Also
treats integral algebraic smallness, unit eigenvalue norms, level-three congruence
elements and factorial-power transfer of scaled periods.
-/

import P.PureShimura.E.EquivariantLiftsOfAutomorphisms
import P.PureShimura.H.HeightBoundedAlgebraicElements
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.logDisc
open Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A
open W (FrameworkConditions)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram tensor2 ProjectiveThetaImageInvariance domainActionMatrix)
open EntrywiseAnalyticAt.P (liftToGenericFiber E base_point_mem_domain)
open N (isAutomorphismMatrix movesTo)
open Z.Lattice5 (map_ofReal movesTo_map_ofReal familySize_mul exists_inverse_pair_moving_base realAut_of_intAut map_ofReal_mul_eq_one2)
open scoped ComplexOrder

theorem small {β : ℂ} (i : IsIntegral ℤ β) (h : ∀ σ : ℂ ≃+* ℂ, ‖σ β‖ < 1) : β = 0 := by
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have r : ∀ b, b ∈ ((minpoly ℤ β).map (algebraMap ℤ ℂ)).roots ↔ Polynomial.aeval b (minpoly ℤ β) = 0 := fun b => by
    rw [Polynomial.mem_roots m.ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  obtain ⟨t, e⟩ := Multiset.exists_cons_of_mem ((r β).2 (minpoly.aeval ℤ β))
  have k := congrArg norm ((IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic m)
  have l : ‖t.prod‖ ≤ 1 := Multiset.prod_induction (‖·‖ ≤ 1) t (fun a b p q => (norm_mul a b).trans_le (mul_le_one₀ p (norm_nonneg _) q))
    norm_one.le fun b hb => by
      obtain ⟨s, rfl⟩ := PureShimura2.H.HeightBoundedAlgebraics.exists_ringEquiv_of_minpoly_root i ((r b).1 (e ▸ Multiset.mem_cons_of_mem hb))
      simpa using (h s.symm).le
  rw [e, Multiset.prod_cons, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Polynomial.coeff_map, eq_intCast,
    norm_intCast] at k
  have z : (minpoly ℤ β).coeff 0 = 0 := Int.abs_lt_one_iff.1 (by
    exact_mod_cast k.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) l).trans_lt (h (.refl ℂ))))
  obtain ⟨s, e⟩ := PureShimura2.H.HeightBoundedAlgebraics.exists_ringEquiv_of_minpoly_root i (b := 0) (by rw [← Polynomial.coeff_zero_eq_aeval_zero', z, map_zero])
  rw [← e, map_zero]
theorem restrict_inv_invariant {n : ℕ} {P A A' : SquareMatrix n ℂ} (p : P * P = P) (a : P * A * P = A * P) (d : (liftToGenericFiber P A).det = 1) (e : A' * A = 1) :
    P * A' * P = A' * P := by
  have k : A' * P = P * (liftToGenericFiber P A)⁻¹ := by
    have := congrArg (A' * P * ·) (mul_nonsing_inv (liftToGenericFiber P A) (d ▸ isUnit_one))
    simp only [← mul_assoc, mul_one] at this
    rw [← this, mul_assoc A', liftToGenericFiber, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, p, a, mul_one, sub_self, add_zero, ← mul_assoc, e, one_mul]
  rw [mul_assoc, k, ← mul_assoc, p]
theorem proj {n : ℕ} (V : Submodule ℂ (Vec2 n ℂ)) : ∃ P : SquareMatrix n ℂ, (∀ v, P *ᵥ v = v ↔ v ∈ V) ∧
    ∀ T : SquareMatrix n ℂ, (∀ v ∈ V, T *ᵥ v ∈ V) → P * T * P = T * P := by
  obtain ⟨r, e⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have a : ∀ v, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v ∈ V := fun v => by rw [LinearMap.toMatrix'_mulVec]; exact (r v).2
  have b : ∀ v ∈ V, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v = v := fun v m => by
    rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun e ⟨v, m⟩)
  exact ⟨_, fun v => ⟨fun k => k ▸ a v, b v⟩, fun T t => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, b _ (t _ (a v))])⟩

variable {H D : Datum2} {z : Vec2 D.n ℝ} {q : ℝ} {x y : Vec2 H.n ℝ} {a b : ℕ} {c : SquareMatrix D.n ℝ} {g' : SquareMatrix H.n ℝ} {γ : IntGL D.n}
theorem self_embedding_of_automorphism (r : hasFamilySizeWithAdvice D c) : IsEquivariantEmbedding2 D D c 0 1 := ⟨fun x => (r.1.2 x).symm, by rw [ad_zero, zero_mul], fun y m => by simpa using r.2 y m,
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det c).2 r.1.1), by rw [one_smul, (isIntertwiner_of_aut r).killingMatrix2]⟩
theorem scaleParameter (r : hasFamilySizeWithAdvice D c) (f : c *ᵥ D.y₀ = D.y₀) {μ : ℂ} {v : Vec2 D.n ℂ} (v0 : v ≠ 0) (e : c.map ofReal *ᵥ v = μ • v) : ‖μ‖ = 1 := by
  have p := (pos_coeff (show (D.twistedKillingForm D.y₀).PosDef from D.mem.2)).dotProduct_mulVec_pos v0
  have k : cᵀ * D.twistedKillingForm D.y₀ * c = D.twistedKillingForm D.y₀ := by
    have := EntrywiseAnalyticAt.P.twisted_killing_transpose_conj r.1 D.y₀
    rw [f] at this
    rw [this, ← mul_assoc, ← transpose_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ r.1.1, nonsing_inv_mul _ r.1.1, transpose_one,
      one_mul, ← this]
  have t : star (μ • v) ⬝ᵥ (D.twistedKillingForm D.y₀).map ofReal *ᵥ μ • v = star v ⬝ᵥ (D.twistedKillingForm D.y₀).map ofReal *ᵥ v := by
    rw [← e, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show (c.map ofReal)ᴴ = cᵀ.map ofReal from
      Matrix.ext fun _ _ => conj_ofReal _, ← complexMatrix_mul, ← complexMatrix_mul, k]
  rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul, smul_eq_mul, mul_eq_right₀ p.ne'] at t
  have := congrArg norm t
  rw [norm_mul, norm_star, norm_one] at this
  nlinarith [norm_nonneg μ]
theorem exists_eq_one_add_three_smul (m : γ ∈ D.level2 3) : ∃ B : SquareMatrix D.n ℤ, γ.1 = 1 + (3 : ℤ) • B := by
  choose B e using (((canonical_heights_holds3 D 3).1 γ).1 m).2
  exact ⟨of B, eq_add_of_sub_eq' (Matrix.ext fun i j => (e i j).trans (by simp))⟩
theorem exists_automorphy_factor3 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : IsEquivariantEmbedding2 H D φ z q) (cn : ProjectiveThetaImageInvariance) (k : ModelDimensionFormula) : ∃ u ∈ H.polynomialGrowthFunctions, (fun y => (u y)⁻¹) ∈ H.polynomialGrowthFunctions ∧
    ∀ x ∈ H.X, u x ≠ 0 ∧ ‖u x‖ ^ 2 * blockMinGram (EntrywiseAnalyticAt.P.channelSide (h.mem _ base_point_mem_domain)) (φ *ᵥ x + z) = blockMinGram D (φ *ᵥ x + z) ∧ ∀ g y, isAutomorphismMatrix D g →
      movesTo D g (φ *ᵥ x + z) (φ *ᵥ y + z) → u y * D.idx5 g (φ *ᵥ x + z) = (EntrywiseAnalyticAt.P.channelSide (h.mem _ base_point_mem_domain)).idx5 g (φ *ᵥ x + z) * u x := by
  obtain ⟨G, G', r, r', e, f⟩ := exists_inverse_pair_moving_base (h.mem _ base_point_mem_domain)
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ (φ *ᵥ H.y₀ + z) := by rw [← f, i.symm.mulVec_mulVec_cancel2]
  have j : ∀ M x, (EntrywiseAnalyticAt.P.channelSide (h.mem _ base_point_mem_domain)).idx5 M x = D.idx5 (i.powAct M) (G' *ᵥ x) := fun M x =>
    (i.idx5 (m := EntrywiseAnalyticAt.P.point2 (h.mem _ base_point_mem_domain)) (m' := D.mem) f' M x).symm
  have j' : ∀ x, tensor2 D (G' *ᵥ x) = i.powAct (tensor2 (EntrywiseAnalyticAt.P.channelSide (h.mem _ base_point_mem_domain)) x) := i.tensor2 (m := EntrywiseAnalyticAt.P.point2 (h.mem _ base_point_mem_domain)) (m' := D.mem) f'
  have o : ∀ x ∈ D.X, ∀ M, (EntrywiseAnalyticAt.P.channelSide (h.mem _ base_point_mem_domain)).idx5 M x * realScaledPeriod D G' x = D.idx5 (G'.map ofReal * M) x := fun x m M => by
    rw [j, ← point_map_mul_real r' m, i.conj_action_eq2, mul_assoc, map_ofReal_mul_eq_one2 e, mul_one]
  have hPeriodMulEqOne : ∀ x ∈ D.X, (EntrywiseAnalyticAt.P.channelSide (h.mem _ base_point_mem_domain)).idx5 (G.map ofReal) x * realScaledPeriod D G' x = 1 := fun x m => by
    rw [o x m, i.map_ofReal_mul_inv_eq_one, EntrywiseAnalyticAt.P.matrixPointMap_one cn m]
  refine ⟨fun y => realScaledPeriod D G' (φ *ᵥ y + z), h.polynomialGrowthFunctions k (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn (G'.map ofReal)), EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn
    (h.channelSide.polynomialGrowthFunctions k (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth (D := EntrywiseAnalyticAt.P.channelSide (h.mem _ base_point_mem_domain)) cn (G.map ofReal)))
    fun y m => inv_eq_of_mul_eq_one_left (hPeriodMulEqOne _ (h.mem y m)), fun x m => ⟨right_ne_zero_of_mul_eq_one (hPeriodMulEqOne _ (h.mem x m)), ?_,
      fun g y p t => ?_⟩⟩
  · rw [← norm_sq_scaledPeriod_mul_gram r' (h.mem x m), EntrywiseAnalyticAt.blockMinGram, EntrywiseAnalyticAt.blockMinGram, j, j']
  · rw [o _ (h.mem x m), ((cn D).1 _ p _ (h.mem x m) _ t).2.1]
    rfl
theorem tailWittPolynomial {φ : Matrix (Fin D.n) (Fin H.n) ℚ} (h : IsEquivariantEmbedding2 H D (realMatrix φ) z q) (cn : ProjectiveThetaImageInvariance) (bs : D.y₀ = realMatrix φ *ᵥ H.y₀ + z) (exists_fourth_roots : b * q = a)
    (m : γ ∈ D.level2 3) (m' : g' ∈ FrameworkConditions H) (i : hgZero2 ℝ γ * realMatrix φ = realMatrix φ * g' ∧ hgZero2 ℝ γ *ᵥ z = z) {n : ℕ} (l : D.n ≤ n) (hy : y ∈ H.X) :
    realScaledPeriod D (hgZero2 ℝ γ) (realMatrix φ *ᵥ y + z) ^ (b * n.factorial) = realScaledPeriod H g' y ^ (a * n.factorial) := by
  classical
  obtain ⟨g, L⟩ := h.lift cn bs exists_fourth_roots m'
  obtain ⟨B, hB⟩ := exists_eq_one_add_three_smul m
  have u := L.hZero5.1.1.1
  have r := familySize_mul (realAut_of_intAut (((canonical_heights_holds3 D 3).1 γ).1 m).1) (EntrywiseAnalyticAt.P.inv_of_admissible L.hZero5.1)
  have c1 : hgZero2 ℝ γ * g⁻¹ * realMatrix φ = realMatrix φ * (1 : SquareMatrix H.n ℝ) ∧ (hgZero2 ℝ γ * g⁻¹) *ᵥ z = z := ⟨mul_nonsing_inv g' L.hZero5.2.1.1 ▸
    mul_intertwine3 i.1 (inv_intertwine2 L.intertwines.1 u L.hZero5.2.1.1), by rw [← L.intertwines.2, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ u, i.2, L.intertwines.2]⟩
  have c0 := nonsing_inv_mul_cancel_right g (hgZero2 ℝ γ) u
  have hCastMulInvMap := complexMatrix_mul (hgZero2 ℝ γ) g⁻¹
  generalize hgZero2 ℝ γ * g⁻¹ = c at r c1 c0 hCastMulInvMap
  have c2 : c *ᵥ D.y₀ = D.y₀ := by rw [bs, mulVec_affine_eq c1, one_mulVec]
  have hCFixesImage : ∀ Z, c.map ofReal *ᵥ (realMatrix φ).map ofReal *ᵥ Z = (realMatrix φ).map ofReal *ᵥ Z := fun Z => by
    rw [mulVec_mulVec, ← complexMatrix_mul, c1.1, Matrix.mul_one]
  have hMapCMulG := (congrArg (Matrix.map · ofReal) c0).symm.trans (complexMatrix_mul c g)
  generalize hG : (hgZero2 ℝ γ).map ofReal = G at hMapCMulG hCastMulInvMap
  have hGModThree : G = 1 + (3 : ℂ) • B.map (Int.castRingHom ℂ) := hG ▸ Matrix.ext fun i j => by simp [hgZero2, hB, one_apply, apply_ite, -zsmul_eq_mul]
  have d1 : ∀ P, IsAdInvariantProjection D ((realMatrix φ).map ofReal) P → P * G * P = G * P → ‖(liftToGenericFiber P G).det‖ = 1 := fun P p s => by
    have t := restrict_inv_invariant p.1 (L.st P p).1 (L.st P p).2 (map_ofReal_mul_eq_one2 (nonsing_inv_mul g u))
    rw [hMapCMulG, det_restrict_mul p.1 (L.st P p).1, (L.st P p).2, mul_one, ← mem_sphere_zero_iff_norm]
    exact det_restrict_mem_of_eigenvalues (Submonoid.unitSphere ℂ) p.1 (by rw [hCastMulInvMap, mul_assoc, mul_assoc, ← t]; simp only [← mul_assoc, s])
      fun μ v v0 e => mem_sphere_zero_iff_norm.2 (scaleParameter r c2 v0 e)
  have d2 : ∀ P, IsAdInvariantProjection D ((realMatrix φ).map ofReal) P → P * G * P = G * P → (liftToGenericFiber P G).det = 1 := fun P p s => by
    obtain ⟨β, i, e⟩ := det_restrict_mem_of_eigenvalues
      { carrier := {μ | ∃ β, IsIntegral ℤ β ∧ μ = 1 + 3 * β}
        one_mem' := ⟨0, isIntegral_zero, by ring⟩
        mul_mem' := fun ⟨β, i, e⟩ ⟨β', i', e'⟩ => ⟨_, (i.add i').add ((i.mul i').nsmul 3), by rw [e, e']; ring⟩ } p.1 s
      fun μ v v0 e => ⟨(μ - 1) / 3, ⟨_, B.charpoly_monic, by
        have := exists_root_of_pow_eq.2 ⟨v, v0, show B.map (Int.castRingHom ℂ) *ᵥ v = ((μ - 1) / 3) • v by
          rw [hGModThree, add_mulVec, one_mulVec, smul_mulVec] at e
          linear_combination (norm := module) (3⁻¹ : ℂ) • e⟩
        rw [charpoly_map] at this
        exact (Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots this)⟩, by ring⟩
    rw [e, small i fun σ => ?_, mul_zero, add_zero]
    have s1 : σ.mapMatrix G = G := hG ▸ Matrix.ext fun i j => by simp [hgZero2]
    have := d1 (σ.mapMatrix P) ⟨by rw [← map_mul, p.1], fun Z => by
      have t : σ.mapMatrix (ad D.L ℂ ((realMatrix φ).map ofReal *ᵥ (σ.symm ∘ Z))) = ad D.L ℂ ((realMatrix φ).map ofReal *ᵥ Z) :=
        Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, mulVec, dotProduct, realMatrix]
      rw [← t, ← map_mul, ← map_mul, p.2, map_mul]⟩ (by rw [← s1, ← map_mul, ← map_mul, s, map_mul])
    rw [← s1, liftToGenericFiber, ← map_one σ.mapMatrix, ← map_mul, ← map_mul, ← map_sub, ← map_add, ← RingEquiv.map_det, ← liftToGenericFiber, e, map_add, map_one,
      map_mul, map_ofNat] at this
    have t := norm_sub_le (1 + 3 * σ β) 1
    rw [this, add_sub_cancel_left, norm_mul, norm_one, Complex.norm_ofNat] at t
    linarith
  have d3 : (liftToGenericFiber (D.bracket2 D.y₀) (c.map ofReal)).det ^ n.factorial = 1 :=
    det_restrict_mem_of_eigenvalues (MonoidHom.mker (powMonoidHom n.factorial)) (EntrywiseAnalyticAt.P.digitCombo_idempotent base_point_mem_domain) (by
      have := (self_embedding_of_automorphism r).bracket2 D.y₀
      rw [add_zero, c2] at this
      rw [this, mul_assoc, EntrywiseAnalyticAt.P.digitCombo_idempotent base_point_mem_domain]) fun μ v v0 e => by
      obtain ⟨P, p1, p2⟩ := proj (LinearMap.eqLocus (c.map ofReal).mulVecLin (μ • LinearMap.id))
      replace p2 : ∀ T, T * c.map ofReal = c.map ofReal * T → P * T * P = T * P := fun T t => p2 T fun w (k : _ = μ • w) =>
        show c.map ofReal *ᵥ T *ᵥ w = μ • T *ᵥ w by rw [← intertwines_mulVec t, ← mulVec_smul, ← k]; rfl
      have p : IsAdInvariantProjection D ((realMatrix φ).map ofReal) P := ⟨by simpa using p2 1, fun Z => p2 _ (by rw [← ((self_embedding_of_automorphism r).ad_complexified_intertwines _).1, hCFixesImage])⟩
      have s := p2 _ rfl
      have t := d2 P p (by rw [hMapCMulG, mul_assoc, mul_assoc, ← (L.st P p).1]; simp only [← mul_assoc, s])
      rw [hMapCMulG, det_restrict_mul p.1 (L.st P p).1, (L.st P p).2, mul_one, det_eq_prod_roots_charpoly, Multiset.prod_eq_pow_single μ
        fun ν d k => (root_of_restricted_charpoly_cases p.1 s k).resolve_right fun ⟨w, hWNeZero, hWMem, hSmulEq⟩ => d (smul_left_injective ℂ hWNeZero (hSmulEq.symm.trans ((p1 w).1 hWMem)))] at t
      obtain ⟨k, hk⟩ := Nat.dvd_factorial (Multiset.count_pos.2 (exists_root_of_pow_eq.2 ⟨v, v0, show liftToGenericFiber P (c.map ofReal) *ᵥ v = μ • v by
        rw [liftToGenericFiber, s, add_mulVec, sub_mulVec, ← mulVec_mulVec, (p1 v).2 e, one_mulVec, sub_self, add_zero, e]⟩))
        ((Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans (by simpa using l)))
      exact show μ ^ _ = 1 by rw [hk, pow_mul, t, one_pow]
  have hAtY := L.hZero5.2.2 y hy
  rw [realScaledPeriod, hG, hMapCMulG, point_map_mul_real L.hZero5.1 (h.mem y hy), mul_pow, pow_mul (realScaledPeriod _ _ _), L.j y hy, ← pow_mul, mulVec_affine_eq L.intertwines, EntrywiseAnalyticAt.P.matrixPointMap_eq_det_lift,
    EntrywiseAnalyticAt.P.liftToGenericFiber_congr (N := c.map ofReal) (by
      have := (EntrywiseAnalyticAt.P.chart2 bounded_frobenius_prime_holds domain_automorphism_properties3 (h.mem _ hAtY)).2.2
      rw [E, congrArg D.co bs, h.co base_point_mem_domain hAtY] at this ⊢
      rw [← (self_embedding_of_automorphism r).e2, hCFixesImage, ← mul_assoc, this]), pow_mul', d3, one_pow, one_mul]
end PureShimura2.ModularFunctionBounds.logDisc
