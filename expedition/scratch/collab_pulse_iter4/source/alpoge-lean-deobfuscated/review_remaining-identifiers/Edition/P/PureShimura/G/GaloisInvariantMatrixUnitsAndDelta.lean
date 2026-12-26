/- Reading edition
Studies matrices over ℚ with separable minimal polynomial through their eigenvalues,
building interpolating polynomials and an integral submonoid, then combines automorphism
inputs to obtain a delta bound.
-/

import P.PureShimura.P.PadicKernelsAndSubgroupReduction
import P.PureShimura.G.GaloisEquivariantTwistBounds
import P.PureShimura.P.PowerVanishingDescentViaValuation
import P.PureShimura.L.LevelStructuresAndMinimalPolynomialRoots

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction16
open Matrix Polynomial
open L (harm)
open Transfer4 (logT queryKey Lower2)
open hasTranslationInvariantSize (minpolyRootSet roots_finite2)
variable {p n : ℕ} {δ : SquareMatrix n ℚ}
theorem rat_integral_is_int {a : ℚ} (h : IsIntegral ℤ (a : ℂ)) : ∃ k : ℤ, (k : ℚ) = a :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (B := ℂ)).1 h)
theorem smul_up_eq_self (a : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ a = a) (i : IsIntegral ℤ a) : ∃ k : ℤ, a = k := by
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 (hasTranslationInvariantSize.mem_of_fixed_by_stabilizer ⊥ fun σ _ => h σ)
  obtain ⟨k, rfl⟩ := rat_integral_is_int i
  exact ⟨k, map_intCast _ _⟩
theorem aeval_map_cast (P : ℚ[X]) : aeval (normProduct.ratMatrixToComplex δ) (P.map (algebraMap ℚ ℂ)) = normProduct.ratMatrixToComplex (aeval δ P) :=
  (aeval_map_algebraMap _ _ _).trans (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ P)
abbrev firstRadius (δ : SquareMatrix n ℚ) := (roots_finite2 δ).toFinset
theorem rightMulAction2 {b : ℂ} : b ∈ firstRadius δ ↔ b ∈ minpolyRootSet δ := Set.Finite.mem_toFinset _
theorem exists_interpolating_polynomial {x : firstRadius δ → ℂ} (h : PureShimura2.Reduction16.Eqv x) : ∃ P : ℚ[X], ∀ b : firstRadius δ, aeval b.1 P = x b := by
  classical
  obtain ⟨P, k⟩ := hasTranslationInvariantSize.lagrangeInterpolant (minpoly ℚ δ) (fun a => if m : a ∈ firstRadius δ then x ⟨a, m⟩ else 0) fun σ a m => by
    rw [dif_pos (rightMulAction2.2 m), dif_pos (rightMulAction2.2 (hasTranslationInvariantSize.mem_rootSet_of_galois σ m))]; exact h σ _ _ rfl
  exact ⟨P, fun b => (k b (rightMulAction2.1 b.2)).trans (dif_pos b.2)⟩
theorem exists_injective_log_hom (h : hasTranslationInvariantSize.densityProperty 3 δ 1) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (l : firstRadius δ → V), Function.Injective l ∧
    ∀ a b d : firstRadius δ, d.1 = a * b → l d = l a + l b := by
  obtain ⟨v, o⟩ := hasTranslationInvariantSize.exists_padic_place Nat.prime_three
  have k := fun b : firstRadius δ => hasTranslationInvariantSize.TorsionExponents.valuation_sub_one_le_val_three v o h (rightMulAction2.1 b.2)
  haveI : IsMulTorsionFree (hasTranslationInvariantSize.TorsionExponents.Γ v) := ⟨fun m m0 x y e => div_eq_one.1 (Subtype.ext (hasTranslationInvariantSize.TorsionExponents.eq_one_of_pow_eq_one_of_reduction v m0 _ (x / y).2
    (congrArg Subtype.val ((div_pow x y m).trans (div_eq_one.2 e)))))⟩
  let u : firstRadius δ → Additive (hasTranslationInvariantSize.TorsionExponents.Γ v) := fun b => .ofMul ⟨.mk0 b fun e => by simpa [e] using hasTranslationInvariantSize.TorsionExponents.nu_eq_one_of_close_to_one v (k b), k b⟩
  exact ⟨_, _, inferInstance, fun b => DivisibleHull.coeAddMonoidHom _ (u b), fun a b e => Subtype.ext
    (congrArg (fun x => x.toMul.1.1) (DivisibleHull.coe_injective e)), fun a b d e =>
      (congrArg _ (show u d = u a + u b from congrArg Additive.ofMul (Subtype.ext (Units.ext e)))).trans (map_add _ _ _)⟩
def integralMatrixMonoid (δ : SquareMatrix n ℚ) : Submonoid (SquareMatrix n ℚ) := (⨅ b : firstRadius δ, (integralClosure ℤ ℂ).toSubmonoid.comap (aeval (R := ℚ) b.1)).map (aeval δ)
theorem smul_aeval_mem_of_integral {P : ℚ[X]} {F : ℕ} (h : ∀ b : firstRadius δ, IsIntegral ℤ (F * aeval b.1 P)) : (F : ℚ) • aeval δ P ∈ integralMatrixMonoid δ :=
  ⟨(F : ℚ) • P, Submonoid.mem_iInf.2 fun b => by
    rw [Submonoid.mem_comap, map_smul, Rat.smul_def, Rat.cast_natCast]; exact h b, map_smul _ _ _⟩
variable (s : (minpoly ℚ δ).Separable)
include s
theorem aeval_eq_zero_of_eval_roots (P : ℂ[X]) (h : ∀ b ∈ firstRadius δ, P.eval b = 0) : aeval (normProduct.ratMatrixToComplex δ) P = 0 :=
  aeval_eq_zero_of_dvd_aeval_eq_zero (hasTranslationInvariantSize.TorsionExponents.map_dvd_of_roots_vanish s fun b m => h b (rightMulAction2.2 m)) (by
    rw [aeval_map_cast, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero)
theorem scaleParameter {x : firstRadius δ → ℂ} (h : PureShimura2.Reduction16.Eqv x) (z : ∀ b, x b ≠ 0) {P : ℚ[X]} (k : ∀ b : firstRadius δ, aeval b.1 P = x b) :
    ∃ (u : (SquareMatrix n ℚ)ˣ) (P' : ℚ[X]), u.1 = aeval δ P ∧ u⁻¹.1 = aeval δ P' ∧ ∀ b : firstRadius δ, aeval b.1 P' = (x b)⁻¹ := by
  obtain ⟨P', k'⟩ := exists_interpolating_polynomial (x := fun b => (x b)⁻¹) fun σ a b e => by rw [map_inv₀, h σ a b e]
  have : aeval δ P * aeval δ P' = 1 := by
    rw [← map_mul, ← map_one (aeval (R := ℚ) δ), ← sub_eq_zero, ← map_sub]
    refine Matrix.map_injective Rat.cast_injective (((aeval_map_cast _).symm.trans (aeval_eq_zero_of_eval_roots s _ fun b m => ?_)).trans (Matrix.map_zero _ Rat.cast_zero).symm)
    rw [eval_map_algebraMap, map_sub, map_mul, k ⟨b, m⟩, k' ⟨b, m⟩, map_one, mul_inv_cancel₀ (z _), sub_self]
  exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, P', rfl, rfl, k'⟩
omit s
theorem small (n : ℕ) : ∃ c : ℕ, ∀ (p m B Q : ℕ) (δ : SquareMatrix n ℚ), (minpoly ℚ δ).Separable → hasTranslationInvariantSize.densityProperty 3 δ 1 → 0 < m → 0 < B → 2 ≤ Q →
    (∀ b ∈ firstRadius δ, ‖b‖ = 1 ∧ IsIntegral ℤ (m * b)) → (∀ (s : Finset ℕ) (x : ℕ → (SquareMatrix n ℚ)ˣ) (F : ℕ → ℕ),
      (∀ i ∈ s, (∃ P, hasTranslationInvariantSize.IsMultiplicativeOnRoots (minpolyRootSet δ) P ∧ (x i).1 = aeval δ P) ∧ (F i : ℚ) • (x i).1 ∈ integralMatrixMonoid δ ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ integralMatrixMonoid δ) → B < s.card →
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∀ q : PrimesAwayFromP p, ¬ q.1.1 ∣ F i * F j → densityProperty q 1 (toAdelicUnits p ((x i)⁻¹ * x j)).1) →
    ∃ F Δ : ℕ, 0 < F ∧ F.Coprime Q ∧ F ≤ (Q * B * m) ^ c ∧ 0 < Δ ∧ Δ ≤ (Q * B * m) ^ c ∧
      ∀ q : PrimesAwayFromP p, ¬ q.1.1 ∣ F → ∀ o ∈ integralMatrixMonoid δ, densityProperty q 1 ((Δ : HasBoundedProjectiveCoords p) • auxWidth p o) := by
  obtain ⟨c, weightedColumnBlocks⟩ := PureShimura2.Reduction16.weightedColumnBlocks smul_up_eq_self n
  refine ⟨((2 * c + 3) * c * 2 + 1) * (n * n + 1), fun p m B Q δ s finiteness_branch_of_auxiliary_results m0 hBound2 hTwoLeQ4 h cn => ?_⟩
  obtain ⟨V, _, _, l, l1, routing_lower_bound⟩ := exists_injective_log_hom finiteness_branch_of_auxiliary_results
  have hCardRootsLeN : (firstRadius δ).card ≤ n := (Set.ncard_eq_toFinset_card _ _).symm.trans_le ((ncard_rootSet_le _ _).trans
    ((natDegree_le_of_dvd δ.minpoly_dvd_charpoly δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))))
  have hR := fun (σ : ℂ ≃+* ℂ) b (m : b ∈ firstRadius δ) => rightMulAction2.2 (hasTranslationInvariantSize.mem_rootSet_of_galois σ (rightMulAction2.1 m))
  obtain ⟨θ, F, f⟩ := weightedColumnBlocks _ m V l hCardRootsLeN hR m0 h l1 routing_lower_bound
  have hTwoLe : ∀ i, 2 ≤ Q * (i + 1) := fun i => hTwoLeQ4.trans (Nat.le_mul_of_pos_right _ i.succ_pos)
  choose f1 f2 hCombined3 hConstraint hSpec12 hWeight4 hEncardLe using fun i => f _ (hTwoLe i)
  choose P hP using fun i => exists_interpolating_polynomial (hConstraint i)
  choose x P' x1 scaled_C_zero_add_beta_le_C_zero_aux hFactorBound8 using fun i => scaleParameter s (hConstraint i) (fun b => (hWeight4 i b).1) (hP i)
  let r := fun i j => ∃ b b', b ≠ b' ∧ θ (Q * (i + 1)) b * θ (Q * (j + 1)) b' = θ (Q * (i + 1)) b' * θ (Q * (j + 1)) b
  obtain ⟨i, hiMem, j, hjMem7, hProd5, k⟩ : ∃ i ∈ Finset.range (B * (2 * c + 1) + 1), ∃ j ∈ Finset.range (B * (2 * c + 1) + 1), ¬ r i j ∧
      ∀ q : PrimesAwayFromP p, ¬ q.1.1 ∣ F (Q * (i + 1)) * F (Q * (j + 1)) → densityProperty q 1 (toAdelicUnits p ((x i)⁻¹ * x j)).1 := by_contra fun no => by
    have d : ∀ j, {i | r i j}.encard ≤ c := fun j => (hEncardLe j).trans' (Set.encard_le_encard_of_injOn (f := fun i => Q * (i + 1))
      (fun i m => ⟨hTwoLe i, m⟩) fun _ _ _ _ e => Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (by omega) e))
    have := PureShimura2.Reduction16.card_le_of_bounded_degree_relation (Finset.range (B * (2 * c + 1) + 1)) r (B := B) (fun t hTMemRange l =>
      let ⟨i, a, j, b, c, d⟩ := cn t x _ (fun i _ => ⟨⟨_, fun a m => ⟨(hP i ⟨a, rightMulAction2.2 m⟩).trans_ne (hWeight4 i _).1, fun b m' m'' =>
        (hP i ⟨_, rightMulAction2.2 m''⟩).trans ((hSpec12 i ⟨a, rightMulAction2.2 m⟩ ⟨b, rightMulAction2.2 m'⟩ _ rfl).trans (by rw [← hP, ← hP]))⟩, x1 i⟩,
        x1 i ▸ smul_aeval_mem_of_integral fun b => ((hWeight4 i b).2 _ (.inl (hP i b))).1, scaled_C_zero_add_beta_le_C_zero_aux i ▸ smul_aeval_mem_of_integral fun b => ((hWeight4 i b).2 _ (.inr (hFactorBound8 i b))).1⟩) l
      ⟨i, a, j, b, c, by_contra fun hProd5 => no ⟨i, hTMemRange a, j, hTMemRange b, hProd5, d⟩⟩) fun j _ => ⟨(d j).trans' (Set.encard_le_encard fun _ m => m.2),
        (d j).trans' (Set.encard_le_encard fun _ ⟨_, b, b', a, e⟩ => ⟨b', b, a.symm, by rw [mul_comm, e, mul_comm]⟩)⟩
    rw [Finset.card_range] at this
    omega
  have hTwoLeQBM : 2 ≤ Q * B * m := hTwoLeQ4.trans ((Nat.le_mul_of_pos_right _ hBound2).trans (Nat.le_mul_of_pos_right _ m0))
  have hIndexedPowBound : ∀ i ∈ Finset.range (B * (2 * c + 1) + 1), (Q * (i + 1) * m) ^ c ≤ (Q * B * m) ^ ((2 * c + 3) * c) := fun i hiMem => by
    rw [pow_mul, pow_succ]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (Nat.lt_pow_self hTwoLeQBM).le)) _
    rw [show (2 * c + 2) * (Q * B * m) = Q * (B * (2 * c + 1) + B) * m by ring]
    have := Finset.mem_range.1 hiMem
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  generalize Q * B * m = Y at hTwoLeQBM hIndexedPowBound
  have hOneLeY : (1 : ℝ) ≤ Y := by exact_mod_cast one_le_two.trans hTwoLeQBM
  have e : ∀ b : firstRadius δ, ((((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ)).eval b.1 =
      F (Q * (i + 1)) * (θ (Q * (i + 1)) b)⁻¹ * (F (Q * (j + 1)) * θ (Q * (j + 1)) b) := fun b => by
    rw [eval_map_algebraMap, map_smul, map_mul, hFactorBound8, hP, Rat.smul_def, Rat.cast_natCast, Nat.cast_mul, mul_mul_mul_comm]
  obtain ⟨Δ, d0, d1, d2⟩ := PureShimura2.Reduction16.additional_joint_input_proof hR smul_up_eq_self (Z := Y ^ ((2 * c + 3) * c * 2)) (one_le_pow₀ hOneLeY) hCardRootsLeN (aeval_eq_zero_of_eval_roots s)
    (x := (((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ))
    (fun σ a b e => by simp only [eval_map_algebraMap]; rw [hasTranslationInvariantSize.map_aeval_eq_aeval, e]) (fun a b k => by_contra fun ne => hProd5 ⟨a, b, ne, by
      have k := (e a).symm.trans (k.trans (e b))
      have := (hWeight4 i a).1; have := (hWeight4 i b).1; have := Nat.cast_ne_zero (R := ℂ).2 (f1 i).ne'; have := Nat.cast_ne_zero (R := ℂ).2 (f1 j).ne'
      field_simp at k
      linear_combination -k⟩) fun b m => by
      obtain ⟨a1, a2⟩ := (hWeight4 i ⟨b, m⟩).2 _ (.inr rfl)
      obtain ⟨b1, hRightCondition⟩ := (hWeight4 j ⟨b, m⟩).2 _ (.inl rfl)
      rw [e ⟨b, m⟩, norm_mul, pow_mul, pow_two]
      exact ⟨a1.mul b1, mul_le_mul (a2.trans (by exact_mod_cast hIndexedPowBound i hiMem)) (hRightCondition.trans (by exact_mod_cast hIndexedPowBound j hjMem7)) (norm_nonneg _) (by positivity)⟩
  refine ⟨_, Δ, mul_pos (f1 i) (f1 j), (f2 i).coprime_mul_right_right.mul_left (f2 j).coprime_mul_right_right,
    (Nat.mul_le_mul ((hCombined3 i).trans (hIndexedPowBound i hiMem)) ((hCombined3 j).trans (hIndexedPowBound j hjMem7))).trans ((pow_add _ _ _).symm.trans_le
      (Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))), d0, ?_, ?_⟩
  · refine (show Δ ≤ (2 * Y ^ ((2 * c + 3) * c * 2)) ^ (n * n) by exact_mod_cast d1).trans ?_
    rw [pow_mul _ (_ + 1), pow_succ' Y]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hTwoLeQBM) _).trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))
  rintro q hq _ ⟨y, hy, rfl⟩
  obtain ⟨d, A, -, a, b⟩ := exists_int_matrix_of_local_bound {q} one_pos (α := ((x i)⁻¹ * x j).1) (by rintro _ rfl; rw [Nat.cast_one, norm_one]; exact k _ hq)
  rw [Nat.cast_one, one_smul, Units.val_mul, x1, scaled_C_zero_add_beta_le_C_zero_aux, ← map_mul] at b
  have := d2 d (y.map (algebraMap ℚ ℂ)) (fun u v => by
    have := congrArg (fun z : ℚ => (z : ℂ)) (congrFun₂ b u v)
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, queryKey, Matrix.map_apply, Rat.cast_intCast] at this
    rw [aeval_map_cast, map_smul, normProduct.ratMatrixToComplex, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, mul_left_comm, this, Rat.cast_natCast]
    exact (isIntegral_natCast _).mul (isIntegral_intCast _)) fun b m => eval_map_algebraMap y b ▸ Submonoid.mem_iInf.1 hy ⟨b, m⟩
  choose Z hDataZ using fun u v => rat_integral_is_int (a := Δ * ((d ^ (firstRadius δ).card : ℕ) * aeval δ y u v)) (by
    convert this u v using 1
    rw [aeval_map_cast, normProduct.ratMatrixToComplex, Matrix.map_apply]; push_cast; ring)
  exact scaled_bound_of_integral_multiple (fun k => a q rfl (q.1.2.dvd_of_dvd_pow k)) ⟨.of Z, Matrix.ext hDataZ⟩
theorem hExpFactor {η : SquareMatrix n (HasBoundedProjectiveCoords p)} {f : ℕ} (s : (minpoly ℚ δ).Separable) (finiteness_branch_of_auxiliary_results : hasTranslationInvariantSize.densityProperty 3 δ 1) (hAtZero3 : 0 < f) (h : Commute η (auxWidth p δ ^ f))
    {x : SquareMatrix n ℚ} (m : x ∈ Algebra.adjoin ℚ {δ}) : Commute η (auxWidth p x) := by
  have k : Commute η (auxWidth p δ) := Matrix.ext fun a b => funext fun q => by
    let Q : MvPolynomial (Fin n × Fin n) ℚ_[q.1.1] := ∑ k, (.C (η a k q) * .X (k, b) - .X (a, k) * .C (η k b q))
    have : ∀ y : SquareMatrix n ℚ, MvPolynomial.eval (fun i => (y i.1 i.2 : ℚ_[q.1.1])) Q = 0 ↔ (η * auxWidth p y) a b q = (auxWidth p y * η) a b q := fun y => by
      simp [Q, mul_apply, auxWidth, sub_eq_zero]
    exact (this _).1 (pow_one δ ▸ hasTranslationInvariantSize.TorsionExponents.hull2 n f δ _ Q hAtZero3 s finiteness_branch_of_auxiliary_results (fun j => (this _).2 (by
      rw [adelic_map_pow, pow_mul, (h.pow_right j).eq])) 1)
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ k
  | algebraMap r => exact (show auxWidth p (algebraMap _ _ r) = algebraMap _ _ (diagonalRatCastHom p r) from diagonal_map (map_zero (diagonalRatCastHom p))) ▸
      (Algebra.commutes _ _).symm
  | add x y _ _ a b => rw [adelic_map_eq_mapMatrix, map_add]; exact a.add_right b
  | mul x y _ _ a b => exact adelic_map_mul x y ▸ a.mul_right b
theorem deltaBound_of_inputs (natSmulCancels_of_components : forAllLargePrimeData fun e c => natSmulCancels e c) (red : AdaptedPolynomialBasis) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (aut : hasTranslationInvariantSize.FixingEndomorphismProperties) : DeltaBoundFromSubgroupCounting := fun r₀ c₁ hBound _ D C g₀ hG0 => by
  obtain ⟨c2, -, red⟩ := red D C g₀ hG0
  obtain ⟨finiteness_branch_of_auxiliary_results, -, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D C g₀ hG0
  obtain ⟨leftConst, -, natSmulCancels_of_components⟩ := natSmulCancels_of_components D C g₀ hG0
  obtain ⟨widthFactor, hWidthSpec⟩ := small D.n
  refine ⟨c2 + finiteness_branch_of_auxiliary_results + leftConst + 3 + c₁ + (1 + leftConst + c₁) * (widthFactor + (widthFactor + 1) * widthFactor), by omega, fun p hp e eg hc P b γ u E f x W 𝔱 δ₀ δ bs mk hCond hLast => ?_⟩
  have h3 : 3 < p := by omega
  replace inner_frame_apply_eq_matrix_sum := (inner_frame_apply_eq_matrix_sum p e eg (by omega)).2
  replace natSmulCancels_of_components := natSmulCancels_of_components p e eg (by omega)
  obtain ⟨hAtZero3, -, hδ, hScaleSpec, ⟨N, -, hDeltaAux⟩, ⟨-, -, A, -, dA, -⟩, deltaRoot, fr⟩ := hLast.frob
  have hAdmissible : ∀ M, 0 < M → M.Coprime p → logT p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.finiteness_branch_of_auxiliary_results h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.ultralimitFiltration hp.out (fun M => auxWidth p (queryKey (W (3 * M)).1)) fun M M' a b c => map_complexify_of_sameValueAt hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((hLast.action_entry_compatible _ (hAdmissible M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (hAdmissible M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.levelSet_three_of_mem_closure h3 fun M a b => ⟨_, (hLast.action_entry_compatible _ (hAdmissible M a b)).1, lw M a b⟩
  replace lw : ∀ M, logT p M → congruentModAwayFromP M (auxWidth p (queryKey (W M).1)) w := fun M l => congruentMod_iff_entry_bounds.2 fun q =>
    (congruentMod_iff_entry_bounds.1 (map_complexify_of_sameValueAt hp.out ((hLast.action_entry_compatible M l).2 _ (hAdmissible M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (congruentMod_iff_entry_bounds.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, hwSpec⟩ := (inner_frame_apply_eq_matrix_sum _ wK.1).1
  obtain ⟨γ, rfl⟩ := (inner_frame_apply_eq_matrix_sum _ bs.2.2.2.1.1).1.1
  have hwKAux := integral_of_mem_level_three wK
  have finiteness_branch_of_auxiliary_results : hasTranslationInvariantSize.densityProperty 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := hLast.one 0
    obtain ⟨-, -, hWfLeft, hWfRight, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z hDataZ using fun i j => dvd_sub (hWfLeft i j) (hWfRight 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (hDataZ i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [castIntMatrix_mul, ← mul_smul_comm]
    refine ((segmentProfile (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (queryKey V⁻¹.1 * ·) (show queryKey V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize queryKey V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [queryKey, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x hLast.tor.1.1 δ hδ.1 hDeltaAux.2.1 (translate_eq_self_of_fixes_span hLast.tor.1.2.2 hScaleSpec)
  have fr : w.1 * auxWidth p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := eq_of_congruent_all_levels hp.out h3 fun M l => congruentMod_iff_entry_bounds.2 fun q => by
    have i := scaled_bound_of_integral_multiple (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := congruentMod_iff_entry_bounds.1 (congruentMod_of_eqv hp.out (fr M l)) q
    rw [adelic_map_mul, castIntMatrix_mul, adelic_map_mul, int_matrix_cast_pow, adelic_map_pow, adelic_map_pow] at k
    rw [Nat.cast_one, one_smul, adelic_map_pow] at i
    have a := congruentMod_iff_entry_bounds.1 (lw M l) q
    exact ((a.symm.computable_nat_mul (entry_bound_sub_self (norm_nonneg _)) (norm_nonneg _) (denominator_one_iff_local_bounds.1 hwKAux q).1 i).trans k).trans (((congruentMod_iff_entry_bounds.1 (hCond M l.1 l.2.2) q).pow7
      (norm_nonneg _) (int_matrix_entries_norm_le_one _) hCond.int _).computable_nat_mul a (norm_nonneg _) ((int_matrix_entries_norm_le_one _).pow _) (denominator_one_iff_local_bounds.1 hwKAux q).1)
  have cm : ∀ y : (SquareMatrix D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ scaledOrbitSet e γ 1 η → Commute (w⁻¹ * η * w) (toAdelicUnits p y) := fun y m η c =>
    Units.ext (hExpFactor s finiteness_branch_of_auxiliary_results hAtZero3 (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have hOneMem : (1 : U D.n p).1 ∈ LinearGroup D p ∧ IntegralChangeOfBasis P (P.rightMulA (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.mem_gen_of_mem_closure K.one_mem6, (mulRight_one (P := P)).symm ▸ ((red p e eg (by omega)).1 P ok).1, .one_right _⟩
  have hPowMono : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, hPowMono (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ deltaRoot⟩, fun N₁ g lv hg dg hDegLe => (Set.encard_le_encard ?_).trans
    ((relfinrank_bounds_of_orbit_card natSmulCancels_of_components hwSpec hwKAux bs hOneMem (hwKAux.pow 0) hCond lw (· ∈ Algebra.adjoin ℚ {δ}) (fun y _ => cm y) lv hg (Commute.one_right _) dg hDegLe).trans
      (Nat.cast_le.2 (by rw [one_mul]; exact hPowMono (by omega))))⟩
  swap
  · exact fun _ ⟨s, a, d, b, c⟩ => ⟨s, d, b, a, c⟩
  have iR : ∀ b ∈ firstRadius δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (rightMulAction2.1 m), by
    have := hasTranslationInvariantSize.isIntegral_aeval_root (P := (p : ℚ) ^ c₁ • X) (rightMulAction2.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := hasTranslationInvariantSize.den s
  replace hWidthSpec := fun Q hTwoLeQ4 => hWidthSpec p _ ((1 * p) ^ leftConst) Q δ s finiteness_branch_of_auxiliary_results (pow_pos hp.out.pos c₁) (by positivity) hTwoLeQ4 iR fun t y F a l => by
    obtain ⟨i, hiMem, j, hjMem7, ne, k⟩ := conj_congruence_of_pair natSmulCancels_of_components hwSpec hwKAux (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, hOneMem, hwSpec, ((denominator_bound_of_rat (α := 1) (denominatorBound_of_heightData (K.admissible_one2 n0))).mul hwKAux).of_dist_le2
      (by rw [map_one, one_mul]), fun q => (denominator_one_iff_local_bounds.1 ((hwKAux.inv2.mul (integral_of_mem_level_three bs.2.2.2.1)).mul hwKAux) q).1, (hwKAux.inv2.mul hwKAux).of_dist_le2 (by rw [mul_one])⟩ (integralMatrixMonoid δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, rightMulAction2.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨P, a, b⟩, c⟩ := a i m; ⟨b ▸ (mp P a).1.2.2.1, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, hiMem, j, hjMem7, ne, fun q a => (by group : w⁻¹ * (w * toAdelicUnits p ((y i)⁻¹ * y j) * w⁻¹) * w = toAdelicUnits p ((y i)⁻¹ * y j)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, hFSpec, hDeltaSpec⟩ := hWidthSpec p (by omega)
  obtain ⟨F', Δ', -, b1, -, hFirstCardLe, hConstructionCost, hFirstSizeLe⟩ := hWidthSpec (p * F) (by nlinarith)
  have k : ∀ o ∈ integralMatrixMonoid δ, ∃ j, ∀ i, ∃ A, queryKey A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := eqv_of_congr (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [adelic_map_eq_mapMatrix 0, map_zero, complexify_natCast_smul, Nat.cast_mul]
      refine boundedOne_iff_forall_prime.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((natSmul_iff a3).2 (hFirstSizeLe q (fun c' => q.1.2.not_dvd_one (b1.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (norm_natCast_le_one5 q _))
      · rw [mul_comm, mul_smul]
        exact ((natSmul_iff hFirstCardLe).2 (hDeltaSpec q c o m)).mono ((mul_one _).trans_le (norm_natCast_le_one5 q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (castIntMatrix_natCast_smul (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', hPMap, y2, hYSpec⟩ := scaleParameter s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, k1_2⟩ := k _ (smul_aeval_mem_of_integral (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', k2⟩ := k _ (smul_aeval_mem_of_integral (P := P') fun b => by
    rw [hYSpec, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (rightMulAction2.2 (hasTranslationInvariantSize.mem_rootSet_of_galois starRingAut (rightMulAction2.1 b.2)))).2)
  obtain ⟨A, k1_2⟩ := k1_2 j'
  obtain ⟨B, k2⟩ := k2 j
  rw [← y2, coe_units_inv, hPMap, add_comm] at k2
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at k1_2 k2
  refine ⟨Δ * Δ', ?_, _, by positivity, hDeltaAux.2.1, A, B, k1_2, k2⟩
  rw [show p * F * (1 * p) ^ leftConst * p ^ c₁ = F * p ^ (1 + leftConst + c₁) by ring] at hConstructionCost
  rw [show p * (1 * p) ^ leftConst * p ^ c₁ = p ^ (1 + leftConst + c₁) by ring] at a2 hFSpec
  refine (Nat.mul_le_mul hFSpec (hConstructionCost.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (widthFactor + 1), ← pow_add, ← pow_mul]
  exact hPowMono (by omega)
variable (reduceModHom : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) (grp : compatibleLevelsExist) (red : AdaptedPolynomialBasis) (rat : RationalImageAndCanonicalHeightBound) (output : boundedFiberWitnesses) (mem_ideal_of_weightedHomogeneous : UniformPigeonholeCollision) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists)
include reduceModHom routing_lower_bound mulVec_eq_zero_of_det_ne_zero hFrame7 grp red rat output mem_ideal_of_weightedHomogeneous inner_frame_apply_eq_matrix_sum
theorem reduction_of_stabilizer_inputs (hRat2 : StabilizerFixesCentralizerModLevel) (torus_fixing_statement : TorusFixesAndRegularElement) : ReductionFromSubgroupCounting :=
  reduction_of_subgroup_counting (natSmulCancels_of_components grp red rat mem_ideal_of_weightedHomogeneous (bounded_index_of_group_inputs grp red rat output) (auxGen_of_components reduceModHom routing_lower_bound mulVec_eq_zero_of_det_ne_zero hFrame7)) grp red inner_frame_apply_eq_matrix_sum hRat2 (reduction_from_matrix_bound torus_fixing_statement)
theorem deltaBound_of_automorphisms (aut : hasTranslationInvariantSize.FixingEndomorphismProperties) : DeltaBoundFromSubgroupCounting := deltaBound_of_inputs (natSmulCancels_of_components grp red rat mem_ideal_of_weightedHomogeneous (bounded_index_of_group_inputs grp red rat output) (auxGen_of_components reduceModHom routing_lower_bound mulVec_eq_zero_of_det_ne_zero hFrame7)) red inner_frame_apply_eq_matrix_sum aut

end PureShimura2.LatticeModel.Reduction16
