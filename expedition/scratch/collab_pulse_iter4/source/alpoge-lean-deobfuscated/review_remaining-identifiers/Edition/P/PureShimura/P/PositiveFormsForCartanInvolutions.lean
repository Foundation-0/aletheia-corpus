/- Reading edition
Uses matrix exponentials and quarter-turn rotations to conjugate representations by an
involution built from a period point. It constructs positive definite forms that make the
represented algebra skew under this involution.
-/

import P.PureShimura.M.ModularFunctionBoundStatements
import P.PureShimura.C.CartanInvolutionPositiveForms
import P.PureShimura.S.SubLieAlgebraPeriodDomainReduction
import P.PureShimura.W.WeightGradingAndKillingForm

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LT.A.Poly2
open Matrix PureShimura2.L Module Real
open PureShimura2.W (realSquareMatrix reindexRat boundedIntegralGeneratorData)
open NormedSpace (exp)
variable {n m : ℕ} {L : LieLattice2 n} {y : Vec2 n ℝ} {r : Vec2 n ℝ →ₗ[ℝ] SquareMatrix m ℝ} {j E P Q T : SquareMatrix m ℝ} {a f : SquareMatrix m ℚ}

theorem exp_neg_mul_eq_of_hasDerivAt {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (δ : 𝔸) {φ : ℝ → 𝔸}
    (h : ∀ t, HasDerivAt φ (δ * φ t) t) : exp (-δ) * φ 1 = φ 0 := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • -δ) * φ t) 0 t := fun t =>
    ((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).congr_deriv (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
section
open scoped Matrix.Norms.Operator
theorem exp_quarter_turn_mul (h : j * (j * E) = -E) : exp (-((π / 2) • j)) * (j * E) = E := by
  have := exp_neg_mul_eq_of_hasDerivAt ((π / 2) • j) (φ := fun t => cos (π / 2 * t) • E + sin (π / 2 * t) • (j * E)) fun t =>
    ((((hasDerivAt_id' t).const_mul (π / 2)).cos.smul_const E).fun_add
      (((hasDerivAt_id' t).const_mul (π / 2)).sin.smul_const (j * E))).congr_deriv (by
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, h]; module)
  simp only [mul_one, mul_zero, cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, zero_smul, one_smul, zero_add, add_zero] at this
  exact this
theorem exp_conj_involution (h : y ∈ periodPoints2 L) (e : ∀ x, j * r x - r x * j = (2 : ℝ) • r (ad L ℝ y *ᵥ x)) (x : Vec2 n ℝ) :
    exp (-((π / 2) • j)) * r (twistMatrix L y *ᵥ x) * exp ((π / 2) • j) = r x := by
  have c : ad L ℝ y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ x = -(ad L ℝ y *ᵥ x) := isOdd_iff_ad_sq.1 (isOdd_ad_self h x)
  have := ode_mem_invariant ((π / 2) • j) (φ := fun t => r x + r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) - cos (π * t) • r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) +
    sin (π * t) • r (ad L ℝ y *ᵥ x)) fun t => (((((hasDerivAt_id' t).const_mul π).cos.smul_const _).const_sub _).fun_add
      (((hasDerivAt_id' t).const_mul π).sin.smul_const _)).congr_deriv (by
      have e2 := e (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x)
      rw [c, map_neg] at e2
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
      linear_combination (norm := module) -((π / 2) • e x) - (π / 2 * (1 - cos (π * t))) • e2 -
        (π / 2 * sin (π * t)) • e (ad L ℝ y *ᵥ x))
  simp only [mul_one, mul_zero, cos_pi, sin_pi, cos_zero, sin_zero, zero_smul, one_smul, add_zero, add_sub_cancel_right, neg_smul,
    sub_neg_eq_add] at this
  rw [twistMatrix, add_mulVec, one_mulVec, two_smul, add_mulVec, sq, ← mulVec_mulVec, map_add, map_add, ← add_assoc]
  exact this
end

theorem exists_posDef_skew_form (w : BinaryPolynomial2.WeylCompleteReducibility) (h : y ∈ periodPoints2 L) (hRepInjective : Function.Injective r) (channelSide : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {v₀ : Vec2 m ℂ} (hSurj12 : ∀ v, ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => HasPermutationExpansion.complexifyMatrixHom (r x)), A *ᵥ v₀ = v)
    (sp : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => HasPermutationExpansion.complexifyMatrixHom (r x)), A *ᵥ v₀ = 0 → A = 0) :
    ∃ H : SquareMatrix m ℝ, H.PosDef ∧ ∀ x, (r x)ᵀ * H = -(H * r (twistMatrix L y *ᵥ x)) :=
  HasPermutationExpansion.exists_posDef_cartan_invariant_form w (K.bracketBilin L) (twistMatrix L y).mulVecLin (K.killingForm2 L) r ad_mul_vec_antisymm (encoding_of_combined_input h) (isAut_involution h.1).monoElt killing_symm (fun x z u =>
      (killing_ad_mulVec_left x z u).trans (by rw [ad_mul_vec_antisymm x, mulVec_neg, dotProduct_neg, neg_neg, killing_symm]; rfl)) (fun x z =>
    show x ⬝ᵥ killingMatrix2 L ℝ *ᵥ twistMatrix L y *ᵥ z = (twistMatrix L y *ᵥ x) ⬝ᵥ killingMatrix2 L ℝ *ᵥ z by
      rw [mulVec_mulVec, ← involution_transpose_killing h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]) (fun x d => by
      have := (hodgeMetric_posDef2 h).dotProduct_mulVec_pos d
      rwa [star_trivial, PureShimura2.L.extendModuli, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec] at this)
    (fun u e => eq_zero_of_ad_eq_zero h (ext_iff_mulVec.2 fun x => (K.ad_swap_eq_zero (K.eq_zero_of_killing_eq_zero h fun z => by
      rw [K.killingForm_ad_skew2, K.killing_symm2, neg_eq_zero]; exact e x z)).trans (zero_mulVec x).symm)) hRepInjective channelSide hSurj12 sp
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℝ 𝒜] {k : ℕ} (b : Basis (Fin k) ℝ 𝒜) (s : Vec2 n ℝ →ₗ[ℝ] 𝒜)
theorem genericFiberMap (M : SquareMatrix k ℝ) (v : Vec2 k ℝ) : HasPermutationExpansion.complexifyMatrixHom M *ᵥ permutationTags v = permutationTags (M *ᵥ v) := (complexify_mulVec2 M v).symm
theorem ofReal_repr_self (l : Fin k) : permutationTags (b.repr (b l)) = Pi.single l 1 := funext fun i => by
  by_cases e : l = i <;> simp [permutationTags, e, eq_comm]
theorem matrix_ext_repr {M N : Matrix (Fin m) (Fin k) ℝ} (e : ∀ B, M *ᵥ b.repr B = N *ᵥ b.repr B) : M = N :=
  ext_iff_mulVec.2 fun v => (b.equivFun.surjective v).elim fun B g => g ▸ e B
theorem cyclic_regular_vector (g : Algebra.adjoin ℝ (Set.range s) = ⊤) (v : Vec2 k ℂ) :
    ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => HasPermutationExpansion.complexifyMatrixHom (Algebra.leftMulMatrix b (s x))), A *ᵥ permutationTags (b.repr 1) = v :=
  ⟨∑ l, v l • HasPermutationExpansion.complexifyMatrixHom (Algebra.leftMulMatrix b (b l)), sum_mem fun l _ => Subalgebra.smul_mem _ (by
    exact Algebra.adjoin_le (S := ((Algebra.adjoin ℂ (Set.range fun x => HasPermutationExpansion.complexifyMatrixHom (Algebra.leftMulMatrix b (s x)))).restrictScalars ℝ).comap
      (HasPermutationExpansion.complexifyMatrixHom.comp (Algebra.leftMulMatrix b))) (by rintro _ ⟨x, rfl⟩; exact Algebra.subset_adjoin (R := ℂ) ⟨x, rfl⟩)
      (g.ge (Algebra.mem_top (x := b l)))) _, by
    simp only [sum_mulVec, smul_mulVec, genericFiberMap, Algebra.leftMulMatrix_mulVec_repr, mul_one, ofReal_repr_self]
    exact (pi_eq_sum_univ' v).symm⟩
theorem eq_zero_of_mulVec_one : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => HasPermutationExpansion.complexifyMatrixHom (Algebra.leftMulMatrix b (s x))), A *ᵥ permutationTags (b.repr 1) = 0 → A = 0 :=
  fun A g z => ext_of_mulVec_single fun l => by
  obtain ⟨M, u⟩ : ∃ M : SquareMatrix k ℝ, ∀ B, M *ᵥ b.repr B = b.repr (B * b l) :=
    ⟨_, LinearMap.toMatrix_mulVec_repr b b (LinearMap.mulRight ℝ (b l))⟩
  have c : Commute (HasPermutationExpansion.complexifyMatrixHom M) A := Algebra.commute_of_mem_adjoin_of_forall_mem_commute g (by
    rintro _ ⟨x, rfl⟩
    exact Commute.map (matrix_ext_repr b fun B => by simp only [← mulVec_mulVec, u, Algebra.leftMulMatrix_mulVec_repr, mul_assoc]) HasPermutationExpansion.complexifyMatrixHom)
  rw [← ofReal_repr_self b, ← one_mul (b l), ← u, ← genericFiberMap, mulVec_mulVec, ← c.eq, ← mulVec_mulVec, z, mulVec_zero, zero_mulVec]
theorem push (ι : 𝒜 →ₐ[ℝ] SquareMatrix m ℝ) {H : SquareMatrix k ℝ} (H1 : H.PosDef) : ∃ G : SquareMatrix m ℝ, G.PosDef ∧ ∀ A B,
    (Algebra.leftMulMatrix b A)ᵀ * H = -(H * Algebra.leftMulMatrix b B) → ι B * G = -(G * (ι A)ᵀ) := by
  obtain ⟨p, hp⟩ : ∃ p : Fin m → Matrix (Fin m) (Fin k) ℝ, ∀ i (B : 𝒜), p i *ᵥ b.repr B = ι B *ᵥ Pi.single i 1 :=
    ⟨fun i => of fun u l => ι (b l) u i, fun i B => funext fun u => by
      conv_rhs => rw [← b.sum_repr B, mulVec_single_one, map_sum]
      simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]⟩
  have pl : ∀ i A, ι A * p i = p i * Algebra.leftMulMatrix b A := fun i A => matrix_ext_repr b fun B => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hp, Algebra.leftMulMatrix_mulVec_repr, hp, mulVec_mulVec, map_mul]
  have s0 := fun i => H1.inv.posSemidef.mul_mul_conjTranspose_same (p i)
  have u := (isUnit_iff_isUnit_det H).1 H1.isUnit
  refine ⟨∑ i, p i * H⁻¹ * (p i)ᴴ, .of_dotProduct_mulVec_pos (posSemidef_sum _ fun i _ => s0 i).1 fun v v0 => ?_, fun A B e => ?_⟩
  · obtain ⟨i, d⟩ := Function.ne_iff.1 v0
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨i, Finset.mem_univ i, ?_⟩
    have := H1.inv.dotProduct_mulVec_pos (x := (p i)ᴴ *ᵥ v) fun z => d (by
      have := dotProduct_mulVec v (p i) (b.repr 1)
      rwa [hp, map_one, one_mulVec, dotProduct_single, mul_one, ← mulVec_transpose, show (p i)ᵀ *ᵥ v = 0 from z, zero_dotProduct] at this)
    rwa [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  · have : Algebra.leftMulMatrix b B * H⁻¹ = -(H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ) := by
      linear_combination (norm := noncomm_ring) H⁻¹ * e * H⁻¹ - nonsing_inv_mul H u * Algebra.leftMulMatrix b B * H⁻¹ -
        H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ * mul_nonsing_inv H u
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pl, Matrix.mul_assoc (p i), this,
      Matrix.mul_assoc _ (p i)ᵀ, ← transpose_mul, pl, transpose_mul, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
end
theorem exists_posDef_invariant (w : BinaryPolynomial2.WeylCompleteReducibility) (h : y ∈ periodPoints2 L) (hRepInjective : Function.Injective r) (channelSide : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x) :
    ∃ G : SquareMatrix m ℝ, G.PosDef ∧ ∀ x, r (twistMatrix L y *ᵥ x) * G = -(G * (r x)ᵀ) := by
  let 𝒜 := Algebra.adjoin ℝ (Set.range r)
  let b := finBasis ℝ 𝒜
  let s : Vec2 n ℝ →ₗ[ℝ] 𝒜 := r.codRestrict 𝒜.toSubmodule fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  have hAdCommutator : ∀ x z, s (ad L ℝ x *ᵥ z) = s x * s z - s z * s x := fun x z => Subtype.ext (channelSide x z)
  obtain ⟨H, H1, H2⟩ := exists_posDef_skew_form (r := (Algebra.leftMulMatrix b).toLinearMap ∘ₗ s) w h
    (fun x z e => hRepInjective (congrArg Subtype.val (Algebra.leftMulMatrix_injective b e))) (fun x z => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hAdCommutator, map_sub, map_mul]) (cyclic_regular_vector b s (top_unique
      ((Algebra.adjoin_adjoin_coe_preimage (s := Set.range r)).ge.trans (Algebra.adjoin_mono fun A ⟨x, e⟩ => ⟨x, Subtype.ext e⟩))))
    (eq_zero_of_mulVec_one b s)
  exact (push b 𝒜.val H1).imp fun G g => ⟨g.1, fun x => g.2 (s x) (s _) (H2 x)⟩

theorem map_mul_rational (φ : ℝ →ₗ[ℚ] ℚ) (f : SquareMatrix m ℚ) (P : SquareMatrix m ℝ) : (realSquareMatrix f * P).map φ = f * P.map φ ∧ (P * realSquareMatrix f).map φ = P.map φ * f :=
  ⟨Matrix.ext fun u v => by simp [realSquareMatrix, mul_apply, ← Rat.smul_def], Matrix.ext fun u v => by
    simp only [realSquareMatrix, mul_apply, map_apply, map_sum, mul_comm (P _ _), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm (f _ _)]⟩
theorem eq_of_rat_dual_maps_eq (e : ∀ φ : ℝ →ₗ[ℚ] ℚ, P.map φ = Q.map φ) : P = Q := Matrix.ext fun u v => sub_eq_zero.1
  ((forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun₂ (e φ) u v)))
theorem kerFixedField (i : Irreducible (minpoly ℚ a)) {c : SquareMatrix m ℚ} (k : c ∈ Algebra.adjoin ℚ {a}) (d : f ≠ 0) (e : f * c = 0) : c = 0 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at k
  obtain ⟨g, rfl⟩ := k
  refine minpoly.dvd_iff.1 (by_contra fun z => d ?_)
  obtain ⟨u, v, k⟩ := i.coprime_iff_not_dvd.2 z
  have := congrArg (fun q => f * Polynomial.aeval a q) k
  simp only [mul_comm v, map_add, map_mul, minpoly.aeval, mul_zero, zero_add, map_one, mul_one, ← mul_assoc] at this
  rw [← this, show f * Polynomial.aeval a g = 0 from e, zero_mul]
theorem spectral_proj_commute (c : RestIndex Q T) (e : T * P = P * T) (μ : ℝ) : c.E μ * P = P * c.E μ :=
  c.slotDegree c (φ := id) (fun t _ v k => by rw [mulVec_mulVec, e, ← mulVec_mulVec, k, mulVec_smul]; rfl) _

theorem eq_zero_of_annihilated (h : y ∈ periodPoints2 L) {A G : SquareMatrix m ℝ} (ar : ∀ x, A * r x = r x * A) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) →
    (∀ x, r x * P = 0) → P = 0) (hBoundLe9 : Q.PosDef) (i : G * Q = 1) (hTwistAnti : ∀ x, (r x)ᵀ * Q = -(Q * r (twistMatrix L y *ᵥ x))) (v : Vec2 m ℝ)
    (e : ∀ x, r x *ᵥ v = 0) : v = 0 := by
  have hQSymm : Qᵀ = Q := hBoundLe9.1
  have o : Q * ∑ l, -(r (twistMatrix L y *ᵥ Pi.single l 1) * r (Pi.single l 1)) = ∑ l, (r (Pi.single l 1))ᵀ * Q * r (Pi.single l 1) := by
    simp only [Finset.mul_sum, hTwistAnti, mul_neg, neg_mul, mul_assoc]
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint hBoundLe9 (T := ∑ l, -(r (twistMatrix L y *ᵥ Pi.single l 1) * r (Pi.single l 1))) (by
    rw [← hQSymm, ← transpose_mul, hQSymm, o]
    simp only [transpose_sum, transpose_mul, transpose_transpose, hQSymm, mul_assoc])
  have z : ∀ x, r x * c.E 0 = 0 := fun x => ext_iff_mulVec.2 fun u => by
    have t := congrArg (fun s => (c.E 0 *ᵥ u) ⬝ᵥ Q *ᵥ s) (c.mulVec_proj_eigen 0 u)
    rw [← mulVec_mulVec, zero_mulVec]
    generalize c.E 0 *ᵥ u = u at *
    simp only [zero_smul, mulVec_zero, dotProduct_zero] at t
    rw [mulVec_mulVec, o, sum_mulVec, dotProduct_sum] at t
    simp only [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose] at t
    rw [pi_eq_sum_univ' x, map_sum, sum_mulVec]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul, smul_mulVec, show r (Pi.single l 1) *ᵥ u = 0 from by_contra fun d => (hBoundLe9.dotProduct_mulVec_pos d).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      hBoundLe9.posSemidef.dotProduct_mulVec_nonneg _).1 t l (Finset.mem_univ l)), smul_zero]
  rw [← c.proj_mulVec_of_eigen (a := 0) (v := v) (by simp [sum_mulVec, neg_mulVec, ← mulVec_mulVec, e]), k _ (spectral_proj_commute c (by
    exact (Commute.sum_right _ _ _ fun l _ => (Commute.mul_right (ar _) (ar _)).neg_right).symm.eq) 0) (fun x => ?_) z,
    zero_mulVec]
  have t := congrArg transpose (z (twistMatrix L y *ᵥ x))
  have t' := hTwistAnti (twistMatrix L y *ᵥ x)
  have t'' : (c.E 0)ᵀ * Q = Q * c.E 0 := c.sym _
  rw [encoding_of_combined_input h] at t'
  rw [transpose_mul, transpose_zero] at t
  linear_combination (norm := noncomm_ring) G * (c.E 0)ᵀ * t' - G * t * Q - G * t'' * r x - i * c.E 0 * r x - z x
theorem posDef_of_posDef_on_idempotent_fixed (w : BinaryPolynomial2.WeylCompleteReducibility) (h : y ∈ periodPoints2 L) (hRepInjective : Function.Injective r) (channelSide : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {A S : SquareMatrix m ℝ} {ω : SquareMatrix n ℝ} (ar : ∀ x, A * r x = r x * A) (hOmegaSquare : ∀ x, r (ω *ᵥ x) = A * A * r x) (hOmegaComm : ω * twistMatrix L y = twistMatrix L y * ω)
    (ae : A * E = E * A) (hIdem4 : E * E = E) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) → P * E = E * P ∧
      (E * P = 0 → P = 0) ∧ ((∀ x, r x * P = 0) → P = 0)) (a0 : ∀ v, A *ᵥ v = 0 → v = 0) (s1 : Sᵀ = S)
    (s2 : ∀ x, (r x)ᵀ * S = -(S * r (twistMatrix L y *ᵥ x))) (hASkew : Aᵀ * S = -(S * A)) (hPosDef5 : ∀ v, E *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ S *ᵥ v) :
    S.PosDef := by
  have sg : ∀ Q T : SquareMatrix m ℝ, Q.PosDef → Tᵀ * Q = Q * T → T * A = A * T → (∀ x, T * r x = r x * T) →
      (∀ (μ : ℝ) v, E *ᵥ v = v → v ≠ 0 → T *ᵥ v = μ • v → 0 < μ) → (Q * T).PosDef := fun Q T q t1 t2 hTCompat hEigenvaluePos => by
    obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint q t1
    have := c.pos id fun μ e => by
      obtain ⟨u, u0, g⟩ := c.norm_charpoly_root_le μ e
      obtain ⟨k1_2, k2, -⟩ := k _ (spectral_proj_commute c t2 μ) fun x => spectral_proj_commute c (hTCompat x) μ
      obtain ⟨v, d⟩ := not_forall.1 fun z => u0 (by rw [← c.proj_mulVec_of_eigen g, k2 (ext_iff_mulVec.2 z), zero_mulVec])
      refine hEigenvaluePos μ _ (by rw [mulVec_mulVec, ← mul_assoc, hIdem4]) (zero_mulVec v ▸ d) ?_
      rw [← k1_2, ← mulVec_mulVec]; exact c.mulVec_proj_eigen μ _
    rwa [c.id] at this
  obtain ⟨G, g1, g2⟩ := exists_posDef_invariant w h hRepInjective channelSide
  obtain ⟨Q, hBoundLe9, i, i'⟩ : ∃ Q : SquareMatrix m ℝ, Q.PosDef ∧ G * Q = 1 ∧ Q * G = 1 := ⟨G⁻¹, g1.inv,
    mul_nonsing_inv G ((isUnit_iff_isUnit_det G).1 g1.isUnit), nonsing_inv_mul G ((isUnit_iff_isUnit_det G).1 g1.isUnit)⟩
  have hTwistAnti : ∀ x, (r x)ᵀ * Q = -(Q * r (twistMatrix L y *ᵥ x)) := fun x => by
    linear_combination (norm := noncomm_ring) Q * g2 x * Q - i' * (r x)ᵀ * Q - Q * r (twistMatrix L y *ᵥ x) * i
  have inv := eq_zero_of_annihilated h ar (fun P u v => (k P u v).2.2) hBoundLe9 i hTwistAnti
  have a2 : A * A * G = G * (Aᵀ * Aᵀ) := sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (inv _ fun x => by
    have t := g2 (ω *ᵥ twistMatrix L y *ᵥ x)
    have t' := g2 (twistMatrix L y *ᵥ x)
    rw [mulVec_mulVec _ _ ω, ← hOmegaComm, ← mulVec_mulVec, encoding_of_combined_input h, hOmegaSquare, hOmegaSquare, transpose_mul, transpose_mul] at t
    rw [encoding_of_combined_input h] at t'
    rw [mulVec_mulVec, show r x * (A * A * G - G * (Aᵀ * Aᵀ)) = 0 by
      linear_combination (norm := noncomm_ring) t - t' * (Aᵀ * Aᵀ) - ar x * A * G - A * ar x * G, zero_mulVec]).trans (zero_mulVec v).symm)
  have a3 : Aᵀ * Aᵀ * Q = Q * (A * A) := by
    linear_combination (norm := noncomm_ring) -(Q * a2 * Q) - i' * Aᵀ * Aᵀ * Q + Q * A * A * i
  have p1 := (sg Q (-(A * A)) hBoundLe9 (by rw [transpose_neg, transpose_mul, neg_mul, a3, mul_neg]) (by noncomm_ring) (fun x => by
    linear_combination (norm := noncomm_ring) -(A * ar x) - ar x * A) fun μ v e d g => by
      have := hPosDef5 (A *ᵥ v) (by rw [mulVec_mulVec, ← ae, ← mulVec_mulVec, e]) (mt (a0 v) d)
      rw [← vecMul_transpose A v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, hASkew, neg_mul, mul_assoc,
        ← mul_neg, ← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
      exact (mul_pos_iff_of_pos_right (hPosDef5 v e d)).1 this).add_posSemidef (hBoundLe9.posSemidef.conjTranspose_mul_mul_same A)
  rw [conjTranspose_eq_transpose_of_trivial] at p1
  have p2 : ∀ x, (r x)ᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * r (twistMatrix L y *ᵥ x)) := fun x => by
    have t := congrArg transpose (ar x)
    have t' := ar (twistMatrix L y *ᵥ x)
    rw [transpose_mul, transpose_mul] at t
    linear_combination (norm := noncomm_ring) -(hTwistAnti x * A * A) + t * Q * A + Aᵀ * hTwistAnti x * A - Q * A * t' - Q * t' * A + Aᵀ * Q * t'
  have hASkewAdjoint : Aᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * A) := by
    linear_combination (norm := noncomm_ring) a3 * A
  generalize Q * -(A * A) + Aᵀ * Q * A = R at *
  obtain ⟨T, rfl⟩ : ∃ T, S = R * T := ⟨R⁻¹ * S, (mul_nonsing_inv_cancel_left R S ((isUnit_iff_isUnit_det R).1 p1.isUnit)).symm⟩
  have hRSymm : Rᵀ = R := p1.1
  refine sg R T p1 (by rw [← s1, transpose_mul, hRSymm]) (p1.isUnit.mul_left_cancel (by
    linear_combination (norm := noncomm_ring) hASkew - hASkewAdjoint * T)) (fun x => p1.isUnit.mul_left_cancel (by
    rw [← encoding_of_combined_input h x]; linear_combination (norm := noncomm_ring) s2 (twistMatrix L y *ᵥ x) - p2 (twistMatrix L y *ᵥ x) * T)) fun μ v e d g => ?_
  have := hPosDef5 v e d
  rw [← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_right (p1.dotProduct_mulVec_pos d)).1 this

theorem scaled_adjoint_product_nonneg (w : BinaryPolynomial2.WeylCompleteReducibility) : ModularFunctionBounds.GlobalPositivityFromOnePoint := by
  rintro D m ρ ψ a y z t e ⟨cut, ⟨pr, a0⟩, hCutCond, -, -, sub⟩
  have h := mem_periods_of_mem_domain cut.chartData2.2.2.2
  obtain ⟨c1, -, hASkew2, hCmAux, widthFactor, hPowerLower, ω, hLowerBound, hCoeffLe, -⟩ := pr.cm
  obtain ⟨-, -, -, hInvCond, -, hInvAux, hInvRelation⟩ := pr.inv 0
  have ty := (cut.inv 0).2.2.2
  obtain ⟨t1, t2⟩ := pr.two 0 y cut.chartData2.2.2.2 ty
  obtain ⟨⟨k, hRhoNeZero⟩, e0⟩ : (∃ k, ρ k ≠ 0) ∧ e 0 ≠ 0 := by
    obtain ⟨H, φ, c, y', t', -, -, s⟩ := sub 0
    obtain ⟨H', φ', c', e', s1, s2, -, hASkew⟩ := s 0
    have := mt (hASkew.main_of_bounds.2.2.2 (permutationTags H'.y₀)) fun z => s1.hom.1.1 (ofReal_injective2 z)
    exact ⟨not_forall.1 fun z => this (by simp [SubdataAndModularForms.complexRho, SubdataAndModularForms.hMem8, z]), fun z => this (by rw [← s2, z]; simp [SubdataAndModularForms.hMem8])⟩
  let F := (Rat.castHom ℝ).mapMatrix (m := Fin m)
  have hMapTranspose : ∀ M : SquareMatrix m ℚ, F Mᵀ = (F M)ᵀ := fun _ => rfl
  obtain ⟨r, hr⟩ : ∃ r : Vec2 D.n ℝ →ₗ[ℝ] SquareMatrix m ℝ, ∀ x, r x = ∑ k, x k • realSquareMatrix (ρ k) :=
    ⟨Fintype.linearCombination ℝ fun k => realSquareMatrix (ρ k), fun _ => rfl⟩
  have r1 : ∀ k, r (Pi.single k 1) = F (ρ k) := fun k => by simp [hr, Pi.single_apply]; rfl
  have ex : ∀ f g : Vec2 D.n ℝ →ₗ[ℝ] SquareMatrix m ℝ, (∀ k, f (Pi.single k 1) = g (Pi.single k 1)) → ∀ x, f x = g x := fun f g e =>
    LinearMap.congr_fun ((Pi.basisFun ℝ _).ext fun k => by rw [Pi.basisFun_apply, e])
  have hMapLinearSum : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, (r x).map φ = ∑ k, (φ ∘ x) k • ρ k := fun φ x => Matrix.ext fun u v => by
    simp only [hr, realSquareMatrix, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm (x _), ← Rat.smul_def, map_smul,
      Function.comp, mul_comm (ρ _ _ _)]
  have channelSide : ∀ x z, r (ad D.L ℝ x *ᵥ z) = r x * r z - r z * r x := fun x z => by
    rw [hr, hr, hr]
    refine sum_ad_smul_eq_commutator _ (fun i j => ?_) x z
    change F _ * F _ - F _ * F _ = _
    rw [← map_mul, ← map_mul, ← map_sub, (pr.lie i j).1]
    ext; simp [F, realSquareMatrix, Matrix.sum_apply]
  have hRepInjective : Function.Injective r := (injective_iff_map_eq_zero r).2 fun x z => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1
    fun φ => congrFun (((cut.chartData2.1.2 (LinearMap.ker (Fintype.linearCombination ℚ ρ)) fun u v (g : ∑ k, v k • ρ k = 0) =>
      (sum_ad_smul_eq_commutator ρ (fun i j => (pr.lie i j).1) u v).trans (by simp [g])).resolve_right fun g => hRhoNeZero (by
        simpa using g.ge (Submodule.mem_top (x := Pi.single k 1)))).le (x := φ ∘ x) ((hMapLinearSum φ x).symm.trans (by simp [z]))) i
  have ar : ∀ x, F a * r x = r x * F a := ex (LinearMap.mulLeft ℝ _ ∘ₗ r) (LinearMap.mulRight ℝ _ ∘ₗ r) fun k =>
    show F a * r _ = r _ * F a by rw [r1, ← map_mul, ← map_mul, (pr.lie k k).2.2]
  have hFormCondition : ∀ x, (r x)ᵀ * F ψ = -(F ψ * r x) := ex (LinearMap.mulRight ℝ _ ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap ∘ₗ r)
    (-(LinearMap.mulLeft ℝ _ ∘ₗ r)) fun k => show (r _)ᵀ * F ψ = -(F ψ * r _) by
      rw [r1, ← hMapTranspose, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left (pr.lie k k).2.1]
  have hFASkewAdjoint : (F a)ᵀ * F ψ = -(F ψ * F a) := by rw [← hMapTranspose, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left hASkew2]
  have hFPsiSkew : (F ψ)ᵀ = -F ψ := by rw [← hMapTranspose, c1, map_neg]
  have ae : F a * F (e 0) = F (e 0) * F a := by rw [← map_mul, ← map_mul, hInvAux]
  have key : ∀ P, P * F a = F a * P → (∀ x, P * r x = r x * P) → P * F (e 0) = F (e 0) * P ∧ (F (e 0) * P = 0 → P = 0) ∧
      ((∀ x, r x * P = 0) → P = 0) := fun P p1 p2 => by
    have s := fun φ : ℝ →ₗ[ℚ] ℚ => hCutCond (P.map φ) ((map_mul_rational φ a P).2.symm.trans ((congrArg (·.map φ) p1).trans (map_mul_rational φ a P).1)) fun i =>
      (map_mul_rational φ _ P).2.symm.trans ((congrArg (·.map φ) (r1 i ▸ p2 _ : P * F (ρ i) = F (ρ i) * P)).trans (map_mul_rational φ _ P).1)
    have u : ∀ f, f ≠ 0 → F f * P = 0 → P = 0 := fun f d g => eq_of_rat_dual_maps_eq fun φ => (kerFixedField hCmAux (s φ) d ((map_mul_rational φ f P).1.symm.trans
      ((congrArg (·.map φ) g).trans (Matrix.map_zero _ φ.map_zero)))).trans (Matrix.map_zero _ φ.map_zero).symm
    exact ⟨eq_of_rat_dual_maps_eq fun φ => (map_mul_rational φ _ P).2.trans ((Algebra.commute_of_mem_adjoin_singleton_of_commute (s φ) hInvAux.symm).symm.eq.trans
      (map_mul_rational φ _ P).1.symm), u _ e0, fun g => u _ hRhoNeZero (r1 k ▸ g _)⟩
  have zc : ∀ M, M * F a = F a * M → M * z = z * M := fun M => Algebra.commute_of_mem_adjoin_singleton_of_commute hPowerLower
  have ye : r y * F (e 0) = F (e 0) * r y := eq_of_rat_dual_maps_eq fun φ => (map_mul_rational φ _ _).2.trans (Eq.trans (by
    rw [hMapLinearSum]; exact (hInvRelation _).1 ((functional_comp_realMatrix_mulVec φ _ y).symm.trans (congrArg _ ty))) (map_mul_rational φ _ _).1.symm)
  rw [ModularFunctionBounds.IsPositiveDefiniteAt, ← hr]
  rw [← hr] at t1 t2
  change _ * F _ = -F _ at t1
  change ∀ v, F _ *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (F ψ * _) *ᵥ v at t2
  change zᵀ * F ψ + F ψ * z = 0 at widthFactor
  change (F ψ * _).PosDef
  have hCommuteJ : ∀ M, M * r y = r y * M → M * F a = F a * M → M * ((2 : ℝ) • r y + z) = ((2 : ℝ) • r y + z) * M := fun M u v => by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, u, zc M v]
  have hJAux := exp_conj_involution (r := r) (j := (2 : ℝ) • r y + z) h fun x => by
    rw [channelSide, add_mul, mul_add, zc _ (ar x).symm, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  have hScaledJAdjoint : F ψ * -((π / 2) • ((2 : ℝ) • r y + z)) = ((π / 2) • ((2 : ℝ) • r y + z))ᵀ * F ψ := by
    rw [transpose_smul, transpose_add, transpose_smul, smul_mul_assoc, add_mul, smul_mul_assoc, hFormCondition, eq_neg_of_add_eq_zero_left widthFactor,
      mul_neg, mul_smul_comm, mul_add, mul_smul_comm]; module
  have hJE := hCommuteJ _ ye.symm ae.symm
  have ja := hCommuteJ _ (ar y) rfl
  generalize (2 : ℝ) • r y + z = j at *
  have x1 := exp_quarter_turn_mul (j := j) (E := F (e 0)) (by rw [← mul_assoc, ← sq, t1])
  have hExpPsi := mul_exp_of_intertwine hScaledJAdjoint
  have hExpCommuteA := mul_exp_of_intertwine (φ := F a) (M := (π / 2) • j) (N := (π / 2) • j) (by rw [mul_smul_comm, smul_mul_assoc, ja])
  have hExpTranspose := exp_mul_exp_neg ((π / 2) • j)
  rw [exp_transpose] at hExpPsi
  generalize exp ((π / 2) • j) = C, exp (-((π / 2) • j)) = C' at *
  have hCIntertwines : ∀ x, C * r x = r (twistMatrix D.L y *ᵥ x) * C := fun x => by rw [← hJAux x, ← mul_assoc, ← mul_assoc, hExpTranspose, one_mul]
  have hCEqJOnE : C * F (e 0) = j * F (e 0) := by linear_combination (norm := noncomm_ring) hExpTranspose * j * F (e 0) - C * x1
  obtain ⟨k1_2, k2, -⟩ := key (C * C + 1) (by linear_combination (norm := noncomm_ring) -(C * hExpCommuteA) - hExpCommuteA * C) fun x => by
    rw [add_mul, mul_add, mul_assoc, hCIntertwines, ← mul_assoc, hCIntertwines, encoding_of_combined_input h, mul_assoc, mul_one, one_mul]
  have hCRelation := k2 (k1_2.symm.trans (by linear_combination (norm := noncomm_ring) C * hCEqJOnE - C * hJE + hCEqJOnE * j + j * hJE + t1))
  refine posDef_of_posDef_on_idempotent_fixed w h hRepInjective channelSide (ω := realMatrix ω) ar (ex (r ∘ₗ (realMatrix ω).mulVecLin) (LinearMap.mulLeft ℝ _ ∘ₗ r) fun k =>
    show r (realMatrix ω *ᵥ _) = F a * F a * r _ from ?_) ?_ ae (by rw [← map_mul, hInvCond]) key (fun v g => ?_) ?_ (fun x => ?_) ?_ fun v g d => ?_
  · rw [r1, ← map_mul, ← map_mul, ← hCoeffLe, mulVec_single_one, hr]
    ext; simp [F, realSquareMatrix, realMatrix, Matrix.sum_apply]
  · have : Commute (realMatrix ω) (ad D.L ℝ y) := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulLeft ℝ (realMatrix ω) ∘ₗ adLinear D.L ℝ)
      (f₂ := LinearMap.mulRight ℝ (realMatrix ω) ∘ₗ adLinear D.L ℝ) fun k => show realMatrix ω * ad D.L ℝ _ = ad D.L ℝ _ * realMatrix ω by
        rw [show Pi.basisFun ℝ _ k = countable_algebraicClosure_rat (Pi.single k 1) from funext fun i => by by_cases g : i = k <;> simp [countable_algebraicClosure_rat, g], ad_rat_cast_real, ← ratMatrixToReal_mul,
          ← ratMatrixToReal_mul, hLowerBound]) y
    exact (Commute.one_right _).add_right ((this.pow_right 2).smul_right 2)
  · refine eq_zero_of_mulVec_eq_zero (fun g => a0 ?_) g
    obtain ⟨u, u0, g⟩ := exists_vecMul_eq_zero_iff.2 (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det a).trans g))
    obtain ⟨i, d⟩ := Function.ne_iff.1 u0
    exact kerFixedField hCmAux (Algebra.self_mem_adjoin_singleton ℚ a) (f := of fun _ => u) (fun z => d (congrFun₂ z i i))
      (Matrix.ext fun _ => congrFun g)
  · rw [transpose_mul, hFPsiSkew]
    linear_combination (norm := noncomm_ring) hExpPsi - F ψ * hCRelation * C' + F ψ * C * hExpTranspose
  · rw [mul_assoc, hCIntertwines, encoding_of_combined_input h, ← mul_assoc, hFormCondition, neg_mul, mul_assoc]
  · rw [← mul_assoc, hFASkewAdjoint, neg_mul, mul_assoc, hExpCommuteA, mul_assoc]
  · have := t2 v g d
    rwa [← mulVec_mulVec, ← congrArg (j *ᵥ ·) g, mulVec_mulVec v j, ← hCEqJOnE, ← mulVec_mulVec, g, mulVec_mulVec] at this

end PureShimura2.LT.A.Poly2
