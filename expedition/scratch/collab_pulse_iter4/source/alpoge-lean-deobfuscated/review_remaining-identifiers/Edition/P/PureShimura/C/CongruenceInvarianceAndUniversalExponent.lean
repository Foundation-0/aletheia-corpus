/- Reading edition
Shows level-three congruence elements act as framework automorphisms preserving the
invariant form and spread gain, gives automorphic membership from bounded holomorphic
data, and assembles a universal exponent statement.
-/

import P.PureShimura.L.LocalPatchGluingOfForms
import P.PureShimura.P.PoincareSeriesLocalApproximation
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.C.CayleyParametrizationOfDomain

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.Std
open Matrix Complex Filter Topology PureShimura2.SubdataAndModularForms
open W (norm2 realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure FrameworkConditions isLieEmbeddingWithBasepoint UniformApproximationBound2 isIrreducibleDatum AdmissibleExtension ExponentVector SubFamily)
open EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance hasFamilySizeWithAdvice)
open L (hgZero2)
open L (ratMatrixToReal_mul realMatrix_one realMatrix_mul_ad_eq_ad_mul canonical_heights_holds3 cast_integral_matrix_inv_products)
open W (boundedIntegralGeneratorData)
open EntrywiseAnalyticAt.P (integral_cast_isAutomorphism arithmeticAction_mem_of_terms channelSide rebased_domain_eq)
variable {D₀ D D' : Datum2} {γ : IntGL D.n} {x y : Vec2 D.n ℝ} {l t α : SquareMatrix D.n ℚ} {B Z : ℕ}

theorem involution_intertwines {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ} {N X : ℕ} (b : AdmissibleExtension D₀ D' ι' N X) {t₀ : SquareMatrix D₀.n ℚ}
    {t' : SquareMatrix D'.n ℚ} {g : Matrix (Fin D.n) (Fin D'.n) ℝ} (a : t * ι = ι * t₀ ∧ ∀ ω ∈ boundedIntegralGeneratorData D, ω * t = t * ω)
    (a' : t' * ι' = ι' * t₀ ∧ ∀ ω ∈ boundedIntegralGeneratorData D', ω * t' = t' * ω) (e : g * realMatrix ι' = realMatrix ι)
    (h : ∀ ω ∈ boundedIntegralGeneratorData D', ∃ ω' ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D), g * realSquareMatrix ω = ω' * g) : realMatrix t * g = g * realMatrix t' := by
  have k := b.2.2.2.2.2.trans ((Submodule.span_le (p := LinearMap.ker ((realMatrix t * g - g * realMatrix t').mulVecLin.restrictScalars ℚ ∘ₗ
      (Algebra.linearMap ℚ ℝ).compLeft _))).2 (by
    rintro _ ⟨ω, x, w, rfl⟩
    obtain ⟨ω', w', e'⟩ := h ω w
    have c : ω' * realMatrix t = realMatrix t * ω' := (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (realMatrix t))
      (LinearMap.mulLeft ℝ (realMatrix t)))).2 (Set.forall_mem_image.2 fun z m => (ratMatrixToReal_mul z t).symm.trans
        ((congrArg realMatrix (a.2 z m)).trans (ratMatrixToReal_mul t z))) w'
    change (realMatrix t * g - g * realMatrix t') *ᵥ countable_algebraicClosure_rat (ω *ᵥ ι' *ᵥ x) = 0
    rw [mulVec_mulVec, show countable_algebraicClosure_rat ((ω * ι') *ᵥ x) = realMatrix (ω * ι') *ᵥ countable_algebraicClosure_rat x from funext fun i => by simp [countable_algebraicClosure_rat, realMatrix, mulVec, dotProduct],
      mulVec_mulVec, Matrix.sub_mul, Matrix.mul_assoc g, ← ratMatrixToReal_mul, ← Matrix.mul_assoc t', ← a'.2 ω w, Matrix.mul_assoc ω, a'.1,
      ratMatrixToReal_mul, ratMatrixToReal_mul, ratMatrixToReal_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g, ← Matrix.mul_assoc g, show g * realMatrix ω = _ from e',
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g, e, ← ratMatrixToReal_mul, ← a.1, ratMatrixToReal_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c, sub_self, zero_mulVec]))
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  have : (realMatrix t * g - g * realMatrix t') *ᵥ countable_algebraicClosure_rat (Pi.single j 1) = 0 := k (Submodule.mem_top (x := Pi.single j 1))
  rw [show countable_algebraicClosure_rat (Pi.single j 1) = Pi.single j 1 from funext fun i => by by_cases e : i = j <;> simp [countable_algebraicClosure_rat, e], mulVec_single_one] at this
  exact congrFun this i
theorem realInvolution_of_equivariant (a : D.EquivariantBasisChanges D l) (e : l * l = 1) : hasFamilySizeWithAdvice D (realSquareMatrix l) ∧ realSquareMatrix l * realSquareMatrix l = 1 :=
  have k := (ratMatrixToReal_mul l l).symm.trans ((congrArg realMatrix e).trans realMatrix_one)
  ⟨⟨⟨isUnit_det_of_right_inverse k, realMatrix_mul_ad_eq_ad_mul a.2.2⟩, a.2.2.2⟩, k⟩
theorem model_bound_of_growth_and_coordinates (cn : ProjectiveThetaImageInvariance) (tr : HasPairedFlagTransfer) (gp : QuadraticFieldExtensionBound) (st : UniformApproximationBound2) (coordForm : EmbeddingConjugacy) (quarterMin : BoundedCenterConfiguration) {η : ℝ} (hBaseCase7 : 0 < η) :
    forAllGenerators fun c D _ y t => ∃ c₁ ≤ c, archimedeanSum c₁ η D y fun i => realSquareMatrix (t i) := fun D₀ y₀ t₀ C n => by
  have : ∀ m, ∃ c, ∀ D ι X t, isIrreducibleDatum D → D.n = m → AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → archimedeanSum c η D (reindexRat ι y₀) fun i => realSquareMatrix (t i) := fun m => by
    by_cases h : ∃ D ι X t, isIrreducibleDatum D ∧ D.n = m ∧ AdmissibleExtension D₀ D ι X X ∧ ExponentVector D ι t₀ t
    swap
    · exact ⟨0, fun D ι X t a b c d => absurd ⟨D, ι, X, t, a, b, c, d⟩ h⟩
    obtain ⟨D', ι', X', t', a, rfl, b, d⟩ := h
    obtain ⟨_, _, -, quarterMin⟩ := quarterMin D₀ y₀ t₀ C D'.n
    obtain ⟨-, ⟨hy, -⟩, b1, b2⟩ := quarterMin D' ι' X' t' a le_rfl b d
    obtain ⟨c, hc⟩ := patchGluing_of_base cn tr gp st (channelSide hy) (fun i => realSquareMatrix (t' i)) hBaseCase7 (fun i => let r := realInvolution_of_equivariant (b2 i).1 (b2 i).2.1
      ⟨⟨r.1.1, fun y m => (rebased_domain_eq hy).ge (r.1.2 y ((rebased_domain_eq hy).le m))⟩, r.2, (b2 i).2.2.1⟩) b1
    refine ⟨c, fun D ι X t a' e b' d' => ?_⟩
    obtain ⟨g, g1, g2, hComp10⟩ := coordForm D₀ D' ι' D ι _ _ _ _ C.chartData2.1 a a' b b' e.symm
    have k : g *ᵥ reindexRat ι' y₀ = reindexRat ι y₀ := (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y₀) g2)
    exact k ▸ hc D g _ ⟨g1.1, g1.2.1, g1.2.2.1, k.symm ▸ b'.2.2.2.1 _ C.chartData2.2.2.2⟩ fun i => involution_intertwines b (d' i) (d i) g2 hComp10
  choose c hc using this
  exact ⟨(Finset.range (n + 1)).sup c, (), trivial, fun D ι X t a l b d => ⟨_, Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l)),
    hc _ D ι X t a rfl b d⟩⟩

theorem isAut_unipotent_real (h : γ ∈ D.level2 3) : IsAut2 D.L D.y₀ γ := (((canonical_heights_holds3 D 3).1 γ).1 h).1
theorem realMatrix_intCast (γ : IntGL D.n) : realMatrix (queryKey γ) = hgZero2 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem congruence_mem_framework (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (s : isIrreducibleDatum D) (h : γ ∈ D.level2 3) : hgZero2 ℝ γ ∈ FrameworkConditions D := by
  choose A hA using (((canonical_heights_holds3 D 3).1 γ).1 h).2
  exact realMatrix_intCast γ ▸ inner_frame_apply_eq_matrix_sum D _ 1 s ((canonical_heights_holds3 D 3).2 γ (isAut_unipotent_real h)) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [queryKey, Matrix.one_apply, this])
theorem compatibleLift_conj (gp : QuadraticFieldExtensionBound) (h : γ ∈ D.level2 3) (g : hgZero2 ℝ γ ∈ FrameworkConditions D) (m : HasCompatibleGaloisLift D B t l) : HasCompatibleGaloisLift D B t (queryKey γ * l * queryKey γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, q, q0, cartanForm_map_one, a3⟩, e⟩ := m
  have k := ((gp D).2.2.1 _ g).2.2 _ a2
  rw [← realMatrix_intCast, show realSquareMatrix α = realMatrix α from rfl, ← ratMatrixToReal_mul] at k
  refine ⟨queryKey γ * α, ⟨⟨(rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (cast_integral_matrix_inv_products γ).1)).trans a1.1, rfl,
    L.harm.mul (L.cast_matrix_intertwines_ad (isAut_unipotent_real h)) a1.2.2.1, ((gp D).2.2.1 _ k).1.2⟩, k, q, q0, cartanForm_map_one, fun i j => ?_⟩, by
      rw [mul_assoc, ← mul_assoc (queryKey γ⁻¹), show queryKey γ⁻¹ * queryKey γ = 1 from (cast_integral_matrix_inv_products γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
  rw [mul_apply]
  exact Finset.sum_induction _ (fun r : ℚ => r.den ∣ q) (fun a b p p' => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd p p'))
    (one_dvd q) fun p _ => (Rat.mul_den_dvd _ _).trans (by simpa [queryKey] using a3 p j)
theorem domainPairMatrix_nonneg (h : y ∈ D.X) (v : Vec2 D.n ℝ) : 0 ≤ hPolar D y v := (EntrywiseAnalyticAt.P.point2 h).2.posSemidef.dotProduct_mulVec_nonneg v
theorem hasUniformSpreadGain_mono_bound {Z' : ℕ} (h : IsReduced2 D Z y) (l : Z ≤ Z') : IsReduced2 D Z' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (domainPairMatrix_nonneg h.1 _))⟩
theorem hasUniformSpreadGain_congruence (h : γ ∈ D.level2 3) (m : IsReduced2 D Z y) : IsReduced2 D Z (act2 γ y) := ⟨arithmeticAction_mem_of_terms (isAut_unipotent_real h) m.1, fun a n => by
  have e : γ.1 *ᵥ γ⁻¹.1 *ᵥ a = a := by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  have := m.2 (γ⁻¹.1 *ᵥ a) fun z => n (by rw [← e, z, mulVec_zero])
  rwa [← hPolar, ← domainPairMatrix_automorphism_invariant (integral_cast_isAutomorphism (isAut_unipotent_real h)), show hgZero2 ℝ γ *ᵥ countable_algebraicClosure_rat (matrixCentralizer (γ⁻¹.1 *ᵥ a)) = countable_algebraicClosure_rat (matrixCentralizer (γ.1 *ᵥ γ⁻¹.1 *ᵥ a)) from funext fun i => by
    generalize γ⁻¹.1 *ᵥ a = b; simp [countable_algebraicClosure_rat, matrixCentralizer, mulVec, dotProduct], e] at this⟩
theorem spreadGain_near_point (tensor2 : ModelDimensionFormula) (nm : NumericalBounds) : forAllBoundedDimensions fun c D => ∀ Z x y, IsReduced2 D Z y → approxClosure D 1 x y → IsReduced2 D (2 ^ c * Z) x := fun n =>
  (nm n).imp fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (domainPairMatrix_nonneg k.1 _)))
      Z.cast_nonneg
    rw [← ((tensor2 D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show domainSeparation D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem fin (h : y ∈ D.X) (r : ℝ) : {γ ∈ D.level2 3 | approxClosure D r (act2 γ y) y}.Finite := by
  obtain ⟨C, C0, b⟩ := EntrywiseAnalyticAt.P.exists_entry_bound_of_automorph (D := D) L.cayley_param_bijection
  obtain ⟨μ, _, hMuPos, -, a⟩ := eq_zero_of_zsmul_eq_zero h
  obtain ⟨R, hR⟩ := exists_nat_ge (C * ((1 + ‖y‖) * (1 + (‖y‖ + √(r ^ 2 / μ)))))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).preimage (f := fun γ : IntGL D.n => γ.1)
    Units.val_injective.injOn).subset fun γ m i j => abs_le.1 ?_
  have k := Real.le_sqrt_of_sq_le ((le_div_iff₀' hMuPos).2 ((a _).1.trans m.2.2))
  exact_mod_cast (b γ (isAut_unipotent_real m.1) y h i j).trans (le_trans (by gcongr; linarith [norm_sub_norm_le (act2 γ y) y]) hR)
theorem admissible_of_index {S B X k Z c₁ c a w b e : ℕ} (h : X + k + Z + 2 ≤ S) (l : c₁ ≤ c) (p : S ^ (c + (2 * a + 1) + (a + c + 4) * w + e) ≤ B) :
    (X + (2 ^ a * Z + c₁ * k ^ 2) + 2) ^ w ≤ B ∧ 2 ^ a * (2 ^ a * Z) ≤ B ∧ S ≤ B ∧ X + ((X + B + 2) ^ b + B) + 2 ≤ B ^ (2 * b + 3) := by
  have s : ∀ {i j}, i ≤ j → S ^ i ≤ S ^ j := Nat.pow_le_pow_right (by omega)
  have hK6 : 2 ^ a ≤ S ^ a := Nat.pow_le_pow_left (by omega) a
  have hTwoPowLe : 2 ^ a * Z ≤ S ^ (a + 1) := Nat.mul_le_mul hK6 (by omega)
  have hCkLe : c₁ * k ^ 2 ≤ S ^ (c + 2) := pow_add S c 2 ▸ Nat.mul_le_mul (l.trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_left (by omega) 2)
  have hSLeB : S ≤ B := (Nat.le_self_pow (by omega) S).trans p
  have hPowStep : S ^ (a + c + 2) * 2 ^ 2 ≤ S ^ (a + c + 4) := pow_add S (a + c + 2) 2 ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have hBTwoLe : B * 2 ≤ B ^ 2 := sq B ▸ Nat.mul_le_mul_left _ (by omega)
  have hBPowStep : B ^ (2 * b + 2) * 2 ≤ B ^ (2 * b + 3) := Nat.mul_le_mul_left _ (by omega)
  have hXBPow := (Nat.pow_le_pow_left (show X + B + 2 ≤ B ^ 2 by omega) b).trans ((pow_mul B 2 b).ge.trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 2)))
  have hBSqLe : B ^ 2 ≤ B ^ (2 * b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨(Nat.pow_le_pow_left (m := S ^ (a + c + 4)) ?_ w).trans ((pow_mul _ _ _).ge.trans ((s (by omega)).trans p)),
    (Nat.mul_le_mul hK6 hTwoPowLe).trans ((pow_add _ _ _).ge.trans ((s (by omega)).trans p)), hSLeB, by omega⟩
  have := Nat.le_self_pow (n := a + c + 2) (by omega) S
  have := s (show a + 1 ≤ a + c + 2 by omega)
  have := s (show c + 2 ≤ a + c + 2 by omega)
  omega
theorem coefficientSpace_of_bounded (cn : ProjectiveThetaImageInvariance) {Γ : Subgroup (IntGL D.n)} {k : ℕ} {u : Vec2 D.n ℝ → ℂ} {c : ℝ} (h : D.IsHolomorphicAtIdentity u)
    (b : ∀ y ∈ D.X, norm2 D k u y ≤ c ∧ ∀ γ ∈ Γ, u (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * u y) : coefficientSpace D Γ 1 k u := by
  obtain ⟨C, e, a, -⟩ := (cn D).2.2.2.2
  refine ⟨⟨h, c * |C| ^ k, e * k, fun y m => ?_⟩, fun γ i _ y m => (b y m.1).2 γ i⟩
  obtain ⟨a1, a2, -, a3, -⟩ := a y m.1
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (a3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) a1.le)))).trans ?_
  rw [mul_pow, mul_comm _ (EntrywiseAnalyticAt.blockMinGram D y ^ k), ← mul_assoc, mul_assoc c, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity)
    (pow_le_one₀ a1.le a2) two_ne_zero)) (norm_nonneg _)).trans (b y m.1).1) (by positivity)

theorem standard_statement (cn : ProjectiveThetaImageInvariance) (tr : HasPairedFlagTransfer) (tensor2 : ModelDimensionFormula) (gp : QuadraticFieldExtensionBound) (nm : NumericalBounds) (coordForm : EmbeddingConjugacy) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (hAuxStep2 : pairReduction) (hkLe3 : fixedPointRationalApprox) (st : UniformApproximationBound2)
    (quarterMin : BoundedCenterConfiguration) : approxByModularForm := fun η hBaseCase7 D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, hFinMod⟩ := model_bound_of_growth_and_coordinates cn tr gp st coordForm quarterMin hBaseCase7 D₀ y₀ t₀ C n
  obtain ⟨b, _, -, quarterMin⟩ := quarterMin D₀ y₀ t₀ C n
  obtain ⟨w, _, -, hAuxStep2⟩ := hAuxStep2 D₀ y₀ t₀ C n
  obtain ⟨e, hkLe3⟩ := hkLe3 n
  obtain ⟨a, -, hASpec⟩ := spreadGain_near_point tensor2 nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l b1 b2 Γ Y B v k Z f hF p T q => ?_⟩
  obtain ⟨c₁, c1, hFinMod⟩ := hFinMod D ι X t s l b1 b2
  obtain ⟨-, ⟨hy, -⟩, -, quarterMin⟩ := quarterMin D ι X t s l b1 b2
  replace hAuxStep2 := hAuxStep2 D ι X t s l b1 b2
  replace hkLe3 := hkLe3 D X l s b1.2.2.2.2.1
  replace hASpec := hASpec D l
  obtain ⟨p1, p2, hPRelation, hPowBaseLe⟩ := admissible_of_index (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have hPowBound := (Nat.pow_le_pow_left hPowBaseLe e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have hK6 : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize reindexRat ι y₀ = y at *
  have hGammaSpec := fun γ (m : γ ∈ Γ) => congruence_mem_framework inner_frame_apply_eq_matrix_sum s (v.1 m)
  obtain ⟨-, g1, g2, -, hComp10⟩ := gp D
  have hLiftIntertwiner : ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∃ α ∈ FrameworkConditions D, realSquareMatrix l * α = α * realSquareMatrix (t i) ∧ α *ᵥ y ∈ IsTrivialOn D (realSquareMatrix l) := fun i l ⟨α, m, e⟩ =>
    have e' : realSquareMatrix l * realSquareMatrix α = realSquareMatrix α * realSquareMatrix (t i) := (ratMatrixToReal_mul _ _).symm.trans ((congrArg realMatrix e).trans (ratMatrixToReal_mul _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show realSquareMatrix (t i) *ᵥ y = y from (quarterMin i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × SquareMatrix D.n ℚ // HasCompatibleGaloisLift D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, queryKey γ.1 * q.1.2 * queryKey γ.1⁻¹), compatibleLift_conj gp (v.1 γ.2) (hGammaSpec _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show queryKey 1 * _ * queryKey 1⁻¹ = _ by
        rw [inv_one, show queryKey 1 = 1 from L.cast_integral_matrix_one, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show hgZero2 ℚ (γ.1 * δ.1) * _ * hgZero2 ℚ (γ.1 * δ.1)⁻¹ =
        hgZero2 ℚ γ.1 * (hgZero2 ℚ δ.1 * _ * hgZero2 ℚ δ.1⁻¹) * hgZero2 ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.cast_integral_matrix_mul, mul_assoc])) }
  obtain ⟨u, u1, hUBound, hUSpec⟩ := hFinMod k hK6.2.1 Γ {x | IsReduced2 D (2 ^ a * Z) x} {q : Fin 2 × SquareMatrix D.n ℚ // HasCompatibleGaloisLift D B (t q.1) q.2} (·.1.1)
    (fun q => realSquareMatrix q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := hLiftIntertwiner _ _ q.2
      obtain ⟨z, -, hZRelation, hZBound⟩ := (hComp10 _ a3.1).2.2.1 x m.1
      have r := (quarterMin _).2.2.2.2 B _ q.2
      have r := (realInvolution_of_equivariant r.1 r.2.1).1
      have cm : Commute (realSquareMatrix q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [hZBound _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← hZRelation], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, cartanForm_map_one, a3⟩, hAlphaSpec⟩ := hAuxStep2 _ h h1 (hasUniformSpreadGain_mono_bound h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, cartanForm_map_one.trans p1, a3⟩, e⟩, rfl, _, a2, (ratMatrixToReal_mul _ _).symm.trans ((congrArg realMatrix e).trans
        (ratMatrixToReal_mul _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (domainPairMatrix_nonneg h2.1 _)).trans (hAlphaSpec v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q cartanForm_map_one x m d => by
      have r := fun i => (quarterMin _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, hXAuxBound, hXAuxSpec⟩ := hkLe3 ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (hasUniformSpreadGain_mono_bound (hASpec _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨hXAuxBound.1, hXAuxSpec i⟩, ?_, hXAuxBound.1, hXAuxBound.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 hK6.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(cartanForm_map_one 0).1, (cartanForm_map_one 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (cartanForm_map_one i).1.subst (motive := fun z => HasCompatibleGaloisLift D B (t z) _) (q i).2) ⟨⟨hasUniformSpreadGain_mono_bound x1.1 hPowBound, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans hPowBound, z.2⟩⟩, hXAuxSpec, h, h1, fun i => (cartanForm_map_one i).2⟩,
    fun γ m => ⟨hGammaSpec γ m, fun _ => hasUniformSpreadGain_congruence (v.1 m), fun x n e => congrArg Subtype.val (EntrywiseAnalyticAt.P.linear_combination_not_torsion canonical_heights_holds3 dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change realMatrix (queryKey γ.1 * q.1.2 * queryKey γ.1⁻¹) * _ = _
      rw [ratMatrixToReal_mul, ratMatrixToReal_mul, realMatrix_intCast, realMatrix_intCast, mul_assoc, (cast_integral_matrix_inv_products γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := hLiftIntertwiner _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, coefficientSpace_of_bounded cn u1 hUBound, fun x m => (hUBound x m).1.trans (Nat.cast_le.2 hK6.2.2), fun i l m x n z => hUSpec ⟨(i, l), m⟩ x n fun _ => hASpec _ _ _ z⟩

end PureShimura2.ModularFunctionBounds.Std
