/- Reading edition
Proves cancellation and casting facts for injective integer matrices and shows a
self-derived rational subalgebra embeds integrally into a new Lie algebra whose base point
accounts for the original.
-/

import P.PureShimura.K.KillingOrthogonalityReductions
import P.PureShimura.P.ProfiniteLimitsOfIntegerSequences
import P.PureShimura.A.AnalyticCurvesInClosedSubsets
import P.PureShimura.S.SpectralCalculusForQSymmetricMatrices

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Top.KernelBound
open Module Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.CoordinateAgreement

variable {n m : ℕ}
theorem cancel_left_of_injective {R : Type} [CommRing R] {φ : weights5 n m R} (h : Function.Injective φ.mulVec) {A B : SquareMatrix m R} (e : φ * A = φ * B) :
    A = B := ext_iff_mulVec.2 fun v => h (by rw [mulVec_mulVec, e, mulVec_mulVec])

theorem lieHom_cast {L : LieLattice2 n} {L' : LieLattice2 m} {φ : weights5 n m ℤ} (h : ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ) (R : Type)
    [CommRing R] (x : Vec2 m R) :
    φ.map (Int.cast : ℤ → R) * ad L' R x = ad L R (φ.map Int.cast *ᵥ x) * φ.map (Int.cast : ℤ → R) := by
  have e : ∀ i, φ.map (Int.cast : ℤ → R) * adLinear L' R (Pi.single i 1) =
      adLinear L R (φ.map Int.cast *ᵥ Pi.single i 1) * φ.map (Int.cast : ℤ → R) := fun i => by
    have := congrArg (·.map (Int.castRingHom R)) (h (Pi.single i 1))
    simp only [Matrix.map_mul, negStep.ad_map_ringHom] at this
    have s : Int.castRingHom R ∘ (Pi.single i 1 : Vec2 m ℤ) = Pi.single i 1 := funext fun k => by simp [Pi.single_apply]
    rw [s, show Int.castRingHom R ∘ (φ *ᵥ Pi.single i 1) = φ.map Int.cast *ᵥ Pi.single i 1 from funext fun k => by simp] at this
    exact this
  rw [ad_eq_ad_linear, ad_eq_ad_linear, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, e]

theorem localShiftPoint {D : Datum2} {U : RationalSubspace D.n} (h : D.Sub U) : ∃ (m : ℕ) (L : LieLattice2 m) (φ : weights5 D.n m ℤ), Function.Injective φ.mulVec ∧
    (∀ x, φ * ad L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) ∧ ∀ x, matrixCentralizer x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁ := by
  let ι : Vec2 D.n ℤ →ₗ[ℤ] Vec2 D.n ℚ := ((Int.castAddHom ℚ).compLeft (Fin D.n)).toIntLinearMap
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin D.n)) ((U.restrictScalars ℤ).comap ι)
  obtain ⟨φ, hφ⟩ : ∃ φ : weights5 D.n m ℤ, ∀ x, φ *ᵥ x = (b.equivFun.symm x).1 := ⟨Matrix.of fun i j => (b j).1 i, fun x =>
    funext fun i => by simp [mulVec, dotProduct, mul_comm]⟩
  have inj : Function.Injective φ.mulVec := fun x y e => b.equivFun.symm.injective (Subtype.ext (by rw [← hφ, e, hφ]))
  have la : ∀ x, matrixCentralizer x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁ := fun x => ⟨fun a => ⟨b.equivFun ⟨x, a⟩, by
    rw [hφ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [e, hφ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la (ad D.L ℤ (φ *ᵥ Pi.single i 1) *ᵥ φ *ᵥ Pi.single j 1)).1
    ((congrArg (· ∈ U) (negStep.map_ad_mulVec D.L (Int.castRingHom ℚ) _ _)).mp (h _ ((la _).2 ⟨_, rfl⟩) _ ((la _).2 ⟨_, rfl⟩)))
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin m → SquareMatrix m ℤ, (∀ i k j, c i k j = w i j k) ∧
      ∀ i, φ * c i = ad D.L ℤ (φ *ᵥ Pi.single i 1) * φ := ⟨fun i => Matrix.of fun k j => w i j k, fun _ _ _ => rfl,
    fun i => Matrix.ext fun p j => (congrFun (hw i j) p).symm.trans (by rw [mulVec_mulVec, mulVec_single_one]; rfl)⟩
  have hPhiIntertwinesAd : ∀ x : Vec2 m ℤ, φ * ∑ i, x i • c i = ad D.L ℤ (φ *ᵥ x) * φ := fun x => by
    rw [congrArg φ.mulVec (pi_eq_sum_univ' x)]
    simp only [ad_eq_ad_linear, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  refine ⟨m, ⟨c, fun i j k => ?_, fun i j => cancel_left_of_injective inj ?_⟩, φ, inj, hPhiIntertwinesAd, la⟩
  · rw [c1, c1]
    exact congrFun (inj (show φ *ᵥ w i j = φ *ᵥ -w j i by rw [mulVec_neg, ← hw, ← hw, ad_mul_vec_antisymm])) k
  · simp only [c1]
    rw [hPhiIntertwinesAd, ← hw, ad_bracket_eq_commutator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc,
      Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]

theorem trace_mul_neg {Q A B : SquareMatrix n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := exists_simultaneous_diagonalization4 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul, ← mul_one (Aᵀ * _), ← i', ← mul_assoc _ P', mul_assoc Aᵀ, e, neg_mul, mul_neg, neg_neg,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, t, one_mul]
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    rw [← one_mul A, ← mul_one A, ← i, mul_assoc, ← mul_assoc A, ← mul_assoc P', ← mul_assoc P', e, zero_mul, mul_zero])
  rw [← mul_one (A * B), ← mul_one A, ← i, ← mul_assoc _ P P', trace_mul_comm,
    show P' * (A * (P * P') * B * P) = P' * A * P * (P' * B * P) by simp only [mul_assoc], b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)

theorem ker_ratCast_eq_bot {φ : weights5 n m ℤ} (h : Function.Injective φ.mulVec) : LinearMap.ker (queryKey φ).mulVecLin = ⊥ :=
  le_bot_iff.1 fun x (e : queryKey φ *ᵥ x = 0) => by
    obtain ⟨d, A, -, d0, a, -⟩ := exists_common_denominator_vec x x
    obtain rfl : A = 0 := h (intCastVec_injective (by rw [int_cast_mulVec_rat, a, mulVec_smul, e, smul_zero, mulVec_zero, cast_zero4]))
    exact (evaluation_eq_and_mem_of_height_bounds d0).1 (a.symm.trans (cast_zero4.trans (smul_zero _).symm))
theorem injective_realCast_of_ker {α : weights5 n m ℚ} (h : LinearMap.ker α.mulVecLin = ⊥) : Function.Injective (realMatrix α).mulVec :=
  (injective_iff_map_eq_zero (realMatrix α).mulVecLin).2 fun x (e : realMatrix α *ᵥ x = 0) =>
    negStep.eq_zero_of_mem_reduce_bot (h ▸ (mem_realSpan_comap_iff (U' := ⊥)).2 (e ▸ zero_mem _))
theorem realCast_intToRat (φ : weights5 n m ℤ) : realMatrix (queryKey φ) = φ.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem eq_map_of_mem_iff {U : RationalSubspace n} {φ : weights5 n m ℤ} (h : ∀ x, matrixCentralizer x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) : U = Submodule.map (queryKey φ).mulVecLin ⊤ := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨d, A, -, d0, a, -⟩ := exists_common_denominator_vec x x
    obtain ⟨B, rfl⟩ := (h A).1 (a ▸ U.smul_mem _ hx)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ) ≠ 0), ← a, int_cast_mulVec_rat]
    exact ⟨_, trivial, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    obtain ⟨d, A, -, d0, a, -⟩ := exists_common_denominator_vec x x
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ) ≠ 0), ← map_smul, ← a, mulVecLin_apply, ← int_cast_mulVec_rat]
    exact (h _).2 ⟨A, rfl⟩

theorem eq_zero_of_mem_and_center (sp : BoundedSymplecticDiagonalization) {D : Datum2} {U : RationalSubspace D.n} {y x : Vec2 D.n ℝ} (h : D.TorsionMatrixCompatibility U y) (d : D.shiftDerivation U = U) (a : x ∈ project2 U)
    (b : x ∈ project2 (D.lieCenter U)) : x = 0 := by_contra fun ne => by
  have p := (PrimeFiltrationFamily.twisted_killing_posDef h.1).dotProduct_mulVec_pos ne
  rw [star_trivial, PrimeFiltrationFamily.twisted_killing_pairing_eq, killing_symm, show _ ⬝ᵥ _ = _ from ((sp D).2 y h.1).2.2 U d _ (PrimeFiltrationFamily.involution_mulVec_mem_real_span h a) x b, neg_zero] at p
  exact p.false

theorem exists_sub_domain_embedding (overflow_le_bucket_capacity : F.SpecialLieStructure) (sp : BoundedSymplecticDiagonalization) {D : Datum2} {U : RationalSubspace D.n} {y : Vec2 D.n ℝ} (h : D.TorsionMatrixCompatibility U y) (d : D.shiftDerivation U = U) :
    ∃ (D₁ : Datum2) (φ : weights5 D.n D₁.n ℤ), Function.Injective φ.mulVec ∧ (∀ x, φ * ad D₁.L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) ∧
      (∀ x, matrixCentralizer x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) ∧ ad D.L ℝ (y - φ.map Int.cast *ᵥ D₁.y₀) * φ.map (Int.cast : ℤ → ℝ) = 0 := by
  obtain ⟨m, L, φ, inj, hom, la⟩ := localShiftPoint h.2.1
  have ir := injective_realCast_of_ker (ker_ratCast_eq_bot inj)
  have hMemIffMulVec : ∀ x, x ∈ project2 U ↔ ∃ z, realMatrix (queryKey φ) *ᵥ z = x := fun x => by
    rw [eq_map_of_mem_iff la, map_real_span_mem]
    exact exists_congr fun z => and_iff_right mem_realSpan_top
  have hr := lieHom_cast hom ℝ
  rw [realCast_intToRat] at ir hMemIffMulVec
  obtain ⟨a, a1, a2⟩ := (overflow_le_bucket_capacity D U y h).2.2.1
  obtain ⟨y₁, rfl⟩ := (hMemIffMulVec a).1 a1
  have z : ad D.L ℝ (y - φ.map Int.cast *ᵥ y₁) * φ.map (Int.cast : ℤ → ℝ) = 0 := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, ad_mul_vec_antisymm, mem_realSpan_centralizer_iff.1 a2 _ ((hMemIffMulVec _).2 ⟨v, rfl⟩), neg_zero, zero_mulVec]
  refine ⟨⟨m, L, y₁, ?_⟩, φ, inj, hom, la, z⟩
  generalize φ.map (Int.cast : ℤ → ℝ) = Φ at *
  have e : Φ * ad L ℝ y₁ = ad D.L ℝ y * Φ := by rwa [ad_sub, Matrix.sub_mul, sub_eq_zero, ← hr, eq_comm] at z
  have e' : ∀ A : SquareMatrix m ℝ, Φ * (ad L ℝ y₁ * A) = ad D.L ℝ y * (Φ * A) := fun A => by
    rw [← Matrix.mul_assoc, e, Matrix.mul_assoc]
  have hPhiProperty := (PrimeFiltrationFamily.mem_period_points_of_mem_domain h.1).1
  have hPhiIntertwines : Φ * twistMatrix L y₁ = twistMatrix D.L y * Φ := by
    rw [twistMatrix, twistMatrix, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e', e, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  refine ⟨cancel_left_of_injective ir (by rw [pow_three, e', e', Matrix.mul_neg, e, ← Matrix.neg_mul, ← hPhiProperty, pow_three, Matrix.mul_assoc,
    Matrix.mul_assoc]), .of_dotProduct_mulVec_pos ?_ fun x x0 => ?_⟩
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_neg, transpose_mul, killing_matrix_transpose, transpose_add, transpose_one, transpose_smul, sq, transpose_mul, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, ad_transpose_killing, mul_neg, ← mul_assoc, ad_transpose_killing, neg_mul, neg_neg, one_mul,
      mul_one, mul_assoc]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, killing_eq_trace_ad_mul, neg_pos]
    refine trace_mul_neg ((PrimeFiltrationFamily.twisted_killing_posDef h.1).conjTranspose_mul_mul_same ir) ?_ fun e0 => x0 (ir ((eq_zero_of_mem_and_center sp h d ((hMemIffMulVec _).2 ⟨x, rfl⟩)
      (mem_realSpan_centralizer_iff.2 fun w hw => ?_)).trans (mulVec_zero _).symm))
    · have t := isAut_involution hPhiProperty (twistMatrix D.L y *ᵥ Φ *ᵥ x)
      rw [mulVec_mulVec _ (twistMatrix D.L y) (twistMatrix D.L y), involution_mul_self hPhiProperty, one_mulVec] at t
      change _ = -(_ * ad L ℝ (twistMatrix L y₁ *ᵥ x))
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc _ Φ, hr, mulVec_mulVec, hPhiIntertwines, ← mulVec_mulVec,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hr, transpose_mul, show D.twistedKillingForm y = -(killingMatrix2 D.L ℝ * twistMatrix D.L y) from rfl,
        ← Matrix.mul_assoc, Matrix.mul_assoc Φᵀ, Matrix.mul_assoc Φᵀ (-_), neg_mul, mul_assoc (killingMatrix2 D.L ℝ), t, mul_neg,
        ← mul_assoc, ad_transpose_killing, neg_mul, mul_assoc (killingMatrix2 D.L ℝ), Matrix.mul_neg Φᵀ (-_), Matrix.neg_mul]
    · obtain ⟨v, rfl⟩ := (hMemIffMulVec w).1 hw
      rw [ad_mul_vec_antisymm, mulVec_mulVec, ← hr, e0, Matrix.mul_zero, zero_mulVec, neg_zero]

end PureShimura2.Top.KernelBound
