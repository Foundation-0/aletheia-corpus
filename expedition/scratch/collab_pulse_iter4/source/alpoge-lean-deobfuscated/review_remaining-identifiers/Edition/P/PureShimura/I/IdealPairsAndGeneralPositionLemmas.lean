/- Reading edition
Introduces subring and ideal pairs for congruence bookkeeping, proves matrix casting and
adjoint membership lemmas, establishes a general-position lattice generation bound, and
relates adjoint operators along rational affine maps.
-/

import P.PureShimura.C.CongruenceSubgroupLevelArithmetic
import P.Siegel.T.ThetaRootsOfUnityAlgebraicity
import P.Siegel.P.PolynomialBoundedFunctionsAndValuations
import P.PureShimura.T.TorusEigenbasesAndDiagonalTorsion
import P.PureShimura.I.IntegralSubalgebraEmbedding
import P.PureShimura.C.CongruenceReductionAndTraceArguments
import P.PureShimura.F.FixedFormForcesIdentityEndomorphism
import P.PureShimura.K.KillingOrthogonalComplementsAndProjections
import P.PureShimura.G.GraphSubspacesOfProductData
import P.PureShimura.C.ComplexifiedProjectionProperties
import P.PureShimura.L.LimitFixedSubfields
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples
import P.Siegel.C.ComplexAutomorphismToolkit

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.GeneralPos
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds
open PureShimura2.LT.A (B bracket_apply domainActionMatrix intToComplex int_cast_ad_mulVec action_mul6 domainActionMatrix_single rat_cast_ad_mulVec ofReal_mem_rationalSpan_iff)
open PureShimura2.normProduct.RealRootApproximation (degreeBlock_le_iff2 cast_mem_complexSpan_iff bracket_mem_of_complexSpan reindexRat)
open PureShimura2.LinearGroup (weights5 queryKey int_cast_mulVec_rat intCastVec_injective exists_common_denominator_vec exists_common_denominator_matrix IsKilledByAd GaloisCorrespondence2 Pair UniformPowerComparison shiftedVertexProduct prob congr_refl2)
open PureShimura2.LinearGroup.SubmoduleModel (intMatrixToRat_mul int_cast_ad_eq_rational_ad)
open PureShimura2.normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace ratMatrixToComplex)
open PureShimura2.Top.U (ratCastMatrix_mulVec)

variable {n m N p : ℕ} {L : LieLattice2 n}
section
variable {P : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, Place2 p → Prop}
theorem valData_of_large_primes (h : ForAlmostAllPrimes P) : HasBoundedProjectiveCoords fun p v => P p v.V := h.imp fun _ a => ⟨a.1, fun p b c V d _ => a.2 p b c V d⟩
theorem valData_mono_imp (h : HasBoundedProjectiveCoords R) (k : ∀ p v, p.Prime → R p v → R' p v) : HasBoundedProjectiveCoords R' :=
  h.imp fun _ a => ⟨a.1, fun p b c V d l => k p _ b (a.2 p b c V d l)⟩
theorem valData_and (h : HasBoundedProjectiveCoords R) (k : HasBoundedProjectiveCoords R') : HasBoundedProjectiveCoords fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem valData_forall {ι : Type} [Finite ι] {R : ι → ∀ p, Place2 p → Prop} (h : ∀ i, HasBoundedProjectiveCoords (R i)) : HasBoundedProjectiveCoords fun p v => ∀ i, R i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem valData_coprime (h : 0 < N) : HasBoundedProjectiveCoords fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem valuation_natCast_eq_one_of_coprime4 {v : Place2 p} (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  Siegel2.uniformHeightOrSubspace.AnalyticRigidity.valuation_natCast_eq_one6 v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem valData_mem {c : ℂ} (h : IsAlgebraic ℚ c) : HasBoundedProjectiveCoords fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine valData_mono_imp (valData_coprime (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (Siegel2.ValuationGaloisDescent.integers_mem_valuationSubring v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, valuation_natCast_eq_one_of_coprime4 a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem splitData_forall {ι : Type} [Finite ι] {R : ι → ∀ p, Place2 p → Prop} (h : ∀ i, FunctionalTranscendence (R i)) (k : HasBoundedProjectiveCoords R') {Q : ∀ p, Place2 p → Prop}
    (q : ∀ p v, p.Prime → (∀ i, R i p v) → R' p v → Q p v) : FunctionalTranscendence Q := by
  choose K f a using h
  exact ⟨⨆ i, K i, inferInstance, valData_mono_imp (valData_and (valData_forall a) k) fun p v b c s =>
    q p v b (fun i => c.1 i fun x t => s x (le_iSup K i t)) c.2⟩
end
theorem rat_cast_int_matrix_mulVec (A B : SquareMatrix n ℚ) : ratMatrixToComplex (A * B) = ratMatrixToComplex A * ratMatrixToComplex B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem ratMatrixCast_sub (A B : SquareMatrix n ℚ) : ratMatrixToComplex (A - B) = ratMatrixToComplex A - ratMatrixToComplex B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem rat_cast_single_one : ratMatrixToComplex (1 : SquareMatrix n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem one_entry_mem (O : Subring ℂ) (i j : Fin n) : (1 : SquareMatrix n ℂ) i j ∈ O := by by_cases q : i = j <;> simp [one_apply, q]
def isPrimrecApproximation (D : Datum2) (x : Vec2 D.n ℂ) : Prop := ∀ y ∈ D.X, D.complexAdjoint y *ᵥ x = 0
theorem liftArgumentPerm {y : Vec2 n ℂ} (h : ad L ℂ y ^ 3 = -ad L ℂ y) {a b : ℂ} (e : a ^ 2 + b ^ 2 = 2 * b) :
    harm L (1 + a • ad L ℂ y + b • ad L ℂ y ^ 2) := fun x => by
  have g1 := scaled_pair_bound_of_family_equation h x
  have g2 := scaled_pair_bound_of_coordinate_change h x
  simp only [add_mulVec, one_mulVec, smul_mulVec, pow_two, pow_three, ← mulVec_mulVec, ad_add, ad_smul, ad_bracket_eq_commutator, mul_assoc] at h g1 g2 ⊢
  generalize ad L ℂ y = A at *
  generalize ad L ℂ x = X at *
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, h, g1, g2, mul_neg]
  match_scalars <;> first | ring1 | linear_combination e | linear_combination -e

theorem exists_int_retraction (U : RationalSubspace n) : ∃ P : SquareMatrix n ℤ, ∀ x, queryKey P *ᵥ x ∈ U ∧ (x ∈ U → queryKey P *ᵥ x = x) := by
  let f : Vec2 n ℤ →ₗ[ℤ] Vec2 n ℚ ⧸ U := U.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft (Fin n)
  have k : ∀ a, f.rangeRestrict a = 0 ↔ matrixCentralizer a ∈ U := fun a => Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero U)
  have : IsAddTorsionFree (Vec2 n ℚ ⧸ U) := .of_isTorsionFree ℚ _
  obtain ⟨s, e⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun x => ?_⟩
  obtain ⟨d, a, -, d0, q, -⟩ := exists_common_denominator_vec x x
  have d1 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← U.smul_mem_iff d1, ← U.smul_mem_iff (x := x) d1, ← LinearGroup.evaluation_eq_and_mem_of_height_bounds d0, ← mulVec_smul, ← q, ← int_cast_mulVec_rat, ← k, ← k,
    LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  exact ⟨sub_eq_zero.2 (LinearMap.congr_fun e _).symm, fun z => by rw [z, map_zero, sub_zero]; rfl⟩

structure RingIdealPair where
  O : Subring ℂ
  I : AddSubgroup ℂ
  mul : ∀ a ∈ O, ∀ b ∈ I, a * b ∈ I
  le : ∀ a ∈ I, a ∈ O
def idealOfPrime (O : Subring ℂ) (π : ℕ) : RingIdealPair := ⟨O, O.toAddSubgroup.map (AddMonoidHom.mulLeft (π : ℂ)),
  by rintro a u _ ⟨w, v, rfl⟩; exact ⟨a * w, O.mul_mem u v, mul_left_comm _ _ _⟩, by rintro _ ⟨w, v, rfl⟩; exact mul_mem (natCast_mem O π) v⟩
def hMax2 (V : ValuationSubring ℂ) : RingIdealPair := ⟨V.toSubring, ⟨⟨⟨{a | V.valuation a < 1}, fun u v => V.valuation.map_add_lt u v⟩, by simp⟩,
  fun u => by simpa using u⟩, fun a u b v => (map_mul V.valuation a b).trans_lt
    ((mul_le_of_le_one_left' ((V.valuation_le_one_iff a).2 u)).trans_lt v), fun a u => (V.valuation_le_one_iff a).1 (le_of_lt u)⟩
def intAdjoinInvPrime (p : ℕ) : Subring ℂ where
  carrier := {a | ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * a = z}
  mul_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, z * w, by rw [Int.cast_mul, ← e, ← f]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, p ^ l * z + p ^ k * w, by push_cast; rw [← e, ← f]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨k, z, e⟩ => ⟨k, -z, by rw [Int.cast_neg, ← e, mul_neg]⟩
theorem congr_iff_diff_mem_ideal (p0 : p ≠ 0) {α β : SquareMatrix n ℚ} : Eqv p N α β ↔ ∀ i j, (ratMatrixToComplex α - ratMatrixToComplex β) i j ∈ (idealOfPrime (intAdjoinInvPrime p) N).I := by
  have p1 : ∀ k : ℕ, (p : ℂ) ^ k ≠ 0 := fun k => pow_ne_zero k (Nat.cast_ne_zero.2 p0)
  refine ⟨fun ⟨k, A, e⟩ i j => ⟨A i j / p ^ k, ⟨k, _, mul_div_cancel₀ _ (p1 k)⟩, ?_⟩, fun h => ?_⟩
  · show (N : ℂ) * _ = _
    rw [← mul_div_assoc, div_eq_iff (p1 k), mul_comm _ (_ ^ k)]
    simpa using (congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)).symm
  have : ∀ i j, ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * (ratMatrixToComplex α - ratMatrixToComplex β) i j = N * z := fun i j =>
    let ⟨w, ⟨k, z, e⟩, f⟩ := h i j; ⟨k, z, by rw [← f, ← e]; exact mul_left_comm _ _ _⟩
  choose k z e using this
  obtain ⟨K, b⟩ := (Set.finite_range fun x : Fin n × Fin n => k x.1 x.2).bddAbove
  refine ⟨K, of fun i j => p ^ (K - k i j) * z i j, Matrix.ext fun i j => Rat.cast_injective (α := ℂ) ?_⟩
  have := congrArg ((p : ℂ) ^ (K - k i j) * ·) (e i j)
  simp only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (b ⟨(i, j), rfl⟩)] at this
  simpa [mul_assoc, mul_left_comm] using this
theorem intToComplexMatrix_mul {k : ℕ} (A : weights5 m n ℤ) (A' : weights5 n k ℤ) : intToComplex (A * A') = intToComplex A * intToComplex A' := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem ratCast_intCast_eq_complex (A : SquareMatrix n ℤ) : ratMatrixToComplex (queryKey A) = intToComplex A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem dvd_mulVec_apply (A : weights5 m n ℤ) {x : Vec2 n ℤ} {z : ℤ} (h : ∀ i, z ∣ x i) (i) : z ∣ (A *ᵥ x) i :=
  show z ∣ ∑ j, A i j * x j from Finset.dvd_sum fun j _ => (h j).mul_left _
theorem intToComplex_intertwine {φ : weights5 n m ℤ} {δ : SquareMatrix n ℚ} {δ₁ : SquareMatrix m ℚ} (e : δ * queryKey φ = queryKey φ * δ₁) : ratMatrixToComplex δ * intToComplex φ = intToComplex φ * ratMatrixToComplex δ₁ := by
  rw [← show Top.U.hqMem3 ℂ (queryKey φ) = intToComplex φ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact (Top.U.castMatrix_mul6 δ _).symm.trans ((congrArg (Top.U.hqMem3 ℂ) e).trans (Top.U.castMatrix_mul6 _ δ₁))
theorem castVec_zsmul (k : ℤ) (a : Vec2 n ℤ) : matrixCentralizer (k • a) = (k : ℚ) • matrixCentralizer a := funext fun _ => Int.cast_mul _ _
def hom_isSaturated (W : Submodule ℤ (Vec2 n ℤ)) : RationalSubspace n where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∃ a ∈ W, matrixCentralizer a = (d : ℚ) • x}
  add_mem' := by
    rintro x y ⟨d, d0, a, u, e⟩ ⟨d', d1, a', u', e'⟩
    refine ⟨d * d', mul_pos d0 d1, (d' : ℤ) • a + (d : ℤ) • a', add_mem (W.smul_mem _ u) (W.smul_mem _ u'), ?_⟩
    rw [show matrixCentralizer ((d' : ℤ) • a + (d : ℤ) • a') = matrixCentralizer _ + matrixCentralizer _ from funext fun _ => Int.cast_add _ _, castVec_zsmul, castVec_zsmul, e, e']
    push_cast; module
  zero_mem' := ⟨1, one_pos, 0, zero_mem _, by rw [LinearGroup.cast_zero4, smul_zero]⟩
  smul_mem' := by
    rintro q x ⟨d, d0, a, u, e⟩
    exact ⟨d * q.den, mul_pos d0 q.den_pos, q.num • a, W.smul_mem _ u, by
      rw [castVec_zsmul, e, smul_smul, smul_smul, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, mul_comm]⟩
theorem complex_ad_intCast (a : Vec2 n ℤ) : intToComplex (ad L ℤ a) = ad L ℂ (domainActionMatrix a) := LinearGroup.adjoint_map_ringHom L (Int.castRingHom ℂ) a
theorem castVec_intToComplex (a : Vec2 n ℤ) : LT.A.ratVecToComplex (matrixCentralizer a) = domainActionMatrix a := funext fun _ => Rat.cast_intCast _
theorem cast_ad_mulVec (a b : Vec2 n ℤ) : matrixCentralizer (ad L ℤ a *ᵥ b) = ad L ℚ (matrixCentralizer a) *ᵥ matrixCentralizer b :=
  (int_cast_mulVec_rat _ _).trans (congrArg (· *ᵥ matrixCentralizer b) (LinearGroup.adjoint_map_ringHom L (Int.castRingHom ℚ) a))

namespace RingIdealPair
variable (J : RingIdealPair) {A : weights5 m n ℂ} {x : Vec2 n ℂ}
theorem optionIdx (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.O :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_mem (a i j) (b j)
theorem mulVec_mem (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.I) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => J.mul _ (a i j) _ (b j)
theorem coordinateEmbedding2 (a : ∀ i j, A i j ∈ J.I) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_comm (x j) _ ▸ J.mul _ (b j) _ (a i j)
theorem hMemOpen3 (A : weights5 m n ℤ) (i j) : intToComplex A i j ∈ J.O := intCast_mem _ _
theorem ad_entry_mem_ring (b : ∀ i, x i ∈ J.O) (i j) : ad L ℂ x i j ∈ J.O := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (b k) (intCast_mem _ _)
theorem ad_entry_mem_ideal (b : ∀ i, x i ∈ J.I) (i j) : ad L ℂ x i j ∈ J.I := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => (mul_comm _ _).subst (motive := (· ∈ J.I)) (J.mul _ (intCast_mem _ (L.c k i j)) _ (b k))
variable (hN : (N : ℂ) ∈ J.I)
include hN
theorem coordWeight {z : ℤ} (h : (N : ℤ) ∣ z) : (z : ℂ) ∈ J.I := by
  obtain ⟨w, rfl⟩ := h
  rw [mul_comm, Int.cast_mul, Int.cast_natCast]; exact J.mul _ (intCast_mem _ w) _ hN
theorem congr_sub_entry_mem {A A' : weights5 m n ℤ} (h : sameValueAt N A A') (i j) : (intToComplex A - intToComplex A') i j ∈ J.I := by
  have := J.coordWeight hN (h i j); rwa [Matrix.sub_apply, Int.cast_sub] at this
theorem twisted_ad_commutator_mem_ideal {u : SquareMatrix n ℤ} (h : ∀ a, sameValueAt N (u * ad L ℤ a) (ad L ℤ (u *ᵥ a) * u)) (b : ∀ i, x i ∈ J.O) (i j) :
    (intToComplex u * ad L ℂ x - ad L ℂ (intToComplex u *ᵥ x) * intToComplex u) i j ∈ J.I := by
  let F := LinearMap.mulLeft ℂ (intToComplex u) ∘ₗ adLinear L ℂ - LinearMap.mulRight ℂ (intToComplex u) ∘ₗ adLinear L ℂ ∘ₗ (intToComplex u).mulVecLin
  show F x i j ∈ _
  rw [pi_eq_sum_univ' x, map_sum, Matrix.sum_apply]
  refine sum_mem fun k _ => ?_
  have := J.congr_sub_entry_mem hN (h (Pi.single k 1)) i j
  rw [intToComplexMatrix_mul, intToComplexMatrix_mul, complex_ad_intCast, complex_ad_intCast, action_mul6, domainActionMatrix_single] at this
  rw [map_smul]
  exact J.mul _ (b k) _ this
end RingIdealPair

variable {D D₁ : Datum2} {c : Vec2 D.n ℝ} {𝔱 U : RationalSubspace D.n}
def Good (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) (W : Submodule ℤ (Vec2 D.n ℤ)) : Prop := (∀ x ∈ W, ∀ y ∈ W, ad D.L ℤ x *ᵥ y ∈ W) ∧
  (∀ a, (∀ y ∈ D.X, IsKilledByAd D y (matrixCentralizer a)) → a ∈ W) ∧ ∀ U h x, isAdaptedTripleBlock c 𝔱 U → matrixCentralizer h ∈ 𝔱 → matrixCentralizer x ∈ U → ad D.L ℤ h *ᵥ x ∈ W
def GeneralPosition2 (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) (d : ℕ) : Prop := ∀ W, Good c 𝔱 W → ∀ i, (d : ℤ) • (Pi.single i 1 : Vec2 D.n ℤ) ∈ W
theorem gen (sp : LinearGroup.BoundedSymplecticDiagonalization) (b : IsAdaptedSelfCentralizingSubspace D c 𝔱) : ∃ d, 0 < d ∧ GeneralPosition2 c 𝔱 d := by
  let W₀ := sInf {W | Good c 𝔱 W}
  have g : Good c 𝔱 W₀ := ⟨fun x u y v => Submodule.mem_sInf.2 fun W k => k.1 x (Submodule.mem_sInf.1 u W k) y
    (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩
  have w : ∀ W, Good c 𝔱 W → W₀ ≤ W := fun W k => sInf_le k
  clear_value W₀
  let U' := hom_isSaturated W₀
  have monoElt : ∀ {d d' : ℕ} {a a' x x'}, 0 < d → 0 < d' → matrixCentralizer a = (d : ℚ) • x → matrixCentralizer a' = (d' : ℚ) • x' → ad D.L ℤ a *ᵥ a' ∈ W₀ →
      ad D.L ℚ x *ᵥ x' ∈ U' := fun d0 d1 e e' u =>
    ⟨_, mul_pos d0 d1, _, u, by rw [cast_ad_mulVec, e, e', ad_smul, smul_mulVec, mulVec_smul, smul_smul, Nat.cast_mul]⟩
  obtain ⟨⟨U₀, hComplement, ce, hUZeroSpec⟩, -⟩ := sp D
  have t : ⊤ ≤ U' := hComplement.sup_eq_top.ge.trans (sup_le ((hUZeroSpec c b.1.1).1.2 U' (fun x ⟨_, d0, a, u, e⟩ x' ⟨_, d1, a', u', e'⟩ =>
      monoElt d0 d1 e e' (g.1 a u a' u')) fun w k => by
    rw [← neg_mem_iff, ← ad_sq_on_pp_eq_neg b.1.1 k.2]
    refine Submodule.mem_comap.1 (b.2.2.trans (iSup₂_le (a := (project2 U').comap (ad D.L ℝ c).mulVecLin) fun U r x u =>
      bracket_mem_of_generators (fun h s x s' => cast_mem_realSpan ?_) c b.1.2.2 x u) (LinearMap.mem_range_self _ w) :)
    obtain ⟨d, a, a', d0, e, e'⟩ := exists_common_denominator_vec h x
    exact monoElt d0 d0 e e' (g.2.2 U a a' r (e ▸ 𝔱.smul_mem _ s) (e' ▸ U.smul_mem _ s'))) fun x u =>
      let ⟨d, a, _, d0, e, _⟩ := exists_common_denominator_vec x x; ⟨d, d0, a, g.2.1 a ((ce _).1 (e ▸ Submodule.smul_mem _ _ u)), e⟩)
  choose d d0 a u e using fun i => t (x := matrixCentralizer (Pi.single i 1)) trivial
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => d0 i, fun W k i => ?_⟩
  obtain ⟨r, q⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [q, mul_comm, Nat.cast_mul, mul_smul, ← intCastVec_injective ((e i).trans (castVec_zsmul (d i) _).symm)]
  exact W.smul_mem _ (w W k (u i))

section
variable (b : IsAdaptedSelfCentralizingSubspace D c 𝔱) (s : ∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U)
include b s
theorem exists_scaled_trace_projection {W : Submodule ℂ (Vec2 D.n ℂ)} (h0 : degreeBlock 𝔱 ≤ W) (h1 : ∀ x ∈ degreeBlock U, x ≠ 0 →
    (∀ f : SquareMatrix D.n ℂ, (∀ t ∈ degreeBlock 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) → ∃ r : ℂ, r • x = f *ᵥ x) → x ∈ W) : degreeBlock U ≤ W := fun y u => by
  obtain ⟨I, _, β, χ, e, k⟩ := TorusWeightDecomposition.exists_simultaneous_eigenbasis b.1 b.2.1
  refine LT.mem_of_basis_support_mem β fun j d => (k j).elim (@h0 _) fun z => h1 _ (TorusWeightDecomposition.representativeOrZero β (fun i f => (z i f).elim fun t g => ⟨_, _, e t, g,
    fun _ => bracket_mem_of_complexSpan (fun r r' w w' => rat_cast_ad_mulVec (L := D.L) r w ▸ cast_mem_complexSpan_iff.2 (s r r' w w')) t.2⟩) u d) (β.ne_zero j) fun f cm => ?_
  exact Submodule.mem_span_singleton.1 (LT.mem_of_basis_support_mem β fun i q => by_contra fun o =>
    (z i fun w => o (w ▸ Submodule.mem_span_singleton_self _)).elim fun t g => g (TorusWeightDecomposition.eigenvalue_eq_of_repr_ne_zero β (e t) (by
      rw [bracket_apply, mulVec_mulVec, ← cm _ t.2, ← mulVec_mulVec, ← bracket_apply, e, mulVec_smul]) q).symm)
theorem restrictedStabilizer {f : SquareMatrix D.n ℂ} (cm : ∀ t ∈ degreeBlock 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) (z : ∀ t ∈ degreeBlock 𝔱, f *ᵥ t = 0) :
    ∀ x ∈ degreeBlock U, f *ᵥ x ∈ degreeBlock U :=
  exists_scaled_trace_projection b s (W := (degreeBlock U).comap f.mulVecLin) (fun t u => (z t u).symm.subst (motive := (· ∈ degreeBlock U)) (zero_mem _)) fun _ u _ h =>
    let ⟨r, e⟩ := h f cm; e.subst (motive := (· ∈ degreeBlock U)) (Submodule.smul_mem _ r u)
variable {α : SquareMatrix D.n ℚ} (h : harm D.L α) (f : ∀ a ∈ 𝔱, α *ᵥ a = a)
include h f
omit b s in
theorem galois_level_statement_of_inputs : ∀ t ∈ degreeBlock 𝔱, (ratMatrixToComplex α - 1) *ᵥ t = 0 ∧ (ratMatrixToComplex α - 1) * ad D.L ℂ t = ad D.L ℂ t * (ratMatrixToComplex α - 1) := fun t u => by
  have e : ratMatrixToComplex α *ᵥ t = t := degreeBlock_le_iff2 (V := LinearMap.eqLocus (ratMatrixToComplex α).mulVecLin .id).2 (fun a o => (ratCastMatrix_mulVec α a).trans (congrArg _ (f a o))) u
  have : ratMatrixToComplex α * _ = ad D.L ℂ (ratMatrixToComplex α *ᵥ t) * ratMatrixToComplex α := Top.U.IsAdjointIntertwiner.splitting_map ℂ h t
  rw [sub_mulVec, e, one_mulVec, sub_self, sub_mul, mul_sub, this, e, one_mul, mul_one]
  exact ⟨rfl, rfl⟩
theorem mulVec_mem2 {x} (u : x ∈ U) : α *ᵥ x ∈ U := by
  have := add_mem (restrictedStabilizer b s (fun t u => (galois_level_statement_of_inputs h f t u).2) (fun t u => (galois_level_statement_of_inputs h f t u).1) _ (cast_mem_complexSpan_iff.2 u)) (cast_mem_complexSpan_iff.2 u)
  rw [sub_mulVec, one_mulVec, sub_add_cancel] at this
  exact cast_mem_complexSpan_iff.1 ((ratCastMatrix_mulVec α x).subst (motive := (· ∈ degreeBlock U)) this)
end

theorem fixes_of_compatible {v : Place2 p} (pp : p.Prime) (hStep16 : Nat.Coprime 3 p) (b : IsAdaptedSelfCentralizingSubspace D c 𝔱) {δ : SquareMatrix D.n ℚ} (t : IsPrimrecBoundedIndex v c 𝔱 δ) {a} (h : IsKilledByAd D c a) :
    ratMatrixToComplex δ *ᵥ LT.A.ratVecToComplex a = LT.A.ratVecToComplex a := by
  obtain ⟨⟨j, -, hm, β, -, -, i, -⟩, f, ⟨k, A, e⟩, ty⟩ := t
  let H := reindexRat (LinearMap.ker (B D.L (permutationTags c)))
  have hBlockLeKer : degreeBlock H ≤ LinearMap.ker (B D.L (permutationTags c)) := degreeBlock_le_iff2.2 fun _ u => u
  have s : ∀ t ∈ 𝔱, ∀ x ∈ H, ad D.L ℚ t *ᵥ x ∈ H := fun t u x (w : ad D.L ℂ (permutationTags c) *ᵥ LT.A.ratVecToComplex x = 0) => by
    show B D.L (permutationTags c) (LT.A.ratVecToComplex _) = 0
    rw [rat_cast_ad_mulVec, bracket_apply, bracket_apply, base_scale_input, w, show ad D.L ℂ (permutationTags c) *ᵥ LT.A.ratVecToComplex t = 0 from TorusWeightDecomposition.bilinear_eq_zero_of_mem b.2.1 (ofReal_mem_rationalSpan_iff.2 b.1.2.2) (cast_mem_complexSpan_iff.2 u), ad_zero,
      zero_mulVec, mulVec_zero, add_zero]
  obtain ⟨P, hP⟩ := exists_int_retraction H
  have hMulVecMemBlock : ∀ x, ratMatrixToComplex (queryKey P) *ᵥ x ∈ degreeBlock H := LT.A.col_mem fun j => by
    rw [← LT.A.rat_cast_single_one]; exact (ratCastMatrix_mulVec (queryKey P) _).symm.subst (motive := (· ∈ degreeBlock H)) (cast_mem_complexSpan_iff.2 (hP _).1)
  have hMulVecFixesBlock : ∀ x ∈ degreeBlock H, ratMatrixToComplex (queryKey P) *ᵥ x = x := degreeBlock_le_iff2 (V := LinearMap.eqLocus (ratMatrixToComplex (queryKey P)).mulVecLin .id).2 fun a o =>
    (ratCastMatrix_mulVec _ a).trans (congrArg _ ((hP a).2 o))
  have q : ∀ x, ratMatrixToComplex ((3 : ℚ)⁻¹ • ((δ - 1) * queryKey P)) *ᵥ x = (3 : ℂ)⁻¹ • ((ratMatrixToComplex δ - 1) *ᵥ ratMatrixToComplex (queryKey P) *ᵥ x) := fun x => by
    rw [mulVec_mulVec, ← smul_mulVec, ← rat_cast_single_one, ← ratMatrixCast_sub, ← rat_cast_int_matrix_mulVec]
    exact congrArg (· *ᵥ x) (Matrix.ext fun i j => by simp)
  have F := galois_level_statement_of_inputs hm.1 f
  have z := @TorusWeightDecomposition.small D ((3 : ℚ)⁻¹ • ((δ - 1) * queryKey P)) p (Siegel2.F.complex_automorphism_toolkit Siegel2.F.complex_extensions_and_independence) v pp k (A * P) (by
    rw [smul_comm, ← smul_mul_assoc, e, smul_mul_assoc, smul_smul]; simpa using intMatrixToRat_mul A P) fun r ⟨x, x0, w⟩ => by
    obtain rfl | hPos37 := eq_or_ne r 0
    · simp
    rw [q] at w
    have u : x ∈ degreeBlock H := (Submodule.smul_mem_iff _ hPos37).1 (w ▸ Submodule.smul_mem _ _
      (restrictedStabilizer b s (fun t u => (F t u).2) (fun t u => (F t u).1) _ (hMulVecMemBlock x)))
    rw [hMulVecFixesBlock x u, inv_smul_eq_iff₀ three_ne_zero, sub_mulVec, one_mulVec, sub_eq_iff_eq_add, smul_smul] at w
    replace w : ratMatrixToComplex δ *ᵥ x = (3 * r + 1) • x := by rw [w, add_smul, one_smul]
    have n1 := TorusWeightDecomposition.eq_one_of_unit (s := 0) b.1.1 hm.1 i x0 w ((hBlockLeKer u).trans (zero_smul _ _).symm)
    have hAtZero := ty x 0 _ x0 (by rw [ad_smul, smul_mulVec, show ad D.L ℂ (permutationTags c) *ᵥ x = 0 from hBlockLeKer u]; simp) w
    have hNormSubBound := norm_sub_le (3 * r + 1) 1
    rw [add_sub_cancel_right, n1, norm_mul, norm_one, Complex.norm_ofNat] at hNormSubBound
    have hValSubOneLeOne := (v.V.valuation_le_one_iff _).2 (sub_mem ((v.V.valuation_le_one_iff _).1 (hAtZero.trans (zpow_zero _)).le) (one_mem _))
    rw [add_sub_cancel_right, map_mul, show v.V.valuation 3 = 1 from valuation_natCast_eq_one_of_coprime4 pp hStep16, one_mul] at hValSubOneLeOne
    exact ⟨(v.V.valuation_le_one_iff _).1 hValSubOneLeOne, by linarith⟩
  have := exists_scaled_trace_projection b s (W := LinearMap.ker (ratMatrixToComplex δ - 1).mulVecLin) (fun t u => (F t u).1) (fun x u x0 k => by
    obtain ⟨r, w⟩ := k _ fun t u => (F t u).2
    have := z (b := 3⁻¹ * r) ⟨x, x0, by rw [q, hMulVecFixesBlock x u, ← w, smul_smul]⟩
    exact w.symm.trans (by rw [(mul_eq_zero.1 this).resolve_left (by norm_num), zero_smul]))
      (cast_mem_complexSpan_iff (u := a).2 ((LT.A.ofReal_ad_mulVec c (countable_algebraicClosure_rat a)).symm.trans ((congrArg permutationTags h).trans (funext fun _ => Complex.ofReal_zero))))
  rwa [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at this

def IsAdCompatible (D : Datum2) (E : SquareMatrix D.n ℂ) : Prop := E * E = E ∧ ∀ x, E * ad D.L ℂ x = ad D.L ℂ (E *ᵥ x) ∧ ad D.L ℂ x * E = ad D.L ℂ (E *ᵥ x)
theorem consequence_of_common_and_shared (D : Datum2) : ∃ E, IsAdCompatible D E ∧ (∀ x, isPrimrecApproximation D x ↔ E *ᵥ x = x) ∧ HasBoundedProjectiveCoords fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, hESpec, al, -⟩ := scaleFactor5.SpanProjection.algebraicIdempotentExists_of_approximatingTranslate scaleFactor5.LimitFixedSubfields.approximatingTranslateExists D
  obtain ⟨sq, hSqSpec, -⟩ := scaleFactor5.SpanProjection.flip_conjugate_holds D e hESpec
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have intToComplex_intertwine : ∀ y, r e *ᵥ permutationTags y = permutationTags (e *ᵥ y) := fun y => (complexify_mulVec2 e y).symm
  replace hSqSpec : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := hSqSpec
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, ad_sub, (hSqSpec x).1, (hSqSpec x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    valData_mono_imp (valData_forall fun i => valData_forall fun j => valData_mem ((al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))) fun p v _ h i j =>
      sub_mem (one_entry_mem v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => eq_zero_of_ad_eq_zero D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [Datum2.complexAdjoint, ← hESpec.1 y t, ← intToComplex_intertwine, ← (hSqSpec _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (hSqSpec x).2, ← mulVec_mulVec, show (Pi.single i 1 : Vec2 D.n ℂ) = permutationTags (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [permutationTags, q], intToComplex_intertwine, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 (h y t))) (hESpec.2 _).1

theorem scaled_sub_mul_mem_ideal_of_generalPosition (J : RingIdealPair) (b : IsAdaptedSelfCentralizingSubspace D c 𝔱) {d : ℕ} (G : GeneralPosition2 c 𝔱 d) {u : SquareMatrix D.n ℤ} (hN : (N : ℂ) ∈ J.I)
    (wf : ∀ a, sameValueAt N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧ ((∀ y ∈ D.X, IsKilledByAd D y (matrixCentralizer a)) → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i))
    {g E : SquareMatrix D.n ℂ} (hg : harm D.L g) (ce : IsAdCompatible D E) (hEntriesMem2 : ∀ i j, E i j ∈ J.O)
    (fx : ∀ a, (∀ y ∈ D.X, IsKilledByAd D y (matrixCentralizer a)) → E *ᵥ domainActionMatrix a = domainActionMatrix a ∧ g *ᵥ domainActionMatrix a = domainActionMatrix a)
    (ignoreExtra : ∀ U, isAdaptedTripleBlock c 𝔱 U → ∀ x ∈ degreeBlock U, (∀ i, x i ∈ J.O) → E *ᵥ x = x → ∀ i, ((g - intToComplex u) *ᵥ x) i ∈ J.I) (i j) :
    d * ((g - intToComplex u) * E) i j ∈ J.I := by
  let W : Submodule ℤ (Vec2 D.n ℤ) := (Submodule.pi .univ fun _ => AddSubgroup.toIntSubmodule J.I).comap
    (((g - intToComplex u) * E).mulVecLin.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℂ).compLeft _)
  have w : ∀ a, a ∈ W ↔ ∀ i, ((g - intToComplex u) *ᵥ E *ᵥ domainActionMatrix a) i ∈ J.I := fun a => by
    rw [mulVec_mulVec]; exact ⟨fun h i => h i trivial, fun h i _ => h i⟩
  have o : ∀ a i, (E *ᵥ domainActionMatrix a) i ∈ J.O := fun a => J.optionIdx hEntriesMem2 fun _ => intCast_mem _ _
  have hE : harm D.L E := fun x => by rw [← (ce.2 x).2, mul_assoc, ce.1, (ce.2 x).1, (ce.2 x).2]
  have := (w _).1 (G W ⟨fun x r y s => (w _).2 fun i => ?_, fun a r => (w _).2 fun i => ?_, fun U h x r s t => (w _).2
    (ignoreExtra U r _ ?_ (o _) (by rw [mulVec_mulVec, ce.1]))⟩ j) i
  · rwa [show domainActionMatrix ((d : ℤ) • Pi.single j 1) = (d : ℂ) • domainActionMatrix (Pi.single j 1) from funext fun _ => by simp [domainActionMatrix], domainActionMatrix_single, mulVec_mulVec,
      mulVec_smul, mulVec_single_one] at this
  · rw [w] at r s
    have hAtX := o x
    have hAtY := o y
    rw [int_cast_ad_mulVec, bracket_apply, hE.monoElt]
    generalize E *ᵥ domainActionMatrix x = X at *
    generalize E *ᵥ domainActionMatrix y = Y at *
    have gy : ∀ i, (g *ᵥ Y) i ∈ J.O := fun i => by
      simpa [sub_mulVec] using add_mem (J.le _ (s i)) (J.optionIdx (J.hMemOpen3 u) hAtY i)
    rw [show (g - intToComplex u) *ᵥ ad D.L ℂ X *ᵥ Y = ad D.L ℂ ((g - intToComplex u) *ᵥ X) *ᵥ g *ᵥ Y + ad D.L ℂ (intToComplex u *ᵥ X) *ᵥ (g - intToComplex u) *ᵥ Y -
      (intToComplex u * ad D.L ℂ X - ad D.L ℂ (intToComplex u *ᵥ X) * intToComplex u) *ᵥ Y by
        simp only [sub_mulVec, hg.monoElt, ad_sub, mulVec_sub, ← mulVec_mulVec]; abel]
    exact sub_mem (add_mem (J.coordinateEmbedding2 (J.ad_entry_mem_ideal r) gy i) (J.mulVec_mem (J.ad_entry_mem_ring (J.optionIdx (J.hMemOpen3 u) hAtX)) s i)) (J.coordinateEmbedding2 (J.twisted_ad_commutator_mem_ideal hN (fun a => (wf a).1) hAtX) hAtY i)
  · rw [(fx a r).1, sub_mulVec, (fx a r).2, ← action_mul6]
    simpa [domainActionMatrix] using neg_mem (J.coordWeight hN ((wf a).2 r i))
  · have k := castVec_intToComplex h ▸ cast_mem_complexSpan_iff.2 s
    rw [int_cast_ad_mulVec, bracket_apply, mulVec_mulVec]
    exact restrictedStabilizer b r.2.1 (fun t q => by
      have := (ad_bracket_eq_commutator (L := D.L) (domainActionMatrix h) t).symm
      rw [show ad D.L ℂ (domainActionMatrix h) *ᵥ t = 0 from TorusWeightDecomposition.bilinear_eq_zero_of_mem b.2.1 k q, ad_zero, sub_eq_zero] at this
      rw [mul_assoc, this, ← mul_assoc, (ce.2 t).1, ← (ce.2 t).2, mul_assoc]) (fun t q => by
      rw [← mulVec_mulVec, show ad D.L ℂ (domainActionMatrix h) *ᵥ t = 0 from TorusWeightDecomposition.bilinear_eq_zero_of_mem b.2.1 k q, mulVec_zero]) _ (castVec_intToComplex x ▸ cast_mem_complexSpan_iff.2 t)

theorem mul_eq_smul_one_of_reverse (overflow_le_bucket_capacity : F.SpecialLieStructure) (height_bound_of_offdiag : LinearGroup.MinimalLieDomainGaloisTransport) {T₁ : GaloisCorrespondence2 D₁} {T : GaloisCorrespondence2 D} (p : Pair T₁ T) {U : RationalSubspace D₁.n} {α : weights5 D.n D₁.n ℚ} {y₁ y σ u u₁}
    (progression2 : UniformPowerComparison D₁ D U α y₁ y) (m₁ : T₁.GaloisCompatibleData σ y₁ y₁ u₁) (m : T.GaloisCompatibleData σ y y u) (hN : 0 < N) {a A} (h : matrixCentralizer a ∈ U) (q : matrixCentralizer A = α *ᵥ matrixCentralizer a) :
    ∃ b A', matrixCentralizer b ∈ U ∧ matrixCentralizer A' = α *ᵥ matrixCentralizer b ∧ (∀ i, (N : ℤ) ∣ (u₁ N *ᵥ a - b) i) ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i := by
  obtain ⟨E, e, P, hEmbeddingInput, hPSpec, co⟩ := p
  obtain ⟨G, hGSpec⟩ := (LinearGroup.isChartPlace.productCompatibility_holds D₁ D E e hEmbeddingInput).1 U α
  obtain ⟨b, hBMem, hBSpec⟩ := LinearGroup.CoordinateAgreement.integer_steps_of_galois_flat LinearGroup.hCombined3 overflow_le_bucket_capacity LinearGroup.inverse_matching_holds LinearGroup.k height_bound_of_offdiag co ((hPSpec σ _ _ fun N => shiftedVertexProduct e (u₁ N) (u N)).2
    ⟨_, _, _, _, _, _, m₁, m, rfl, rfl, fun _ _ => congr_refl2⟩) ((((LinearGroup.isChartPlace.productCompatibility_holds D₁ D E e hEmbeddingInput).2.2 _ _ G hGSpec).2.2 _ _).2 progression2) N hN (prob e a A)
    ((hGSpec _).2 ⟨matrixCentralizer a, h, by rw [← q]; exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [prob, matrixCentralizer]⟩)
  obtain ⟨x, hXMem, hx⟩ := (hGSpec _).1 hBMem
  obtain rfl : matrixCentralizer (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [prob])
  exact ⟨_, fun i => b (e (.inr i)), hXMem, funext fun i => (congrFun hx _).trans (by simp [prob]),
    fun i => by simpa [LinearGroup.shiftedVertexProduct, prob, mulVec, dotProduct, ← e.sum_comp] using hBSpec (e (.inl i)),
    fun i => by simpa [LinearGroup.shiftedVertexProduct, prob, mulVec, dotProduct, ← e.sum_comp] using hBSpec (e (.inr i))⟩
theorem ad_affine_intertwine {α : weights5 D.n D₁.n ℚ} {z} (l : Top.HasCompatibleGaloisLift D₁ D α z) (y) : ad D.L ℝ (realMatrix α *ᵥ y + z) * realMatrix α = realMatrix α * ad D₁.L ℝ y := by
  rw [ad_add, Matrix.add_mul, l.lieCenter.1, add_zero]; exact (Top.U.IsAdjointIntertwiner.splitting_map ℝ l.lie y).symm
theorem poly_indep_of_linear_indep {α : weights5 D.n D₁.n ℚ} {z y} {U : RationalSubspace D₁.n} (l : Top.HasCompatibleGaloisLift D₁ D α z) (t : D₁.IsMinimalLie U y) : UniformPowerComparison D₁ D U α y (realMatrix α *ᵥ y + z) :=
  ⟨t, l.mem y t.1.1, fun x _ => ⟨fun x' _ => by rw [mulVec_mulVec, l.lie, mulVec_mulVec],
    by rw [← realMatrix_mulVec_cast, mulVec_mulVec, ad_affine_intertwine l, mulVec_mulVec]⟩⟩

end PureShimura2.Lattice3.GeneralPos
