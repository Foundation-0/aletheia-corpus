/- Reading edition
Propagates entrywise iterated height bounds through matrix algebra, bounds adjoint and
Killing matrices, and produces bounded constants comparing trace and square quadratic
forms with positive definite ones.
-/

import P.PureShimura.R.RationalFunctionalsAndRepresentationMaps
import P.PureShimura.I.IntertwinerSubalgebraCyclicSpans
import P.SpecialPoints.H.HeightBlocksVersusExplicitBounds
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds2.W.LocalDerivativeBoundTransfer
open Matrix Finset PureShimura2 PureShimura2.L AlgebraicHeight PureShimura2.ModularFunctionBounds PureShimura2.ModularFunctionBounds.ScalarDescent PureShimura2.ModularFunctionBounds.SubmoduleModel Filter
open PureShimuraBounds2.WeightedTensor (Sc residualTerm2 polynomial_bound_of_rat_bound rat_bound_of_polynomial_bound datum_bound_iff)
open PureShimura2.W (reindexRat realSquareMatrix Pair)
open PureShimura2.SubdataAndModularForms (GaussianFiltrationData)
section
variable {K a b c : Type} [Field K] {R i k : ℕ} {x y : K} {M M' : Matrix a b K}
def Z (R k : ℕ) (x : K) : Prop := flagWeightsSatisfy (scale2^[4 * k] R) x
def EntrywiseBound (R k : ℕ) (M : Matrix a b K) : Prop := ∀ i j, Z R k (M i j)
theorem intStep (h : flagWeightsSatisfy (scale2^[4] (scale2^[4 * k] R)) x) : Z R (k + 1) x := by rwa [← Function.iterate_add_apply, add_comm] at h
theorem Z.up (h : Z R i x) (e : i ≤ k := by omega) : Z R k x := alg_bound_mono h (iterated_scale_mono (by omega) R)
theorem EntrywiseBound.up (h : EntrywiseBound R i M) (e : i ≤ k := by omega) : EntrywiseBound R k M := fun u v => (h u v).up e
theorem Z.sum2 {s : Finset a} {f : a → K} (n : #s ≤ R) (h : ∀ j, Z R k (f j)) : Z R (k + 1) (∑ j ∈ s, f j) :=
  intStep (bounded_sum4 (n.trans (ground_le_iterated_scale _ R)) fun j _ => h j)
theorem EntrywiseBound.sum2 {s : Finset c} {f : c → Matrix a b K} (n : #s ≤ R) (h : ∀ j, EntrywiseBound R k (f j)) : EntrywiseBound R (k + 1) (∑ j ∈ s, f j) := fun u v =>
  Matrix.sum_apply u v s f ▸ Z.sum2 n fun j => h j u v
theorem entryBound_of_size {m : ℕ} {M : SquareMatrix m ℚ} (h : (WeightedTensor.Condition M).p R) : EntrywiseBound R k (realSquareMatrix M) := fun u v => Z.up (i := 0) (_root_.PureShimuraBounds2.K.EqualityExpansion.height_bound_map (Rat.castHom ℝ) (polynomial_bound_of_rat_bound (h u v)))
variable (g : ScaleAtLeast65536 R)
include g
theorem eq_zero_of_zsmul_eq_zero (k : ℕ) : 2 ≤ scale2^[k] R := le_trans (le_trans (by norm_num) g) (ground_le_iterated_scale k R)
theorem signMatrix {z : ℤ} (h : |z| ≤ 2) : Z R k (z : K) := have := eq_zero_of_zsmul_eq_zero g (4 * k); of_int_cast_abs_le (by omega) (by omega)
theorem Z.add (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x + y) := intStep (bounded_add4 h h' (eq_zero_of_zsmul_eq_zero g _))
theorem Z.mul (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x * y) := intStep (bounded_mul6 h h' (eq_zero_of_zsmul_eq_zero g _))
theorem EntrywiseBound.add (h : EntrywiseBound R k M) (h' : EntrywiseBound R k M') : EntrywiseBound R (k + 1) (M + M') := fun u v => (h u v).add g (h' u v)
theorem EntrywiseBound.smul (h : Z R k x) (h' : EntrywiseBound R k M) : EntrywiseBound R (k + 1) (x • M) := fun u v => h.mul g (h' u v)
theorem EntrywiseBound.one2 [DecidableEq a] : EntrywiseBound R k (1 : Matrix a a K) := fun u v => by
  rw [one_apply]
  split_ifs
  exacts [by simpa using signMatrix (K := K) g (z := 1) (by simp), by simpa using signMatrix (K := K) g (z := 0) (by simp)]
variable {n : ℕ} (l : n ≤ R)
include l
theorem sum_mul_bound {u v : Fin n → K} (p : ∀ j, Z R k (u j)) (r : ∀ j, Z R k (v j)) : Z R (k + 2) (∑ j, u j * v j) :=
  Z.sum2 ((card_fin n).trans_le l) fun j => (p j).mul g (r j)
theorem EntrywiseBound.mul {A : Matrix a (Fin n) K} {C : Matrix (Fin n) c K} (h : EntrywiseBound R k A) (h' : EntrywiseBound R k C) : EntrywiseBound R (k + 2) (A * C) :=
  fun u v => sum_mul_bound g l (h u) (h' · v)
theorem EntrywiseBound.det {A : SquareMatrix n K} (h : EntrywiseBound R k A) : Z R (k + 3) A.det := by
  rw [det_apply']
  refine intStep (bounded_sum4 ?_ fun σ _ => Z.mul g (signMatrix g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; simp))
    (intStep (bounded_prod3 (((card_fin n).trans_le l).trans (ground_le_iterated_scale _ R)) fun j _ => h _ j)))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  exact ((Nat.factorial_le l).trans (factorial_le_tensorPow R)).trans (iterated_scale_mono (k := 1) (by omega) R)
theorem EntrywiseBound.inv2 {A : SquareMatrix n K} (h : EntrywiseBound R k A) : EntrywiseBound R (k + 4) A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  refine EntrywiseBound.smul g (bounded_inv (h.det g l)) fun x y => adjugate_apply A x y ▸ EntrywiseBound.det g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using signMatrix (K := K) g (z := 1) (by simp), by simpa using signMatrix (K := K) g (z := 0) (by simp), h u v]
omit l
variable {L : LieLattice2 n} (s : Small2 L R)
include s
theorem structConst_bound (u v w) : Z R k (L.c u v w : K) := of_int_cast_abs_le ((s.2 u v w).trans (Nat.cast_le.2 (ground_le_iterated_scale _ R))) (one_le_two.trans (eq_zero_of_zsmul_eq_zero g _))
theorem ad_entryBound {v : Vec2 n K} (h : ∀ j, Z R k (v j)) : EntrywiseBound R (k + 2) (ad L K v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using sum_mul_bound g s.1 h fun j => structConst_bound g s j x y
theorem killingMatrix_entryBound : EntrywiseBound R 3 (killingMatrix2 L K) := fun u v => by
  simpa [killingMatrix2, trace, mul_apply] using Z.sum2 (s := univ) ((card_fin n).trans_le s.1) fun x => sum_mul_bound (K := K) (k := 0) g s.1 (structConst_bound g s u x) (structConst_bound g s v · x)
end

theorem coord_sq_le_inv_diag_mul_quadratic_form {n : ℕ} {M : SquareMatrix n ℝ} (h : M.PosDef) (x : Vec2 n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
theorem exists_bounded_quadratic_form_comparison {m R : ℕ} (g : ScaleAtLeast65536 R) (l : m ≤ R) {Q b : SquareMatrix m ℝ} (h : Q.PosDef) (p : EntrywiseBound R 20 Q) (r : EntrywiseBound R 20 b) :
    ∃ C : ℕ, C ≤ A 1 R ∧ ∀ u, |u ⬝ᵥ b *ᵥ u| ≤ C * (u ⬝ᵥ Q *ᵥ u) := by
  have hAbsLeIterate : ∀ x : ℝ, Z R 24 x → |x| ≤ (scale2^[96] R + 1 : ℕ) := fun x e => by
    rw [Nat.cast_succ, ← Real.norm_eq_abs, ← Complex.norm_real]
    exact (_root_.PureShimuraBounds2.K.EqualityExpansion.algebraic_height_properties _ _ (_root_.PureShimuraBounds2.K.EqualityExpansion.height_bound_map Complex.ofRealHom e)).1
  have t := eq_zero_of_zsmul_eq_zero g 96
  have l' := l.trans (ground_le_iterated_scale 96 R)
  refine ⟨(scale2^[96] R + 1) ^ 4, (twice_pow_le (x := scale2^[96] R) (by omega) (by omega)).trans
    ((Function.iterate_succ_apply' _ _ _).ge.trans (iterate_le_A_one_of_large g (k := 97))), fun u => ?_⟩
  have q0 : 0 ≤ u ⬝ᵥ Q *ᵥ u := h.posSemidef.dotProduct_mulVec_nonneg u
  have k := fun i => (coord_sq_le_inv_diag_mul_quadratic_form h u i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hAbsLeIterate _ (p.inv2 g l i i))) q0)
  replace r := fun i j => hAbsLeIterate _ ((r i j).up (k := 24))
  replace l' : (m : ℝ) ≤ (scale2^[96] R + 1 : ℕ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_pow]
  have hIterateBoundNonneg : (0 : ℝ) ≤ (scale2^[96] R + 1 : ℕ) := Nat.cast_nonneg _
  clear hAbsLeIterate t p
  generalize ((scale2^[96] R + 1 : ℕ) : ℝ) = T, u ⬝ᵥ Q *ᵥ u = S at *
  have s : ∀ (f : Fin m → ℝ) (c : ℝ), 0 ≤ c → (∀ i, |f i| ≤ c) → |∑ i, f i| ≤ T * c := fun f c c0 e =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => e i).trans (by
      rw [card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right l' c0))
  refine (s _ (T * (T * (T * S))) (by positivity) fun i => ?_).trans_eq (by ring)
  rw [mulVec, dotProduct, mul_sum]
  refine s _ _ (by positivity) fun j => ?_
  rw [mul_left_comm, abs_mul]
  exact mul_le_mul (r i j) (abs_le.2 ⟨by linarith [k i, k j, sq_nonneg (u i + u j), add_sq (u i) (u j)],
    by linarith [k i, k j, sq_nonneg (u i - u j), sub_sq (u i) (u j)]⟩) (abs_nonneg _) hIterateBoundNonneg
theorem eventually_den_dvd_factorial {b : ℕ} (A : SquareMatrix b ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem blockMinGram {n m : ℕ} {ρ B : Fin n → SquareMatrix m ℚ} (h : ∑ k, ρ k * B k = 1) : ∑ k, ρ k * ((ρ k)ᵀ * (∑ k, ρ k * (ρ k)ᵀ)⁻¹) = 1 := by
  simp only [← Matrix.mul_assoc]
  rw [← sum_mul]
  refine mul_nonsing_inv _ (Ne.isUnit fun z => ?_)
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have := congrArg (v ⬝ᵥ ·) e
  simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_zero, mulVec_transpose, dotProduct_mulVec] at this
  have k := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun j _ => mul_self_nonneg ((v ᵥ* ρ k) j)).1 this
  refine v0 ((vecMul_one v).symm.trans ?_)
  rw [← h, vecMul_sum]
  exact sum_eq_zero fun j m => by rw [← vecMul_vecMul, dotProduct_self_eq_zero.1 (k j m), zero_vecMul]

variable [Sc] {D : Datum2} {m : ℕ} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ} {z : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ} {y : Vec2 D.n ℝ}
theorem field_inequality_at_factorial_poly (M : ℕ) : WeightedTensor.FieldInequalityAt (WeightedTensor.Condition M) (WeightedTensor.Condition ((M.factorial + 1 + (M + 1) * M) * 20 + (M + M + M + M * M * M.factorial ^ 2 * M * M))) 99 :=
  inferInstance
theorem den (ψ a y z t e) {B : Fin D.n → SquareMatrix m ℚ} (h : ∑ k, ρ k * B k = 1) : WeightedTensor.ExponentVector (residualTerm2 ρ ψ a y z t e) 3 WeightedTensor.Condition fun N : ℕ => ∃ B : Fin D.n → SquareMatrix m ℚ, ∑ k, ρ k * B k = 1 ∧
    (((∀ k u v, (ρ k u v).den ∣ N.factorial) ∧ ∀ k u v, (B k u v).den ∣ N.factorial) ∧ (∀ k u v, (e k u v).den ∣ N.factorial) ∧
      ∀ u v, (ψ u v).den ∣ N.factorial) ∧ (∀ u v, (ψ⁻¹ u v).den ∣ N.factorial) ∧ (∀ u v, (a u v).den ∣ N.factorial) ∧
        ∀ u v, ((killingMatrix2 D.L ℚ)⁻¹ u v).den ∣ N.factorial :=
  .ofA (j := 1) (((((eventually_all.2 fun k => eventually_den_dvd_factorial (ρ k)).and (eventually_all.2 fun k => eventually_den_dvd_factorial (B k))).and
    ((eventually_all.2 fun k => eventually_den_dvd_factorial (e k)).and (eventually_den_dvd_factorial ψ))).and ((eventually_den_dvd_factorial ψ⁻¹).and ((eventually_den_dvd_factorial a).and (eventually_den_dvd_factorial (killingMatrix2 D.L ℚ)⁻¹)))).exists.imp
      fun _ k => ⟨B, h, k⟩) fun R g s => by
    have d := (datum_bound_iff.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have o : ∀ {n} {M : SquareMatrix n ℚ}, EntrywiseBound R 9 M → ∀ u v, (M u v).den ∣ (A 1 R).factorial := fun h u v =>
      Nat.dvd_factorial (Rat.den_pos _) (rat_bound_of_polynomial_bound (alg_bound_mono (h u v) (iterate_le_A_one_of_large g))).2
    have q : ∀ {M : SquareMatrix m ℚ}, (WeightedTensor.Condition M).p R → EntrywiseBound R 0 M := fun h u v => polynomial_bound_of_rat_bound (h u v)
    have r := fun k => q (s.2.2.1 k)
    have r' : ∀ k, EntrywiseBound R 0 (ρ k)ᵀ := fun k u v => r k v u
    exact ⟨_, le_rfl, _, blockMinGram h, ⟨⟨fun k => o (r k).up, fun k => o (EntrywiseBound.mul g l (r' k).up ((EntrywiseBound.sum2 ((card_fin _).trans_le d.1) fun k =>
      (r k).mul g l (r' k)).inv2 g l))⟩, fun k => o (q (s.2.2.2.2.2.2 k)).up, o (q s.2.2.2.1).up⟩, o ((q s.2.2.2.1).inv2 g l).up,
      o (q s.2.2.2.2.1).up, o ((killingMatrix_entryBound g d).inv2 g d.1).up⟩
theorem exists_trace_form_bound (ρ : Fin D.n → SquareMatrix m ℚ) (ψ a z t e) (h : y ∈ D.X) : WeightedTensor.ExponentVector (residualTerm2 ρ ψ a y z t e) 3 WeightedTensor.Condition fun C : ℕ => ∀ u,
    |u ⬝ᵥ (of fun k l => (realSquareMatrix (ρ k) * realSquareMatrix (ρ l)).trace) *ᵥ u| ≤ C * (u ⬝ᵥ D.twistedKillingForm y *ᵥ u) :=
  .ofA (j := 1) (exists_biadditive_polarization (Siegel2.GaloisActionOnDomainPoints.posDef_quadratic_lower_bound (PrimeFiltrationFamily.twisted_killing_posDef h)) _) fun R g s => by
    have d := (datum_bound_iff.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have u := ad_entryBound (k := 0) g d s.1.2.1
    refine exists_bounded_quadratic_form_comparison g d.1 (PrimeFiltrationFamily.twisted_killing_posDef h) ?_ fun k j => Z.up (Z.sum2 ((card_fin _).trans_le l) fun i =>
      EntrywiseBound.mul (k := 0) g l (entryBound_of_size (s.2.2.1 k)) (entryBound_of_size (s.2.2.1 j)) i i)
    have := EntrywiseBound.smul g (signMatrix g (z := -1) (by simp)) (EntrywiseBound.mul g d.1 ((killingMatrix_entryBound g d).up (k := 6)) ((EntrywiseBound.one2 g).add g
      (EntrywiseBound.smul g (signMatrix g (z := 2) (by simp)) (u.mul g d.1 u))))
    rw [Int.cast_neg, Int.cast_one, neg_one_smul, Int.cast_ofNat, ← sq] at this
    exact this.up
theorem exists_square_form_bound (ρ : Fin D.n → SquareMatrix m ℚ) (ψ a y z t e) : WeightedTensor.ExponentVector (residualTerm2 ρ ψ a y z t e) 3 WeightedTensor.Condition fun C : ℕ => ∀ u,
    |u ⬝ᵥ (realSquareMatrix a * realSquareMatrix a) *ᵥ u| ≤ C * (u ⬝ᵥ (1 : SquareMatrix m ℝ) *ᵥ u) :=
  .ofA (j := 1) (exists_biadditive_polarization (Siegel2.GaloisActionOnDomainPoints.posDef_quadratic_lower_bound .one) _) fun _ g s =>
    exists_bounded_quadratic_form_comparison g s.2.1 .one (EntrywiseBound.one2 g) (EntrywiseBound.mul (k := 18) g s.2.1 (entryBound_of_size s.2.2.2.2.1) (entryBound_of_size s.2.2.2.2.1))
theorem realMatrix (p : Pair D m ρ ψ a z t e) (hy : y ∈ D.X) (f : ∀ i, reindexRat (t i) y = y) : WeightedTensor.ExponentVector (residualTerm2 ρ ψ a y z t e) 3 WeightedTensor.Condition fun q : ℚ => 0 < q ∧
    ∀ i, ∀ v ∈ D.pp y, reindexRat (t i) v = v → (rhoCombination ρ v ^ 2 * realSquareMatrix (e i)).trace = q * (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) :=
  .ofA (j := 1) (exists_pos_rat_trace_eq_killing p hy f) fun R g s => by
    by_cases o : ∀ i, ∀ v ∈ D.pp y, reindexRat (t i) v = v → v = 0
    · have := one_le_two.trans ((eq_zero_of_zsmul_eq_zero g 0).trans (iterate_le_A_one_of_large g))
      exact ⟨1, ⟨this, this⟩, one_pos, fun i v a b => by simp [o i v a b, rhoCombination]⟩
    push Not at o
    obtain ⟨i, _, ⟨w, rfl⟩, hIndexSpec, c0⟩ := o
    refine (exists_pos_rat_trace_eq_killing p hy f).imp fun q h => ⟨rat_bound_of_polynomial_bound ?_, h⟩
    have d := (datum_bound_iff.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have c : realSquareMatrix (t i) * ad D.L ℝ y = ad D.L ℝ y * realSquareMatrix (t i) :=
      (realMatrix_mul_ad_eq_ad_mul (p.inv i).1.2.2 y).trans (congrArg (ad D.L ℝ · * _) (f i))
    have tt : realSquareMatrix (t i) * realSquareMatrix (t i) = 1 := ((Rat.castHom ℝ).mapMatrix.map_mul _ _).symm.trans (by rw [(p.inv i).2.1, map_one])
    have hProductBound := EntrywiseBound.mul g d.1 (ad_entryBound (k := 0) g d s.1.2.1) ((EntrywiseBound.one2 g).add g (entryBound_of_size (s.1.2.2 i)))
    have fx : realSquareMatrix (t i) * (ad D.L ℝ y * (1 + realSquareMatrix (t i))) = ad D.L ℝ y * (1 + realSquareMatrix (t i)) := by
      rw [← mul_assoc, c, mul_assoc, mul_add, mul_one, tt, add_comm]
    obtain ⟨k, n⟩ : ∃ k, (ad D.L ℝ y * (1 + realSquareMatrix (t i))) *ᵥ Pi.single k 1 ≠ 0 := by
      by_contra! z
      have := congrArg (· *ᵥ w) (show ad D.L ℝ y * (1 + realSquareMatrix (t i)) = 0 from Matrix.ext fun u v =>
        congrFun ((mulVec_single_one _ v).symm.trans (z v)) u)
      simp only [mul_add, mul_one, ← c, add_mulVec, ← mulVec_mulVec, zero_mulVec] at this
      exact c0 (funext fun j => add_self_eq_zero.1 (congrFun ((congrArg (ad D.L ℝ y *ᵥ w + ·) hIndexSpec.symm).trans this) j))
    have mv : (ad D.L ℝ y * (1 + realSquareMatrix (t i))) *ᵥ Pi.single k 1 ∈ D.pp y := ⟨_, (mulVecLin_apply _ _).trans (mulVec_mulVec _ _ _)⟩
    have hColumnBound : ∀ j, Z R 4 (((ad D.L ℝ y * (1 + realSquareMatrix (t i))) *ᵥ Pi.single k 1) j) := fun j => by rw [mulVec_single_one]; exact hProductBound j k
    have e1 := h.2 i _ mv ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) fx))
    generalize (ad D.L ℝ y * (1 + realSquareMatrix (t i))) *ᵥ Pi.single k 1 = v at n mv hColumnBound e1
    have hQuadFormNeZero : v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v ≠ 0 := (twisted_killing_eq_of_weight ((mem_pp_iff_weight hy).1 mv) v).symm.trans_ne ((PrimeFiltrationFamily.twisted_killing_posDef hy).dotProduct_mulVec_pos n).ne'
    have hRhoMatrixBound : EntrywiseBound R 6 (rhoCombination ρ v) := EntrywiseBound.sum2 ((card_fin _).trans_le d.1) fun j => EntrywiseBound.smul g (hColumnBound j) (entryBound_of_size (s.2.2.1 j))
    have hTraceBound : Z R 11 (rhoCombination ρ v ^ 2 * realSquareMatrix (e i)).trace := sq (rhoCombination ρ v) ▸ Z.sum2 ((card_fin _).trans_le l) fun j =>
      EntrywiseBound.mul g l (hRhoMatrixBound.mul g l hRhoMatrixBound) (entryBound_of_size (s.2.2.2.2.2.2 i)) j j
    have hQuadFormBound : Z R 11 (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) := Z.up (sum_mul_bound (k := 6) g d.1 (fun j => (hColumnBound j).up) fun j =>
      sum_mul_bound g d.1 (fun u => (killingMatrix_entryBound g d j u).up) hColumnBound)
    obtain ⟨P, p0, p1, p2, hPSpec⟩ := alg_bound_mono (hTraceBound.mul g (bounded_inv hQuadFormBound)) (iterate_le_A_one_of_large g)
    rw [e1, mul_inv_cancel_right₀ hQuadFormNeZero] at hPSpec
    exact ⟨P, p0, p1, p2, (Rat.castHom ℝ).injective (((Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).symm.trans hPSpec).trans
      (map_zero _).symm)⟩
open WeightedTensor (FieldInequalityAt PortIndex) in
theorem fin {n N matrixCentralizer hCommute24 C₁ C₂ i j j' k : ℕ} {height_bound_of_offdiag : Fin 2 → ℕ} (bN : FieldInequalityAt (residualTerm2 ρ ψ a y z t e) (WeightedTensor.Condition N) 3) (b1 : FieldInequalityAt (residualTerm2 ρ ψ a y z t e) (WeightedTensor.Condition C₁) 3)
    (b2 : FieldInequalityAt (residualTerm2 ρ ψ a y z t e) (WeightedTensor.Condition C₂) 3) (coordinateVector2 : FieldInequalityAt ((WeightedTensor.Condition n).conj2 .top) (WeightedTensor.Condition matrixCentralizer) i) (hDistLe6 : FieldInequalityAt (WeightedTensor.Condition (n * n)) (WeightedTensor.Condition hCommute24) j)
    (hHeightBound43 : ∀ u, FieldInequalityAt ((WeightedTensor.Condition D).conj2 (WeightedTensor.Condition (t u))) (WeightedTensor.Condition (height_bound_of_offdiag u)) j') (l : 99 + (i + j + j' + 3) ≤ k) :
    FieldInequalityAt ((residualTerm2 ρ ψ a y z t e).conj2 (WeightedTensor.Condition n))
      (WeightedTensor.Condition ((N.factorial + 1 + (matrixCentralizer + 1) * hCommute24) * 20 + (height_bound_of_offdiag 0 + height_bound_of_offdiag 1 + C₁ + n * n * N.factorial ^ 2 * C₂ * m))) k := ⟨fun R s => by
  have u : ∀ {x h : ℕ}, x ≤ PortIndex h R → h ≤ i + j + j' + 3 → x ≤ PortIndex (i + j + j' + 3) R := fun p q => p.trans (WeightedTensor.monotone_A q le_rfl)
  have h1 := u (bN.le R s.1) (by omega)
  have h2 := u (b1.le R s.1) (by omega)
  have h3 := u (b2.le R s.1) (by omega)
  have h4 := u (coordinateVector2.le R ⟨s.2, trivial⟩) (by omega)
  have h5 := u (le_trans (hDistLe6.le _ (((Nat.mul_le_mul s.2 s.2).trans (WeightedTensor.scale2 R).2.1).trans (WeightedTensor.hundred_le_lam R).1)) (WeightedTensor.iterate_add_apply2 j 1 R).ge) (by omega)
  have hVertexBound := fun v => u ((hHeightBound43 v).le R ⟨s.1.1.1.1, s.1.1.2.2 v⟩) (by omega)
  have h7 := u (h := 0) s.2 (by omega)
  have hZeroLevelBound := u (h := 0) s.1.2.1 (by omega)
  refine le_trans ?_ ((WeightedTensor.iterate_add_apply2 _ _ R).ge.trans (WeightedTensor.monotone_A l le_rfl))
  generalize PortIndex (i + j + j' + 3) R = M at h1 h2 h3 h4 h5 hVertexBound h7 hZeroLevelBound
  refine le_trans ?_ ((field_inequality_at_factorial_poly M).le M le_rfl)
  have := Nat.factorial_le h1
  have := hVertexBound 0
  have := hVertexBound 1
  show _ ≤ _
  gcongr⟩

end PureShimuraBounds2.W.LocalDerivativeBoundTransfer
