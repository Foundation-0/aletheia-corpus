/- Reading edition
Builds a Lie algebra from integral structure constants, proves its Killing form is
nondegenerate, constructs an abelian Cartan torus subalgebra, and produces an algebraic
sl2-triple basis with a separating integral commutant matrix.
-/

import Mathlib
import P.PureShimura.I.IsotropicLinesAndTorusEigenvalueInputs

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.ModPFrobenius
open Matrix

section AuxiliaryConstruction2
variable {n : ℕ} (L : LieLattice2 n)

theorem structure_const_commutator (R : Type) [CommRing R] (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
      (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
      ∑ k, ((L.c i k j : ℤ) : R) • (L.c k).map (Int.cast : ℤ → R) := by
  have h := congrArg (fun M => (Int.castRingHom R).mapMatrix M) (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.cast_smul_eq_zsmul R]

theorem ad_eq_sum_smul (R : Type) [CommRing R] (x : Fin n → R) :
    ad L R x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → R) := rfl

theorem ad_add4 (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp only [ad_eq_sum_smul, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ad_smul4 (R : Type) [CommRing R] (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := by
  simp only [ad_eq_sum_smul, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem ad_mulVec_eq_commutator (R : Type) [CommRing R] (x y : Fin n → R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have e1 : ad L R x * ad L R y - ad L R y * ad L R x =
      ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    simp only [ad_eq_sum_smul, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  rw [e1]
  simp only [structure_const_commutator, Finset.smul_sum, smul_smul]
  rw [ad_eq_sum_smul]
  have e2 : ∀ k, (ad L R x *ᵥ y) k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, ad_eq_sum_smul, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [e2, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem ad_self_mulVec_eq_zero (K : Type) [Field K] [CharZero K] (x : Fin n → K) : ad L K x *ᵥ x = 0 := by
  funext k
  have e : (ad L K x *ᵥ x) k = ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    simp only [Matrix.mulVec, dotProduct, ad_eq_sum_smul, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hS : (∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K)) = -∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := congrArg (fun t : ℤ => (t : K)) (L.alt j i k)
    simp only [Int.cast_neg] at h
    simp only [h]
    ring
  rw [e, Pi.zero_apply]
  have h2 : (2 : K) * ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = 0 := by linear_combination hS
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h two_ne_zero
  · exact h

def StructLieAlgebra (_L : LieLattice2 n) (K : Type) : Type := Fin n → K

variable (K : Type) [Field K] [CharZero K]

instance StructLieAlgebra.instAddCommGroup5 : AddCommGroup (StructLieAlgebra L K) := inferInstanceAs (AddCommGroup (Fin n → K))
instance StructLieAlgebra.instModule6 : Module K (StructLieAlgebra L K) := inferInstanceAs (Module K (Fin n → K))
instance StructLieAlgebra.finiteDimensional3 : FiniteDimensional K (StructLieAlgebra L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

def toCarrierEquiv : (Fin n → K) ≃ₗ[K] StructLieAlgebra L K := LinearEquiv.refl K _

theorem ad_add_mulVec3 (a b c : Fin n → K) : ad L K (a + b) *ᵥ c = ad L K a *ᵥ c + ad L K b *ᵥ c := by
  rw [ad_add4, Matrix.add_mulVec]

theorem ad_jacobi_mulVec3 (a b c : Fin n → K) :
    ad L K a *ᵥ (ad L K b *ᵥ c) = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ (ad L K a *ᵥ c) := by
  rw [ad_mulVec_eq_commutator, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

instance StructLieAlgebra.lieRing : LieRing (StructLieAlgebra L K) where
  bracket x y := (toCarrierEquiv L K) (ad L K ((toCarrierEquiv L K).symm x) *ᵥ (toCarrierEquiv L K).symm y)
  add_lie x y z := ad_add_mulVec3 L K x y z
  lie_add x y z := Matrix.mulVec_add (ad L K x) y z
  lie_self x := ad_self_mulVec_eq_zero L K x
  leibniz_lie x y z := ad_jacobi_mulVec3 L K x y z

instance StructLieAlgebra.lieAlgebra : LieAlgebra K (StructLieAlgebra L K) where
  lie_smul c x y := Matrix.mulVec_smul (ad L K x) c y

theorem bracket_eq_ad_mulVec (x y : StructLieAlgebra L K) :
    ⁅x, y⁆ = toCarrierEquiv L K (ad L K ((toCarrierEquiv L K).symm x) *ᵥ (toCarrierEquiv L K).symm y) := rfl

end AuxiliaryConstruction2

section PolynomialBounds4
variable {n : ℕ} (L : LieLattice2 n) (K : Type) [Field K] [CharZero K]

theorem killingForm_eq_trace2 (x y : StructLieAlgebra L K) :
    killingForm K (StructLieAlgebra L K) x y =
      Matrix.trace (ad L K ((toCarrierEquiv L K).symm x) * ad L K ((toCarrierEquiv L K).symm y)) := by
  rw [killingForm_apply_apply]
  have h : LieAlgebra.ad K (StructLieAlgebra L K) x ∘ₗ LieAlgebra.ad K (StructLieAlgebra L K) y =
      (toCarrierEquiv L K).conj (Matrix.toLin' (ad L K ((toCarrierEquiv L K).symm x) * ad L K ((toCarrierEquiv L K).symm y))) := by
    refine LinearMap.ext fun v => ?_
    exact (Matrix.mulVec_mulVec ((toCarrierEquiv L K).symm v) (ad L K ((toCarrierEquiv L K).symm x)) (ad L K ((toCarrierEquiv L K).symm y)))
  rw [h, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

theorem trace_ad_mul_eq_killingMatrix (x y : Fin n → K) :
    Matrix.trace (ad L K x * ad L K y) = x ⬝ᵥ (killingMatrix2 L K *ᵥ y) := by
  have hTraceEq : ∀ i j, ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map (Int.cast : ℤ → K)).trace =
      (((L.c i * L.c j).trace : ℤ) : K) := by
    intro i j
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  rw [ad_eq_sum_smul, ad_eq_sum_smul, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, hTraceEq, smul_eq_mul, dotProduct, Matrix.mulVec,
    killingMatrix2, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem killingForm_eq_dotProduct (x y : StructLieAlgebra L K) :
    killingForm K (StructLieAlgebra L K) x y = ((toCarrierEquiv L K).symm x) ⬝ᵥ (killingMatrix2 L K *ᵥ (toCarrierEquiv L K).symm y) := by
  rw [killingForm_eq_trace2]; exact trace_ad_mul_eq_killingMatrix L K _ _

theorem killingMatrix_eq_map_int2 (R : Type) [CommRing R] : killingMatrix2 L R = (Int.castRingHom R).mapMatrix (killingMatrix2 L ℤ) := by
  ext i j; simp [killingMatrix2]

theorem killingMatrix_int_det_ne_zero {J : Fin n → ℝ} (hIndexJ : J ∈ periodPoints2 L) : (killingMatrix2 L ℤ).det ≠ 0 := by
  intro h0
  have hp := hIndexJ.2.det_pos
  rw [Matrix.det_neg, Matrix.det_mul, killingMatrix_eq_map_int2, ← RingHom.map_det, h0] at hp
  simp at hp

theorem killingMatrix_det_ne_zero4 {J : Fin n → ℝ} (hIndexJ : J ∈ periodPoints2 L) : (killingMatrix2 L K).det ≠ 0 := by
  rw [killingMatrix_eq_map_int2, ← RingHom.map_det]
  exact (Int.cast_ne_zero).mpr (killingMatrix_int_det_ne_zero L hIndexJ)

theorem isKilling_of_period_point {J : Fin n → ℝ} (hIndexJ : J ∈ periodPoints2 L) : LieAlgebra.IsKilling K (StructLieAlgebra L K) := by
  have hAux := killingMatrix_det_ne_zero4 L K hIndexJ
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have h1 : killingMatrix2 L K *ᵥ ((toCarrierEquiv L K).symm x) = 0 := by
    funext i
    have := hx (toCarrierEquiv L K (Pi.single i 1)) (LieSubmodule.mem_top _)
    rw [killingForm_eq_dotProduct, LinearEquiv.symm_apply_apply, single_dotProduct, one_mul] at this
    exact this
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero hAux h1
  rw [LieSubmodule.mem_bot]
  simpa using h2

end PolynomialBounds4


section FieldExtensions4
open Polynomial

theorem mulVec_dotProduct_transpose2 {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin m) (Fin m) R) (a b : Fin m → R) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

theorem transpose_pow_mul_skew {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (k : ℕ) :
    Aᵀ ^ k * P = P * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hA, pow_succ', ← mul_assoc, mul_neg]

theorem transpose_aeval_mul_skew {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (q : ℝ[X]) :
    (aeval A q)ᵀ * P = P * aeval (-A) q := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow, smul_mul_assoc, transpose_pow_mul_skew P A hA, mul_smul_comm]

theorem aeval_mulVec_sq_eq_zero {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) (hA : Aᵀ * P = -(P * A))
    (q : ℝ[X]) (x : Fin m → ℝ) (hx : aeval A q *ᵥ (aeval A q *ᵥ x) = 0) : aeval A q *ᵥ x = 0 := by
  have hA' : (-A)ᵀ * P = -(P * -A) := by
    rw [Matrix.transpose_neg, neg_mul, hA, mul_neg]
  have h1 : (aeval A q)ᵀ * P = P * aeval (-A) q := transpose_aeval_mul_skew P A hA q
  have h2 : (aeval (-A) q)ᵀ * P = P * aeval A q := by
    have := transpose_aeval_mul_skew P (-A) hA' q
    rwa [neg_neg] at this
  have hc : aeval A q * aeval (-A) q = aeval (-A) q * aeval A q := by
    have e : aeval (-A) q = aeval A (q.comp (-X)) := by
      rw [aeval_comp, map_neg, aeval_X]
    rw [e, ← map_mul, ← map_mul, mul_comm]
  have key : ∀ w : Fin m → ℝ, w ⬝ᵥ (P *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra hNonzero
    have := hP.dotProduct_mulVec_pos hNonzero
    simp only [star_trivial] at this
    linarith
  generalize aeval A q = T at h1 h2 hc hx ⊢
  generalize aeval (-A) q = T' at h1 h2 hc
  generalize hu : T *ᵥ x = u at hx ⊢
  have hWitness : T' *ᵥ u = 0 := by
    apply key
    have e1 : (T' *ᵥ u) ⬝ᵥ (P *ᵥ (T' *ᵥ u)) = u ⬝ᵥ ((T'ᵀ * P * T') *ᵥ u) := by
      rw [mulVec_dotProduct_transpose2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
    rw [e1, h2, mul_assoc, hc, ← mul_assoc, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, dotProduct_zero]
  apply key
  calc u ⬝ᵥ (P *ᵥ u) = (T *ᵥ x) ⬝ᵥ (P *ᵥ u) := by rw [hu]
    _ = x ⬝ᵥ ((Tᵀ * P) *ᵥ u) := by rw [mulVec_dotProduct_transpose2,    Matrix.mulVec_mulVec]
    _ = 0 := by rw [h1, ← Matrix.mulVec_mulVec, hWitness, Matrix.mulVec_zero, dotProduct_zero]

theorem aeval_map_algebraMap6 {m : ℕ} (K : Type) [Field K] [CharZero K] (A : Matrix (Fin m) (Fin m) ℚ) (p : ℚ[X]) :
    (aeval A p).map (algebraMap ℚ K) = aeval (A.map (algebraMap ℚ K)) (p.map (algebraMap ℚ K)) := by
  rw [aeval_map_algebraMap]
  exact (aeval_algHom_apply ((Algebra.ofId ℚ K).mapMatrix) A p).symm

theorem squarefree_minpoly_of_skew {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef)
    (hA : (A.map (algebraMap ℚ ℝ))ᵀ * P = -(P * A.map (algebraMap ℚ ℝ))) : Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  intro q hq
  obtain ⟨r, hr⟩ := hq
  by_contra hQLower2
  have hμ : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  have hqNeZero : q ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hr0 : r ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hT : aeval A (q * r) = 0 := by
    have hSqZero : aeval A (q * r) * aeval A (q * r) = 0 := by
      rw [← map_mul, show q * r * (q * r) = (q * q * r) * r by ring, ← hr, map_mul, minpoly.aeval, zero_mul]
    have hR : ∀ x : Fin m → ℝ, (aeval A (q * r)).map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
      intro x
      rw [aeval_map_algebraMap6]
      apply aeval_mulVec_sq_eq_zero P _ hP hA
      rw [← aeval_map_algebraMap6, Matrix.mulVec_mulVec, ← Matrix.map_mul, hSqZero, Matrix.map_zero _ (map_zero _),
        Matrix.zero_mulVec]
    have h0 : (aeval A (q * r)).map (algebraMap ℚ ℝ) = 0 := by
      have : Matrix.toLin' ((aeval A (q * r)).map (algebraMap ℚ ℝ)) = 0 := LinearMap.ext fun x => by
        rw [Matrix.toLin'_apply]; exact hR x
      exact Matrix.toLin'.map_eq_zero_iff.mp this
    exact Matrix.map_injective (algebraMap ℚ ℝ).injective (h0.trans (Matrix.map_zero _ (map_zero _)).symm)
  have hd := minpoly.dvd ℚ A hT
  have hle := Polynomial.natDegree_le_of_dvd hd (mul_ne_zero hqNeZero hr0)
  rw [hr, Polynomial.natDegree_mul (mul_ne_zero hqNeZero hqNeZero) hr0, Polynomial.natDegree_mul hqNeZero hqNeZero,
    Polynomial.natDegree_mul hqNeZero hr0] at hle
  apply hQLower2
  have hqDegZero : q.natDegree = 0 := by omega
  rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hqNeZero, hqDegZero]
  rfl

theorem isSemisimple_of_squarefree_minpoly {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (h : Squarefree (minpoly ℚ A)) (K : Type) [Field K]
    [CharZero K] : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (A.map (algebraMap ℚ K))) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((PerfectField.separable_iff_squarefree.mpr h).map (f := algebraMap ℚ K)).squarefree
  rw [aeval_algHom_apply, ← aeval_map_algebraMap6, minpoly.aeval, Matrix.map_zero _ (map_zero _), map_zero]

theorem mulVec_eq_zero_of_pow {m : ℕ} (K : Type) [Field K] (M : Matrix (Fin m) (Fin m) K)
    (hM : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' M)) (k : ℕ) (v : Fin m → K) (hWitness : (M ^ k) *ᵥ v = 0) :
    M *ᵥ v = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hWitness; simp [hWitness]
  have hmem : v ∈ Module.End.genEigenspace (Matrix.toLinAlgEquiv' M) 0 k := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, zero_smul, sub_zero, ← map_pow,
      Matrix.toLinAlgEquiv'_apply]
    exact hWitness
  rw [(Module.End.isFinitelySemisimple_iff_isSemisimple.mpr hM).genEigenspace_eq_eigenspace 0
    (by exact_mod_cast hk), Module.End.mem_eigenspace_iff, zero_smul, Matrix.toLinAlgEquiv'_apply] at hmem
  exact hmem

end FieldExtensions4


section CoordinateMaps
variable {n : ℕ} (L : LieLattice2 n) (K : Type) [Field K] [CharZero K]

def castVec {ι : Type} (x : ι → ℚ) : ι → K := fun i => algebraMap ℚ K (x i)

theorem castVec_zero {ι : Type} : castVec K (0 : ι → ℚ) = 0 := by funext i; simp [castVec]

theorem ad_castVec (x : Fin n → ℚ) : ad L K (castVec K x) = (ad L ℚ x).map (algebraMap ℚ K) := by
  ext a b
  simp [ad_eq_sum_smul, castVec, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

theorem ad_castVec_mulVec (x y : Fin n → ℚ) :
    ad L K (castVec K x) *ᵥ castVec K y = castVec K (ad L ℚ x *ᵥ y) := by
  rw [ad_castVec]; funext i
  simp [castVec, Matrix.mulVec, dotProduct, map_sum, map_mul]

def adLinear4 (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := ad L R
  map_add' := ad_add4 L R
  map_smul' := ad_smul4 L R

theorem ad_sum2 {ι : Type} (s : Finset ι) (f : ι → Fin n → K) :
    ad L K (∑ i ∈ s, f i) = ∑ i ∈ s, ad L K (f i) :=
  map_sum (adLinear4 L K) f s

theorem ad_mulVec_antisymm7 (x y : Fin n → K) : ad L K x *ᵥ y = -(ad L K y *ᵥ x) := by
  have h := ad_self_mulVec_eq_zero L K (x + y)
  rw [ad_add4, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec, ad_self_mulVec_eq_zero, ad_self_mulVec_eq_zero] at h
  linear_combination h

theorem exists_rational_decomposition {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → ℚ),
    LinearIndependent ℚ l ∧ x = ∑ k, l k • castVec K (v k) := by
  let W := Submodule.span ℚ (Set.range x)
  haveI : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range x)
  let b := Module.finBasis ℚ W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank ℚ W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, castVec, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem rational_coeffs_eq_zero_of_indep {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent ℚ l) (w : Fin d → ι → ℚ)
    (h : ∑ k, l k • castVec K (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, castVec] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem linearIndependent_castVec {m : ℕ} (b : Fin m → Fin n → ℚ) (hb : LinearIndependent ℚ b) :
    LinearIndependent K (fun j => castVec K (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := exists_rational_decomposition K μ
  have h1 : ∑ k, l k • castVec K (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castVec, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := rational_coeffs_eq_zero_of_indep K l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [castVec, h3]

variable (𝔱 : Submodule ℚ (Fin n → ℚ))

theorem mem_span_of_centralizes (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (x : Fin n → K) (hx : ∀ b ∈ 𝔱, ad L K x *ᵥ castVec K b = 0) :
    x ∈ Submodule.span K (castVec K '' (𝔱 : Set (Fin n → ℚ))) := by
  obtain ⟨d, l, v, hl, rfl⟩ := exists_rational_decomposition K x
  have hWitness : ∀ k, v k ∈ 𝔱 := by
    intro k
    rw [hc]
    intro b hb
    have h' : ∑ k, l k • castVec K (ad L ℚ (v k) *ᵥ b) = 0 := by
      rw [← hx b hb, ad_sum2, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ad_smul4, Matrix.smul_mulVec, ad_castVec_mulVec]
    exact rational_coeffs_eq_zero_of_indep K l hl (fun k => ad L ℚ (v k) *ᵥ b) h' k
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v k, hWitness k, rfl⟩)

def embedRat (x : Fin n → ℚ) : StructLieAlgebra L K := toCarrierEquiv L K (castVec K x)

def torusSpan : Submodule K (StructLieAlgebra L K) := Submodule.span K (embedRat L K '' (𝔱 : Set (Fin n → ℚ)))

theorem bracket_embedRat (x y : Fin n → ℚ) : ⁅embedRat L K x, embedRat L K y⁆ = embedRat L K (ad L ℚ x *ᵥ y) :=
  ad_castVec_mulVec L K x y

theorem embedRat_zero : embedRat L K (0 : Fin n → ℚ) = 0 := by
  show toCarrierEquiv L K (castVec K 0) = 0
  rw [castVec_zero, map_zero]


theorem torusSpan_bracket_eq_zero (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (x y : StructLieAlgebra L K) (hx : x ∈ torusSpan L K 𝔱) (hy : y ∈ torusSpan L K 𝔱) :
    ⁅x, y⁆ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      rw [bracket_embedRat, hab a ha b hb, embedRat_zero]
    | zero => exact lie_zero _
    | add y z _ _ h1 h2 => rw [lie_add, h1, h2, add_zero]
    | smul c y _ h => rw [lie_smul, h, smul_zero]
  | zero => exact zero_lie _
  | add x z _ _ h1 h2 => rw [add_lie, h1, h2, add_zero]
  | smul c x _ h => rw [smul_lie, h, smul_zero]

def torusSubalgebra2 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : LieSubalgebra K (StructLieAlgebra L K) :=
  { torusSpan L K 𝔱 with
    lie_mem' := fun {x y} hx hy => by rw [torusSpan_bracket_eq_zero L K 𝔱 hab x y hx hy]; exact (torusSpan L K 𝔱).zero_mem }

theorem torusSubalgebra_isLieAbelian (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : IsLieAbelian (torusSubalgebra2 L K 𝔱 hab) :=
  ⟨fun x y => by
    ext
    rw [LieSubalgebra.coe_bracket]
    exact torusSpan_bracket_eq_zero L K 𝔱 hab x y x.2 y.2⟩

theorem toEnd_pow_embedRat (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (b : Fin n → ℚ) (hb : embedRat L K b ∈ torusSubalgebra2 L K 𝔱 hab) (j : ℕ) (v : StructLieAlgebra L K) :
    ((LieModule.toEnd K (torusSubalgebra2 L K 𝔱 hab) (StructLieAlgebra L K) ⟨embedRat L K b, hb⟩) ^ j) v =
      toCarrierEquiv L K (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (toCarrierEquiv L K).symm v) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    show toCarrierEquiv L K (ad L K (castVec K b) *ᵥ (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (toCarrierEquiv L K).symm v)) = _
    rw [ad_castVec, Matrix.mulVec_mulVec, ← pow_succ']

theorem torusSubalgebra_isCartan (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hss : ∀ b ∈ 𝔱, Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K)))) :
    (torusSubalgebra2 L K 𝔱 hab).IsCartanSubalgebra := by
  have := torusSubalgebra_isLieAbelian L K 𝔱 hab
  apply LieAlgebra.is_cartan_of_zeroRootSubalgebra_eq
  refine le_antisymm ?_ (LieAlgebra.le_zeroRootSubalgebra K (StructLieAlgebra L K) (torusSubalgebra2 L K 𝔱 hab))
  intro x hx
  rw [LieAlgebra.mem_zeroRootSubalgebra] at hx
  have hAdKills : ∀ b ∈ 𝔱, ad L K ((toCarrierEquiv L K).symm x) *ᵥ castVec K b = 0 := by
    intro b hb
    have hMemSpan2 : embedRat L K b ∈ torusSubalgebra2 L K 𝔱 hab := Submodule.subset_span ⟨b, hb, rfl⟩
    obtain ⟨k, hk⟩ := hx ⟨embedRat L K b, hMemSpan2⟩
    rw [toEnd_pow_embedRat L K 𝔱 hab b hMemSpan2] at hk
    have hk' := (LinearEquiv.map_eq_zero_iff (toCarrierEquiv L K)).mp hk
    have h1 := mulVec_eq_zero_of_pow K _ (hss b hb) k _ hk'
    rw [← ad_castVec] at h1
    rw [ad_mulVec_antisymm7, h1, neg_zero]
  have hx' := mem_span_of_centralizes L K 𝔱 hc _ hAdKills
  have h2 := Submodule.apply_mem_span_image_of_mem_span (toCarrierEquiv L K).toLinearMap hx'
  simp only [LinearEquiv.coe_coe, Set.image_image, LinearEquiv.apply_symm_apply] at h2
  exact h2

end CoordinateMaps


section LinearAlgebra2
variable {n : ℕ} (L : LieLattice2 n)

theorem ad_single3 (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  rw [ad_eq_sum_smul]
  simp [Pi.single_apply]

theorem ad_transpose_killing_skew (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * killingMatrix2 L R = -(killingMatrix2 L R * ad L R x) := by
  have hC : ∀ i, ∑ k, (ad L R x) k i • (L.c k).map (Int.cast : ℤ → R) =
      ad L R x * (L.c i).map (Int.cast : ℤ → R) - (L.c i).map (Int.cast : ℤ → R) * ad L R x := by
    intro i
    rw [← ad_single3 L R i, ← ad_mulVec_eq_commutator, ad_eq_sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_single_one]
    rfl
  have hk : ∀ i j, killingMatrix2 L R i j =
      ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := by
    intro i j
    simp only [killingMatrix2, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum,
      Int.cast_mul]
  ext i j
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hk]
  have e1 : ∑ k, (ad L R x) k i * ((L.c k).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      ((ad L R x * (L.c i).map (Int.cast : ℤ → R) - (L.c i).map (Int.cast : ℤ → R) * ad L R x) *
        (L.c j).map (Int.cast : ℤ → R)).trace := by
    rw [← hC i, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have e2 : ∑ k, ((L.c i).map (Int.cast : ℤ → R) * (L.c k).map (Int.cast : ℤ → R)).trace * (ad L R x) k j =
      ((L.c i).map (Int.cast : ℤ → R) * (ad L R x * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * ad L R x)).trace := by
    rw [← hC j, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  rw [e1, e2]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  have hcyc : (ad L R x * ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R))).trace =
      ((L.c i).map (Int.cast : ℤ → R) * ((L.c j).map (Int.cast : ℤ → R) * ad L R x)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  linear_combination hcyc

theorem transpose_skew_twisted_killing (J : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hk : Aᵀ * killingMatrix2 L ℝ = -(killingMatrix2 L ℝ * A))
    (hcomm : A * ad L ℝ J = ad L ℝ J * A) :
    Aᵀ * (-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) = -((-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * A) := by
  have hc : Commute A (ad L ℝ J) := hcomm
  have hComm12 : Commute A (1 + (2 : ℝ) • ad L ℝ J ^ 2) :=
    (Commute.one_right A).add_right ((hc.pow_right 2).smul_right 2)
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.neg_mul, neg_neg, neg_neg, Matrix.mul_assoc,
    Matrix.mul_assoc, hComm12.eq]

theorem ad_torus_isSemisimple (J : Fin n → ℝ) (hIndexJ : J ∈ periodPoints2 L) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hJt : J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (𝔱 : Set (Fin n → ℚ))))
    (K : Type) [Field K] [CharZero K] (b : Fin n → ℚ) (hb : b ∈ 𝔱) :
    Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K))) := by
  apply isSemisimple_of_squarefree_minpoly _ _ K
  apply squarefree_minpoly_of_skew _ _ hIndexJ.2
  have hz : ad L ℝ (castVec ℝ b) *ᵥ J = 0 := by
    clear hIndexJ
    induction hJt using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      have e : (fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) a = castVec ℝ a := by funext i; simp [castVec]
      rw [e, ad_castVec_mulVec, hab b hb a ha, castVec_zero]
    | zero => exact Matrix.mulVec_zero _
    | add x y _ _ h1 h2 => rw [Matrix.mulVec_add, h1, h2, add_zero]
    | smul c x _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have hcomm : ad L ℝ (castVec ℝ b) * ad L ℝ J = ad L ℝ J * ad L ℝ (castVec ℝ b) := by
    have := ad_mulVec_eq_commutator L ℝ (castVec ℝ b) J
    rw [hz] at this
    have h0 : ad L ℝ (0 : Fin n → ℝ) = 0 := by simp [ad_eq_sum_smul]
    rw [h0] at this
    exact (sub_eq_zero.mp this.symm)
  have := transpose_skew_twisted_killing L J _ (ad_transpose_killing_skew L ℝ _) hcomm
  rwa [ad_castVec] at this

end LinearAlgebra2


section finrank_eq_cartan_add_roots
open LieModule LieAlgebra Module

variable {K : Type} [Field K] [CharZero K] {LieAlg : Type} [LieRing LieAlg] [LieAlgebra K LieAlg] [LieAlgebra.IsKilling K LieAlg]
  [FiniteDimensional K LieAlg] (H : LieSubalgebra K LieAlg) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H LieAlg]

theorem finrank_eq_sum_weightSpaces :
    finrank K LieAlg = ∑ χ : Weight K H LieAlg, finrank K ((genWeightSpace LieAlg χ : LieSubmodule K H LieAlg) : Submodule K LieAlg) := by
  classical
  have hint : DirectSum.IsInternal
      (fun χ : Weight K H LieAlg => ((genWeightSpace LieAlg χ : LieSubmodule K H LieAlg) : Submodule K LieAlg)) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' K H LieAlg), ?_⟩
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]
  let b := hint.collectedBasis
    (fun χ => Module.finBasis K ((genWeightSpace LieAlg χ : LieSubmodule K H LieAlg) : Submodule K LieAlg))
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem finrank_eq_cartan_add_roots [Nontrivial H] :
    finrank K LieAlg = finrank K H.toSubmodule + (Finset.univ.filter (fun χ : Weight K H LieAlg => χ.IsNonZero)).card := by
  classical
  have h0 : genWeightSpace LieAlg (0 : H → K) = H.toLieSubmodule := rootSpace_zero_eq K LieAlg H
  haveI : Nontrivial (genWeightSpace LieAlg (0 : H → K)) := by
    rw [h0]
    exact (inferInstance : Nontrivial H)
  rw [finrank_eq_sum_weightSpaces H, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ (0 : Weight K H LieAlg))]
  congr 1
  · show finrank K ((genWeightSpace LieAlg (0 : H → K) : LieSubmodule K H LieAlg) : Submodule K LieAlg) = _
    rw [h0]
    rfl
  · have hs : (Finset.univ \ {(0 : Weight K H LieAlg)}) = Finset.univ.filter (fun χ : Weight K H LieAlg => χ.IsNonZero) := by
      ext χ
      simp [Weight.isNonZero_iff_ne_zero]
    rw [hs, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ (Finset.mem_filter.mp hχ).2
    exact this

end finrank_eq_cartan_add_roots


section FiniteFamilies
open LieModule LieAlgebra Module LieAlgebra.IsKilling

variable {K : Type} [Field K] [CharZero K] {LieAlg : Type} [LieRing LieAlg] [LieAlgebra K LieAlg] [LieAlgebra.IsKilling K LieAlg]
  [FiniteDimensional K LieAlg] (H : LieSubalgebra K LieAlg) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H LieAlg]

def positiveRoots : Finset (Weight K H LieAlg) :=
  Finset.univ.filter (fun χ => χ.IsNonZero ∧
    Fintype.equivFin (Weight K H LieAlg) χ < Fintype.equivFin (Weight K H LieAlg) (-χ))

theorem neg_weight_ne_self (χ : Weight K H LieAlg) (h : χ.IsNonZero) : -χ ≠ χ := by
  intro e
  apply h
  have e2 := congrArg (fun w : Weight K H LieAlg => (w : H → K)) e
  simp only [Weight.coe_neg] at e2
  show (χ : H → K) = 0
  funext x
  have hx := congrFun e2 x
  simp only [Pi.neg_apply] at hx
  have h2 : (2 : K) * χ x = 0 := by linear_combination -hx
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 two_ne_zero
  · exact h3

theorem isNonZero_of_mem_positiveRoots (χ : Weight K H LieAlg) (h : χ ∈ positiveRoots H) : χ.IsNonZero := by
  simp only [positiveRoots, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1

theorem mem_positiveRoots_or_neg (χ : Weight K H LieAlg) (h : χ.IsNonZero) : χ ∈ positiveRoots H ∨ -χ ∈ positiveRoots H := by
  have hNonzero := neg_weight_ne_self H χ h
  rcases lt_or_gt_of_ne (fun e => hNonzero ((Fintype.equivFin _).injective e).symm) with hl | hl
  · left
    simp only [positiveRoots, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h, hl⟩
  · right
    simp only [positiveRoots, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]
    exact ⟨h.neg, hl⟩

theorem not_both_mem_positiveRoots (χ : Weight K H LieAlg) (h1 : χ ∈ positiveRoots H) (h2 : -χ ∈ positiveRoots H) : False := by
  simp only [positiveRoots, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg] at h1 h2
  exact absurd (h1.2.trans h2.2) (lt_irrefl _)

theorem card_roots_eq_two_mul :
    (Finset.univ.filter (fun χ : Weight K H LieAlg => χ.IsNonZero)).card = 2 * (positiveRoots H).card := by
  classical
  have hu : Finset.univ.filter (fun χ : Weight K H LieAlg => χ.IsNonZero) =
      positiveRoots H ∪ (positiveRoots H).image (fun χ => -χ) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      rcases mem_positiveRoots_or_neg H χ h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨-χ, h', neg_neg χ⟩
    · rintro (h' | ⟨ψ, hψ, rfl⟩)
      · exact isNonZero_of_mem_positiveRoots H χ h'
      · exact (isNonZero_of_mem_positiveRoots H ψ hψ).neg
  have hd : Disjoint (positiveRoots H) ((positiveRoots H).image (fun χ => -χ)) := by
    rw [Finset.disjoint_left]
    intro χ h1 h2
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp h2
    exact not_both_mem_positiveRoots H ψ hψ h1
  rw [hu, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ neg_injective, two_mul]

theorem card_positiveRoots_eq_finrank [Nontrivial H] (hn : finrank K LieAlg = 3 * finrank K H.toSubmodule) :
    (positiveRoots H).card = finrank K H.toSubmodule := by
  have := finrank_eq_cartan_add_roots H
  rw [card_roots_eq_two_mul] at this
  omega

theorem positiveRoots_span_top :
    ⊤ ≤ Submodule.span K (Set.range (fun σ : positiveRoots H => Weight.toLinear K H LieAlg (σ : Weight K H LieAlg))) := by
  rw [← LieAlgebra.IsKilling.span_weight_isNonZero_eq_top (K := K) (L := LieAlg) (H := H)]
  apply Submodule.span_le.mpr
  rintro _ ⟨χ, hχ, rfl⟩
  rcases mem_positiveRoots_or_neg H χ hχ with h | h
  · exact Submodule.subset_span ⟨⟨χ, h⟩, rfl⟩
  · have e : Weight.toLinear K H LieAlg χ = -(Weight.toLinear K H LieAlg (-χ)) := by
      ext x; simp
    rw [e]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨-χ, h⟩, rfl⟩)

theorem positiveRoots_linearIndependent [Nontrivial H] (hn : finrank K LieAlg = 3 * finrank K H.toSubmodule) :
    LinearIndependent K (fun σ : positiveRoots H => Weight.toLinear K H LieAlg (σ : Weight K H LieAlg)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank (positiveRoots_span_top H)
  rw [Fintype.card_coe, card_positiveRoots_eq_finrank H hn, Subspace.dual_finrank_eq]
  rfl

theorem sum_of_roots_not_root [Nontrivial H] (hn : finrank K LieAlg = 3 * finrank K H.toSubmodule) (σ τ : Weight K H LieAlg)
    (hσ : σ ∈ positiveRoots H) (hτ : τ ∈ positiveRoots H) (hNonzero : σ ≠ τ) (ε : K) (hε : ε = 1 ∨ ε = -1)
    (γ : Weight K H LieAlg) : (γ : H → K) ≠ ε • (σ : H → K) + τ := by
  classical
  intro hγ
  have hcard : Fintype.card (positiveRoots H) = finrank K (Module.Dual K H) := by
    rw [Fintype.card_coe, card_positiveRoots_eq_finrank H hn, Subspace.dual_finrank_eq]
    rfl
  have : Nonempty (positiveRoots H) := ⟨⟨σ, hσ⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank (positiveRoots_linearIndependent H hn) hcard
  have hb : ∀ κ, b κ = Weight.toLinear K H LieAlg (κ : Weight K H LieAlg) := fun κ => by
    simp [b]
  have hστ : (⟨σ, hσ⟩ : positiveRoots H) ≠ ⟨τ, hτ⟩ := fun e => hNonzero (congrArg Subtype.val e)
  have key : ∀ (ρ : positiveRoots H) (δ : K), (γ : H → K) = δ • ((ρ : Weight K H LieAlg) : H → K) → False := by
    intro ρ δ hρ
    have hrel : δ • b ρ = ε • b ⟨σ, hσ⟩ + b ⟨τ, hτ⟩ := by
      rw [hb, hb, hb]
      ext x
      have := congrFun (hρ.symm.trans hγ) x
      simpa using this
    have h1 := congrArg (fun y => b.repr y ⟨τ, hτ⟩) hrel
    have h2 := congrArg (fun y => b.repr y ⟨σ, hσ⟩) hrel
    simp only [map_add, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply,
      smul_eq_mul] at h1 h2
    by_cases hRhoEq9 : ρ = ⟨τ, hτ⟩
    · subst hRhoEq9
      simp only [hστ, Ne.symm hστ, if_true, if_false, mul_zero, mul_one, add_zero] at h2
      rcases hε with rfl | rfl
      · exact one_ne_zero h2.symm
      · exact neg_ne_zero.mpr one_ne_zero h2.symm
    · simp only [hRhoEq9, hστ, if_true, if_false, mul_zero, zero_add] at h1
      exact one_ne_zero h1.symm
  by_cases hz : γ.IsNonZero
  · rcases mem_positiveRoots_or_neg H γ hz with h | h
    · exact key ⟨γ, h⟩ 1 (by simp)
    · exact key ⟨-γ, h⟩ (-1) (by ext x; simp)
  · have h0 : ε • (σ : H → K) + τ = 0 := by rw [← hγ]; exact not_not.mp hz
    rcases hε with rfl | rfl
    · apply not_both_mem_positiveRoots H σ hσ
      have e : τ = -σ := Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, one_smul, Pi.zero_apply] at this
        simp only [Weight.coe_neg, Pi.neg_apply]
        linear_combination this
      rw [← e]
      exact hτ
    · apply hNonzero
      exact Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, neg_smul, one_smul, Pi.neg_apply, Pi.zero_apply] at this
        linear_combination -this

theorem root_coroot_eq_zero [Nontrivial H] (hn : finrank K LieAlg = 3 * finrank K H.toSubmodule) (σ τ : Weight K H LieAlg)
    (hσ : σ ∈ positiveRoots H) (hτ : τ ∈ positiveRoots H) (hNonzero : σ ≠ τ) : τ (coroot σ) = 0 := by
  classical
  have hSigmaNeZero : (σ : H → K) ≠ 0 := isNonZero_of_mem_positiveRoots H σ hσ
  have hNegSigmaNeZero : (-(σ : H → K)) ≠ 0 := neg_ne_zero.mpr hSigmaNeZero
  have htop : chainTopCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (σ : H → K) τ hSigmaNeZero
    have h2 : genWeightSpace LieAlg ((1 : ℕ) • (σ : H → K) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact sum_of_roots_not_root H hn σ τ hσ hτ hNonzero 1 (Or.inl rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot LieAlg (σ : H → K) τ hSigmaNeZero).exists ≤ 1 :=
      Nat.find_le h2
    omega
  have hbot : chainBotCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (-(σ : H → K)) τ hNegSigmaNeZero
    have h2 : genWeightSpace LieAlg ((1 : ℕ) • (-(σ : H → K)) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact sum_of_roots_not_root H hn σ τ hσ hτ hNonzero (-1) (Or.inr rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot LieAlg (-(σ : H → K)) τ hNegSigmaNeZero).exists ≤ 1 :=
      Nat.find_le h2
    show chainTopCoeff (-(σ : H → K)) τ = 0
    omega
  have hlen := chainTopCoeff_add_chainBotCoeff σ τ
  rw [htop, hbot] at hlen
  rw [apply_coroot_eq_cast', ← hlen, htop]
  simp

end FiniteFamilies


section InjectiveMaps
open LieModule LieAlgebra Module LieAlgebra.IsKilling

theorem linearIndependent_sl2_basis {K LieAlg : Type} [Field K] [CharZero K] [LieRing LieAlg] [LieAlgebra K LieAlg] {r : ℕ}
    (e : Fin r × Fin 3 → LieAlg)
    (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i)
    (h0 : ∀ σ, e (σ, 0) ≠ 0) (h2 : ∀ σ, e (σ, 2) ≠ 0) : LinearIndependent K e := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∀ (τ : Fin r) (v : Fin r × Fin 3 → K), ⁅e (τ, 1), ∑ i, v i • e i⁆ =
      ∑ i, (v i * (if τ = i.1 then 1 - ((i.2 : ℕ) : K) else 0)) • e i := by
    intro τ v
    rw [lie_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_smul, ht, smul_smul]
  have hA : ∀ (τ : Fin r) (v : Fin r × Fin 3 → K), ⁅e (τ, 1), ∑ i, v i • e i⁆ =
      v (τ, 0) • e (τ, 0) - v (τ, 2) • e (τ, 2) := by
    intro τ v
    rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single τ]
    · simp only [Fin.sum_univ_three, if_true]
      simp
      module
    · intro σ _ hσ
      simp [Ne.symm hσ]
    · simp
  have e1 : ∀ τ, c (τ, 0) • e (τ, 0) - c (τ, 2) • e (τ, 2) = 0 := fun τ => by rw [← hA, hc, lie_zero]
  have e2 : ∀ τ, c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2) = 0 := by
    intro τ
    have h := hA τ (fun i => c i * (if τ = i.1 then 1 - ((i.2 : ℕ) : K) else 0))
    rw [← hsum, hc, lie_zero, lie_zero] at h
    simp at h
    calc c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2) =
        c (τ, 0) • e (τ, 0) - (c (τ, 2) * (1 - 2)) • e (τ, 2) := by module
      _ = 0 := h.symm
  have hc0 : ∀ τ, c (τ, 0) = 0 := by
    intro τ
    have h3 : (2 : K) • (c (τ, 0) • e (τ, 0)) = 0 := by
      rw [two_smul]
      calc c (τ, 0) • e (τ, 0) + c (τ, 0) • e (τ, 0) =
          (c (τ, 0) • e (τ, 0) - c (τ, 2) • e (τ, 2)) + (c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2)) := by abel
        _ = 0 := by rw [e1, e2, add_zero]
    rcases smul_eq_zero.mp h3 with h | h
    · exact absurd h two_ne_zero
    · exact (smul_eq_zero.mp h).resolve_right (h0 τ)
  have hComm12 : ∀ τ, c (τ, 2) = 0 := by
    intro τ
    have h := e1 τ
    rw [hc0 τ, zero_smul, zero_sub, neg_eq_zero] at h
    exact (smul_eq_zero.mp h).resolve_right (h2 τ)
  have hc1 : ∀ τ, c (τ, 1) = 0 := by
    intro τ
    have h := congrArg (fun y => ⁅y, e (τ, 0)⁆) hc
    simp only [sum_lie, zero_lie, smul_lie] at h
    rw [Fintype.sum_prod_type, Finset.sum_eq_single τ] at h
    · simp only [Fin.sum_univ_three, hc0, hComm12, zero_smul, zero_add, add_zero] at h
      rw [ht] at h
      simp at h
      exact h.resolve_right (h0 τ)
    · intro σ _ hσ
      simp only [Fin.sum_univ_three, hc0, hComm12, zero_smul, zero_add, add_zero]
      rw [ht]
      simp [hσ]
    · simp
  intro i
  obtain ⟨τ, k⟩ := i
  fin_cases k
  · exact hc0 τ
  · exact hc1 τ
  · exact hComm12 τ

variable {K : Type} [Field K] [CharZero K] {LieAlg : Type} [LieRing LieAlg] [LieAlgebra K LieAlg] [LieAlgebra.IsKilling K LieAlg]
  [FiniteDimensional K LieAlg] (H : LieSubalgebra K LieAlg) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H LieAlg]

theorem exists_sl2_product_basis [Nontrivial H] (hn : finrank K LieAlg = 3 * finrank K H.toSubmodule)
    (hab : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) :
    ∃ (e : Module.Basis (Fin (finrank K H.toSubmodule) × Fin 3) K LieAlg) (α : Fin (finrank K H.toSubmodule) → H → K),
      (∀ σ, e (σ, 1) ∈ H) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i) ∧
      (∀ σ (h : H), ⁅(h : LieAlg), e (σ, 0)⁆ = α σ h • e (σ, 0) ∧ ⁅(h : LieAlg), e (σ, 2)⁆ = -(α σ h) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) := by
  classical
  have hcard := card_positiveRoots_eq_finrank H hn
  let eqv : Fin (finrank K H.toSubmodule) ≃ positiveRoots H :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let α : Fin (finrank K H.toSubmodule) → Weight K H LieAlg := fun σ => (eqv σ : Weight K H LieAlg)
  have hAlphaMem : ∀ σ, α σ ∈ positiveRoots H := fun σ => (eqv σ).2
  have hAlphaInj : Function.Injective α := fun a b h => eqv.injective (Subtype.ext h)
  choose hT x0 negRoot hTriple6 hEMem10 hXTwoMem using fun σ => exists_isSl2Triple_of_weight_isNonZero (isNonZero_of_mem_positiveRoots H _ (hAlphaMem σ))
  have hx0 : ∀ σ, x0 σ ∈ rootSpace H (α σ) ∧ x0 σ ≠ 0 := fun σ => ⟨hEMem10 σ, (hTriple6 σ).e_ne_zero⟩
  have hx2 : ∀ σ, negRoot σ ∈ rootSpace H (-(α σ)) ∧ negRoot σ ≠ 0 := fun σ => ⟨hXTwoMem σ, (hTriple6 σ).f_ne_zero⟩
  let hh : Fin (finrank K H.toSubmodule) → LieAlg := fun σ => (2⁻¹ : K) • ((coroot (α σ) : H) : LieAlg)
  have hCorootMem : ∀ σ, hh σ ∈ H := fun σ => H.smul_mem _ (coroot (α σ)).2
  have hPairing : ∀ σ τ, (α τ) (coroot (α σ)) = if σ = τ then 2 else 0 := by
    intro σ τ
    split_ifs with h
    · subst h
      exact root_apply_coroot (isNonZero_of_mem_positiveRoots H _ (hAlphaMem σ))
    · exact root_coroot_eq_zero H hn _ _ (hAlphaMem σ) (hAlphaMem τ) (fun e => h (hAlphaInj e))
  have hact : ∀ σ (x : LieAlg) (χ : H → K), x ∈ rootSpace H χ → ⁅hh σ, x⁆ = ((2⁻¹ : K) * χ (coroot (α σ))) • x := by
    intro σ x χ hx
    have := lie_eq_smul_of_mem_rootSpace hx (coroot (α σ))
    rw [LieSubalgebra.coe_bracket_of_module] at this
    show ⁅(2⁻¹ : K) • ((coroot (α σ) : H) : LieAlg), x⁆ = _
    rw [smul_lie, this, smul_smul]
  let e : Fin (finrank K H.toSubmodule) × Fin 3 → LieAlg := fun i => ![x0 i.1, hh i.1, negRoot i.1] i.2
  have ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i := by
    intro σ i
    obtain ⟨τ, k⟩ := i
    fin_cases k
    · show ⁅hh σ, x0 τ⁆ = _
      rw [hact σ _ _ (hx0 τ).1, hPairing]
      by_cases h : σ = τ <;> simp [h, e]
    · show ⁅hh σ, hh τ⁆ = _
      rw [hab _ (hCorootMem σ) _ (hCorootMem τ)]
      simp
    · show ⁅hh σ, negRoot τ⁆ = _
      rw [hact σ _ _ (hx2 τ).1, Pi.neg_apply, hPairing]
      by_cases h : σ = τ
      · simp [h, e]
        norm_num
      · simp [h, e]
  have hli : LinearIndependent K e := linearIndependent_sl2_basis e ht (fun σ => (hx0 σ).2) (fun σ => (hx2 σ).2)
  have hc : Fintype.card (Fin (finrank K H.toSubmodule) × Fin 3) = finrank K LieAlg := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hn, mul_comm]
  have : Nonempty (Fin (finrank K H.toSubmodule) × Fin 3) := ⟨(⟨0, Module.finrank_pos⟩, 0)⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hc, fun σ => α σ, ?_, ?_, ?_, ?_⟩
  · intro σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact hCorootMem σ
  · intro σ i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact ht σ i
  · intro σ h
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    refine ⟨?_, ?_⟩
    · have := lie_eq_smul_of_mem_rootSpace (hx0 σ).1 h
      rw [LieSubalgebra.coe_bracket_of_module] at this
      exact this
    · have := lie_eq_smul_of_mem_rootSpace (hx2 σ).1 h
      rw [LieSubalgebra.coe_bracket_of_module, Pi.neg_apply] at this
      exact this
  · intro σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    show ⁅x0 σ, negRoot σ⁆ = (2 : K) • hh σ
    rw [(hTriple6 σ).lie_e_f, (hTriple6 σ).h_eq_coroot (isNonZero_of_mem_positiveRoots H _ (hAlphaMem σ)) (hEMem10 σ) (hXTwoMem σ)]
    simp only [hh, smul_smul]
    norm_num

end InjectiveMaps


section MatrixActions
open LieModule LieAlgebra Module

theorem algebraicClosure_isAlgClosed : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ

variable {n : ℕ} (L : LieLattice2 n) (K : Type) [Field K] [CharZero K]

theorem castVec_sum_smul {ι : Type} (s : Finset ι) (c : ι → ℚ) (v : ι → Fin n → ℚ) :
    castVec K (∑ j ∈ s, c j • v j) = ∑ j ∈ s, algebraMap ℚ K (c j) • castVec K (v j) := by
  funext i
  simp [castVec, map_sum, map_mul, Finset.sum_apply]

theorem finrank_torusSubalgebra (𝔱 : Submodule ℚ (Fin n → ℚ)) (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) :
    finrank K (torusSubalgebra2 L K 𝔱 hab).toSubmodule = finrank ℚ 𝔱 := by
  let b := Module.finBasis ℚ 𝔱
  have hli : LinearIndependent K (fun j => embedRat L K (b j : Fin n → ℚ)) := by
    have h1 := linearIndependent_castVec K (fun j => (b j : Fin n → ℚ))
      (b.linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype _))
    exact h1.map' (toCarrierEquiv L K).toLinearMap (LinearEquiv.ker _)
  have hSpanRange : Submodule.span K (Set.range fun j => embedRat L K (b j : Fin n → ℚ)) = torusSpan L K 𝔱 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨b j, (b j).2, rfl⟩
    · rw [torusSpan, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hs := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hs
      have e : embedRat L K x = ∑ j, algebraMap ℚ K (b.repr ⟨x, hx⟩ j) • embedRat L K (b j : Fin n → ℚ) := by
        show toCarrierEquiv L K (castVec K x) = _
        conv_lhs => rw [← hs]
        rw [castVec_sum_smul, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        rfl
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  show finrank K (torusSpan L K 𝔱) = _
  rw [← hSpanRange, finrank_span_eq_card hli, Fintype.card_fin]

theorem exists_algebraic_sl2_basis (D : Datum2) (𝔱 : RationalSubspace D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) (algebraicClosure ℚ ℂ) (StructLieAlgebra D.L (algebraicClosure ℚ ℂ)))
      (α : Fin r → StructLieAlgebra D.L (algebraicClosure ℚ ℂ) → algebraicClosure ℚ ℂ), r = finrank ℚ 𝔱 ∧
      (∀ σ, e (σ, 1) ∈ torusSpan D.L (algebraicClosure ℚ ℂ) 𝔱) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : algebraicClosure ℚ ℂ) else 0) • e i) ∧
      (∀ σ (x : StructLieAlgebra D.L (algebraicClosure ℚ ℂ)), x ∈ torusSpan D.L (algebraicClosure ℚ ℂ) 𝔱 →
        ⁅x, e (σ, 0)⁆ = α σ x • e (σ, 0) ∧ ⁅x, e (σ, 2)⁆ = -(α σ x) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : algebraicClosure ℚ ℂ) • e (σ, 1)) := by
  classical
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hJt : D.y₀ ∈ Submodule.span ℝ ((fun (x : Fin D.n → ℚ) (i : Fin D.n) => (x i : ℝ)) '' (𝔱 : Set (Fin D.n → ℚ))) :=
    h.1.1.2.2
  have := algebraicClosure_isAlgClosed
  have := isKilling_of_period_point D.L (algebraicClosure ℚ ℂ) D.mem
  have := torusSubalgebra_isCartan D.L (algebraicClosure ℚ ℂ) 𝔱 hab hc
    (fun b hb => ad_torus_isSemisimple D.L D.y₀ D.mem 𝔱 hab hJt (algebraicClosure ℚ ℂ) b hb)
  have hfH := finrank_torusSubalgebra D.L (algebraicClosure ℚ ℂ) 𝔱 hab
  have hnt : Nontrivial (torusSubalgebra2 D.L (algebraicClosure ℚ ℂ) 𝔱 hab) :=
    Module.nontrivial_of_finrank_pos (R := algebraicClosure ℚ ℂ) (by
      show 0 < finrank (algebraicClosure ℚ ℂ) (torusSubalgebra2 D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule
      rw [hfH]; exact hpos)
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have h3 := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h3
    exact h3
  have hn : finrank (algebraicClosure ℚ ℂ) (StructLieAlgebra D.L (algebraicClosure ℚ ℂ)) =
      3 * finrank (algebraicClosure ℚ ℂ) (torusSubalgebra2 D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule := by
    rw [hfH, ← hn3]
    exact Module.finrank_fin_fun (algebraicClosure ℚ ℂ)
  obtain ⟨e, α, h1, h2, h3, h4⟩ := exists_sl2_product_basis (torusSubalgebra2 D.L (algebraicClosure ℚ ℂ) 𝔱 hab) hn
    (fun x hx y hy => torusSpan_bracket_eq_zero D.L (algebraicClosure ℚ ℂ) 𝔱 hab x y hx hy)
  refine ⟨_, e, fun σ x => if hx : x ∈ torusSubalgebra2 D.L (algebraicClosure ℚ ℂ) 𝔱 hab then α σ ⟨x, hx⟩ else 0,
    hfH, h1, h2, ?_, h4⟩
  intro σ x hx
  have hxH : x ∈ torusSubalgebra2 D.L (algebraicClosure ℚ ℂ) 𝔱 hab := hx
  simp only [dif_pos hxH]
  exact h3 σ ⟨x, hxH⟩

end MatrixActions

section AdjointRepresentation
open Module
variable {K : Type} [Field K] [CharZero K] {LieAlg : Type} [LieRing LieAlg] [LieAlgebra K LieAlg] {r : ℕ}

abbrev weightCoeff (K : Type) [Field K] {r : ℕ} (σ : Fin r) (i : Fin r × Fin 3) : K :=
  if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0

theorem fin_three_cases2 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem fin_two_val : ((2 : Fin 3) : ℕ) = 2 := rfl

theorem eq_of_weightCoeff_ne_zero {σ : Fin r} {i : Fin r × Fin 3} (h : weightCoeff K σ i ≠ 0) : σ = i.1 := by
  unfold weightCoeff at h
  split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

theorem one_sub_ne_zero_of_ne_one (a : Fin 3) (ha : a ≠ 1) : (1 : K) - ((a : ℕ) : K) ≠ 0 := by
  rcases fin_three_cases2 a with rfl | rfl | rfl
  · simp
  · exact absurd rfl ha
  · rw [fin_two_val]; norm_num

theorem eq_zero_of_weightCoeff_eq_one (s : Fin r) (i : Fin r × Fin 3) (h : weightCoeff K s i = 1) : i = (s, 0) := by
  obtain ⟨t, k⟩ := i
  unfold weightCoeff at h
  split_ifs at h with hst
  · subst hst
    rcases fin_three_cases2 k with rfl | rfl | rfl
    · rfl
    · simp at h
    · rw [fin_two_val] at h; norm_num at h
  · norm_num at h

theorem eq_two_of_weightCoeff_eq_neg_one (s : Fin r) (i : Fin r × Fin 3) (h : weightCoeff K s i = -1) : i = (s, 2) := by
  obtain ⟨t, k⟩ := i
  unfold weightCoeff at h
  split_ifs at h with hst
  · subst hst
    rcases fin_three_cases2 k with rfl | rfl | rfl
    · simp at h; norm_num at h
    · simp at h
    · rfl
  · norm_num at h

theorem weightCoeff_eq_of_repr_ne_zero (e : Basis (Fin r × Fin 3) K LieAlg) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightCoeff K σ i • e i)
    (v : LieAlg) (l : Fin r → K) (hWitness : ∀ σ, ⁅e (σ, 1), v⁆ = l σ • v) (i : Fin r × Fin 3) (hi : e.repr v i ≠ 0)
    (σ : Fin r) : weightCoeff K σ i = l σ := by
  have h1 : ⁅e (σ, 1), v⁆ = ∑ j, (e.repr v j * weightCoeff K σ j) • e j := by
    conv_lhs => rw [← e.sum_repr v]
    rw [lie_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lie_smul, ht, smul_smul]
  have h2 := congrArg (fun w => e.repr w i) (hWitness σ)
  simp only [h1, Basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  have h3 : (weightCoeff K σ i - l σ) * e.repr v i = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · linear_combination h
  · exact absurd h hi

theorem equivariant_scalar_on_block (e : Basis (Fin r × Fin 3) K LieAlg) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightCoeff K σ i • e i)
    (hBracket6 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1))
    (w : LieAlg →ₗ[K] LieAlg) (hw : ∀ x y : LieAlg, w ⁅x, y⁆ = ⁅x, w y⁆) (s : Fin r) :
    ∀ k, w (e (s, k)) = e.repr (w (e (s, 0))) (s, 0) • e (s, k) := by
  have hUniqueIndex : ∀ (k : Fin 3) (c : K), weightCoeff K s (s, k) = c → (∀ i, weightCoeff K s i = c → i = (s, k)) →
      w (e (s, k)) = e.repr (w (e (s, k))) (s, k) • e (s, k) := by
    intro k c hc huniq
    have hWitness : ∀ σ, ⁅e (σ, 1), w (e (s, k))⁆ = weightCoeff K σ (s, k) • w (e (s, k)) := by
      intro σ; rw [← hw, ht, map_smul]
    have hz : ∀ i, i ≠ (s, k) → e.repr (w (e (s, k))) i = 0 := by
      intro i hi
      by_contra hNonzero
      exact hi (huniq i ((weightCoeff_eq_of_repr_ne_zero e ht _ _ hWitness i hNonzero s).trans hc))
    conv_lhs => rw [← e.sum_repr (w (e (s, k)))]
    rw [Finset.sum_eq_single (s, k) (fun i _ hi => by rw [hz i hi, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
  have h0 := hUniqueIndex 0 1 (by simp [weightCoeff]) (fun i hi => eq_zero_of_weightCoeff_eq_one s i hi)
  have h2 := hUniqueIndex 2 (-1) (by simp only [weightCoeff]; rw [fin_two_val]; norm_num)
    (fun i hi => eq_two_of_weightCoeff_eq_neg_one s i hi)
  set a := e.repr (w (e (s, 0))) (s, 0)
  set b := e.repr (w (e (s, 2))) (s, 2)
  have hNonzero : e (s, 1) ≠ 0 := e.ne_zero _
  have hb : w (e (s, 1)) = b • e (s, 1) := by
    have h5 := hw (e (s, 0)) (e (s, 2))
    rw [hBracket6, h2, lie_smul, hBracket6, map_smul, smul_comm b (2 : K)] at h5
    exact smul_right_injective LieAlg (two_ne_zero) h5
  have hab : a = b := by
    have h1 := hw (e (s, 2)) (e (s, 0))
    have hl : ⁅e (s, 2), e (s, 0)⁆ = -((2 : K) • e (s, 1)) := by rw [← lie_skew, hBracket6]
    rw [hl, h0, lie_smul, hl, map_neg, map_smul, hb, smul_neg, smul_smul, smul_smul, neg_inj] at h1
    have hInj := smul_left_injective K hNonzero h1
    linear_combination (-(1 : K) / 2) * hInj
  intro k
  rcases fin_three_cases2 k with rfl | rfl | rfl
  · exact h0
  · rw [hb, hab]
  · rw [h2, hab]

theorem bracket_within_block (e : Basis (Fin r × Fin 3) K LieAlg) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightCoeff K σ i • e i)
    (hBracket6 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (a b : Fin 3) :
    ∃ (c : K) (m : Fin 3), ⁅e (s, a), e (s, b)⁆ = c • e (s, m) := by
  rcases fin_three_cases2 a with rfl | rfl | rfl <;> rcases fin_three_cases2 b with rfl | rfl | rfl
  · exact ⟨0, 0, by simp⟩
  · exact ⟨-1, 0, by rw [← lie_skew, ht]; simp [weightCoeff]⟩
  · exact ⟨2, 1, hBracket6 s⟩
  · exact ⟨1, 0, by rw [ht]; simp [weightCoeff]⟩
  · exact ⟨0, 1, by simp⟩
  · exact ⟨-1, 2, by rw [ht]; simp only [weightCoeff]; rw [fin_two_val]; norm_num⟩
  · exact ⟨-2, 1, by rw [← lie_skew, hBracket6, neg_smul]⟩
  · exact ⟨1, 2, by rw [← lie_skew, ht]; simp only [weightCoeff]; rw [fin_two_val]; norm_num⟩
  · exact ⟨0, 2, by simp⟩

theorem bracket_across_blocks_eq_zero (e : Basis (Fin r × Fin 3) K LieAlg) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightCoeff K σ i • e i)
    (s t : Fin r) (hst : s ≠ t) (a b : Fin 3) : ⁅e (s, a), e (t, b)⁆ = 0 := by
  by_cases ha : a = 1
  · subst ha; rw [ht]; simp [weightCoeff, hst]
  by_cases hb : b = 1
  · subst hb; rw [← lie_skew, ht]; simp [weightCoeff, Ne.symm hst]
  have hWitness : ∀ σ, ⁅e (σ, 1), ⁅e (s, a), e (t, b)⁆⁆ =
      (weightCoeff K σ (s, a) + weightCoeff K σ (t, b)) • ⁅e (s, a), e (t, b)⁆ := by
    intro σ
    rw [leibniz_lie, ht, ht, smul_lie, lie_smul, add_smul]
  apply e.repr.injective
  ext i
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hi
  have j := weightCoeff_eq_of_repr_ne_zero e ht _ _ hWitness i hi
  have h1 : weightCoeff K s i ≠ 0 := by
    rw [j s]; simp only [weightCoeff, if_neg hst, add_zero]; exact one_sub_ne_zero_of_ne_one a ha
  have h2 : weightCoeff K t i ≠ 0 := by
    rw [j t]; simp only [weightCoeff, if_neg (Ne.symm hst), zero_add]; exact one_sub_ne_zero_of_ne_one b hb
  exact hst ((eq_of_weightCoeff_ne_zero h1).trans (eq_of_weightCoeff_ne_zero h2).symm)

def blockProjection2 (e : Basis (Fin r × Fin 3) K LieAlg) (s : Fin r) : LieAlg →ₗ[K] LieAlg :=
  e.constr K (fun i => if i.1 = s then e i else 0)

theorem blockProjection_basis (e : Basis (Fin r × Fin 3) K LieAlg) (s : Fin r) (i : Fin r × Fin 3) :
    blockProjection2 e s (e i) = if i.1 = s then e i else 0 := by
  rw [blockProjection2, Basis.constr_basis]

theorem blockProjection_bracket (e : Basis (Fin r × Fin 3) K LieAlg) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightCoeff K σ i • e i)
    (hBracket6 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (x y : LieAlg) :
    blockProjection2 e s ⁅x, y⁆ = ⁅x, blockProjection2 e s y⁆ := by
  have hb : ∀ i j, blockProjection2 e s ⁅e i, e j⁆ = ⁅e i, blockProjection2 e s (e j)⁆ := by
    rintro ⟨t, a⟩ ⟨t', b⟩
    rw [blockProjection_basis]
    by_cases hKeyEq6 : t = t'
    · subst hKeyEq6
      obtain ⟨c, m, hEqSmul⟩ := bracket_within_block e ht hBracket6 t a b
      rw [hEqSmul, map_smul, blockProjection_basis]
      by_cases htSpec : t = s
      · subst htSpec; simp [hEqSmul]
      · simp [htSpec]
    · rw [bracket_across_blocks_eq_zero e ht t t' hKeyEq6 a b, map_zero]
      split_ifs <;> simp [bracket_across_blocks_eq_zero e ht t t' hKeyEq6 a b]
  rw [← e.sum_repr x, ← e.sum_repr y]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, hb]

end AdjointRepresentation

section AdjointMaps
open Module
variable {n : ℕ} (L : LieLattice2 n) (K : Type) [Field K] [CharZero K]

theorem ad_map_ringHom4 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin n → R) :
    (ad L R x).map f = ad L S (fun i => f (x i)) := by
  ext a b
  simp [ad_eq_sum_smul, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

def adCommutant : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) where
  carrier := {W | ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W}
  add_mem' {a b} ha hb i := by
    simp only [Set.mem_setOf_eq] at ha hb
    rw [add_mul, mul_add, ha i, hb i]
  zero_mem' i := by simp
  smul_mem' c W hW i := by
    simp only [Set.mem_setOf_eq] at hW
    rw [smul_mul_assoc, mul_smul_comm, hW i]

theorem mem_adCommutant (W : Matrix (Fin n) (Fin n) ℚ) :
    W ∈ adCommutant L ↔ ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W := Iff.rfl

theorem commutes_ad_of_commutes_basis {R : Type} [CommRing R] (P : Matrix (Fin n) (Fin n) R)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * P) (x : Fin n → R) :
    P * ad L R x = ad L R x * P := by
  rw [ad_eq_sum_smul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hP i]

theorem structure_matrix_map_algebraMap (i : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) = ((L.c i).map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
  ext a b; simp

theorem map_commutes_of_mem_adCommutant (W : Matrix (Fin n) (Fin n) ℚ) (hW : W ∈ adCommutant L) (i : Fin n) :
    W.map (algebraMap ℚ K) * (L.c i).map (Int.cast : ℤ → K) =
      (L.c i).map (Int.cast : ℤ → K) * W.map (algebraMap ℚ K) := by
  rw [structure_matrix_map_algebraMap L K, ← Matrix.map_mul, ← Matrix.map_mul, (mem_adCommutant L W).mp hW i]

def matrixEndo (P : Matrix (Fin n) (Fin n) K) : StructLieAlgebra L K →ₗ[K] StructLieAlgebra L K :=
  (toCarrierEquiv L K).toLinearMap ∘ₗ P.mulVecLin ∘ₗ (toCarrierEquiv L K).symm.toLinearMap

theorem matrixEndo_apply (P : Matrix (Fin n) (Fin n) K) (v : StructLieAlgebra L K) :
    matrixEndo L K P v = toCarrierEquiv L K (P *ᵥ (toCarrierEquiv L K).symm v) := rfl

theorem matrixEndo_smul (c : K) (P : Matrix (Fin n) (Fin n) K) (v : StructLieAlgebra L K) :
    matrixEndo L K (c • P) v = c • matrixEndo L K P v := by
  rw [matrixEndo_apply, matrixEndo_apply, Matrix.smul_mulVec, map_smul]

def matrixEndoAt (v : StructLieAlgebra L K) : Matrix (Fin n) (Fin n) K →ₗ[K] StructLieAlgebra L K where
  toFun P := matrixEndo L K P v
  map_add' P Q := by rw [matrixEndo_apply, matrixEndo_apply, matrixEndo_apply, Matrix.add_mulVec, map_add]
  map_smul' c P := by rw [matrixEndo_smul, RingHom.id_apply]

theorem matrixEndo_bracket (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) (x y : StructLieAlgebra L K) :
    matrixEndo L K P ⁅x, y⁆ = ⁅x, matrixEndo L K P y⁆ := by
  rw [matrixEndo_apply, matrixEndo_apply, bracket_eq_ad_mulVec, bracket_eq_ad_mulVec, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, commutes_ad_of_commutes_basis L P hP]

theorem exists_matrix_of_equivariant (f : StructLieAlgebra L K →ₗ[K] StructLieAlgebra L K) (hf : ∀ x y : StructLieAlgebra L K, f ⁅x, y⁆ = ⁅x, f y⁆) :
    ∃ P : Matrix (Fin n) (Fin n) K, matrixEndo L K P = f ∧
      ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P := by
  refine ⟨LinearMap.toMatrix' ((toCarrierEquiv L K).symm.toLinearMap ∘ₗ f ∘ₗ (toCarrierEquiv L K).toLinearMap), ?_, ?_⟩
  · apply LinearMap.ext; intro v
    rw [matrixEndo_apply, LinearMap.toMatrix'_mulVec]
    rfl
  · intro i
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro y
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    have h := hf (toCarrierEquiv L K (Pi.single i 1)) (toCarrierEquiv L K y)
    simp only [bracket_eq_ad_mulVec, LinearEquiv.symm_apply_apply, ad_single3] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, LinearEquiv.symm_apply_apply]

theorem exists_rational_commutant_decomposition (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) :
    ∃ (d : ℕ) (l : Fin d → K) (V : Fin d → Matrix (Fin n) (Fin n) ℚ), (∀ k, V k ∈ adCommutant L) ∧
      P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
  obtain ⟨d, l, v, hl, hWitness⟩ := exists_rational_decomposition K (fun p : Fin n × Fin n => P p.1 p.2)
  let V : Fin d → Matrix (Fin n) (Fin n) ℚ := fun k => Matrix.of fun a b => v k (a, b)
  have hPDecomp : P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
    ext a b
    have h1 := congrFun hWitness (a, b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castVec] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, V]
    exact h1
  refine ⟨d, l, V, fun k => ?_, hPDecomp⟩
  rw [mem_adCommutant]
  intro i
  have hC := structure_matrix_map_algebraMap L K i
  set C := (L.c i).map (Int.cast : ℤ → ℚ)
  have hsum : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = 0 := by
    have e1 : ∀ k, (V k * C - C * V k).map (algebraMap ℚ K) = (V k).map (algebraMap ℚ K) * C.map (algebraMap ℚ K) -
        C.map (algebraMap ℚ K) * (V k).map (algebraMap ℚ K) := fun k => by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
    have e2 : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = P * C.map (algebraMap ℚ K) - C.map (algebraMap ℚ K) * P := by
      rw [hPDecomp, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e1, smul_sub, smul_mul_assoc, mul_smul_comm]
    rw [e2, ← hC, hP i, sub_self]
  have hw := rational_coeffs_eq_zero_of_indep K l hl (fun k (p : Fin n × Fin n) => (V k * C - C * V k) p.1 p.2) (by
    funext p
    have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) K => M p.1 p.2) hsum
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply, smul_eq_mul] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, castVec, Pi.zero_apply, smul_eq_mul]
    exact h2) k
  exact sub_eq_zero.mp (Matrix.ext fun a b => congrFun hw (a, b))

theorem exists_int_multiple_matrix (W : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (N : ℕ) (ω : Matrix (Fin n) (Fin n) ℤ), 0 < N ∧ ω.map (Int.cast : ℤ → ℚ) = (N : ℚ) • W := by
  classical
  refine ⟨∏ i, ∏ j, (W i j).den, Matrix.of fun i j => (W i j).num * (((∏ i, ∏ j, (W i j).den) / (W i j).den : ℕ) : ℤ),
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (W i j).den_pos, ?_⟩
  ext i j
  have hd : (W i j).den ∣ ∏ i, ∏ j, (W i j).den :=
    (Finset.dvd_prod_of_mem (fun j => (W i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (W i j).den) (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := hd
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hk, Nat.mul_div_cancel_left _ (W i j).den_pos]
  push_cast
  have h1 := Rat.mul_den_eq_num (W i j)
  linear_combination (-(k : ℚ)) * h1

variable {L K}
variable {r : ℕ} (e : Basis (Fin r × Fin 3) K (StructLieAlgebra L K))

def blockScalar (s : Fin r) : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] K where
  toFun W := e.repr (matrixEndo L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0)
  map_add' W W' := by
    rw [Matrix.map_add _ (map_add _), matrixEndo_apply, matrixEndo_apply, matrixEndo_apply, Matrix.add_mulVec, map_add, map_add,
      Finsupp.add_apply]
  map_smul' c W := by
    have h : (c • W).map (algebraMap ℚ K) = (algebraMap ℚ K c) • W.map (algebraMap ℚ K) := by
      ext a b; simp [Matrix.smul_apply, map_mul]
    rw [h, matrixEndo_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]

theorem blockScalar_apply (s : Fin r) (W : Matrix (Fin n) (Fin n) ℚ) :
    blockScalar e s W = e.repr (matrixEndo L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0) := rfl

theorem exists_separating_commutant (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightCoeff K σ i • e i)
    (hBracket6 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s t : Fin r) (hst : s ≠ t) :
    ∃ W ∈ adCommutant L, blockScalar e s W ≠ blockScalar e t W := by
  obtain ⟨P, hPf, hPc⟩ := exists_matrix_of_equivariant L K (blockProjection2 e s) (blockProjection_bracket e ht hBracket6 s)
  obtain ⟨d, l, V, hV, hPDecomp⟩ := exists_rational_commutant_decomposition L K P hPc
  by_contra hCoeffZero27
  push Not at hCoeffZero27
  have key : ∀ u : Fin r, blockProjection2 e s (e (u, 0)) = (∑ k, l k * blockScalar e u (V k)) • e (u, 0) := by
    intro u
    rw [← hPf, hPDecomp]
    have h1 := map_sum (matrixEndoAt L K (e (u, 0))) (fun k => l k • (V k).map (algebraMap ℚ K)) Finset.univ
    simp only [matrixEndoAt, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matrixEndo_smul, equivariant_scalar_on_block e ht hBracket6 _ (matrixEndo_bracket L K _ (map_commutes_of_mem_adCommutant L K _ (hV k))) u 0,
      smul_smul]
    rfl
  have hs := key s
  have hKeyEq6 := key t
  rw [blockProjection_basis, if_pos rfl] at hs
  rw [blockProjection_basis, if_neg (Ne.symm hst)] at hKeyEq6
  have c1 := congrArg (fun v => e.repr v (s, 0)) hs
  simp only [Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at c1
  have c2 : (∑ k, l k * blockScalar e t (V k)) = 0 := by
    rcases smul_eq_zero.mp hKeyEq6.symm with h | h
    · exact h
    · exact absurd h (e.ne_zero _)
  have hSumEq : (∑ k, l k * blockScalar e s (V k)) = ∑ k, l k * blockScalar e t (V k) :=
    Finset.sum_congr rfl fun k _ => by rw [hCoeffZero27 (V k) (hV k)]
  rw [hSumEq, c2] at c1
  exact one_ne_zero c1

theorem exists_commutant_separating_all (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightCoeff K σ i • e i)
    (hBracket6 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ W ∈ adCommutant L, ∀ s t : Fin r, s ≠ t → blockScalar e s W ≠ blockScalar e t W := by
  classical
  let p : {q : Fin r × Fin r // q.1 ≠ q.2} → Submodule ℚ (adCommutant L) := fun q =>
    LinearMap.ker ((blockScalar e q.1.1 - blockScalar e q.1.2).comp (adCommutant L).subtype)
  have hp : ∀ q, p q ≠ ⊤ := by
    intro q hq
    obtain ⟨W, hW, hNonzero⟩ := exists_separating_commutant e ht hBracket6 q.1.1 q.1.2 q.2
    have h1 : (⟨W, hW⟩ : adCommutant L) ∈ p q := by rw [hq]; exact Submodule.mem_top
    simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
      sub_eq_zero] at h1
    exact hNonzero h1
  obtain ⟨W, hW⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨W.1, W.2, fun s t hst h => hW ⟨(s, t), hst⟩ ?_⟩
  simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply, sub_eq_zero]
  exact h

theorem exists_integral_separating_matrix (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightCoeff K σ i • e i)
    (hBracket6 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ (ω : Matrix (Fin n) (Fin n) ℤ) (a : Fin r → K), Function.Injective a ∧
      (∀ x, ω * ad L ℤ x = ad L ℤ x * ω) ∧
      ∀ i, matrixEndo L K (ω.map (Int.cast : ℤ → K)) (e i) = a i.1 • e i := by
  obtain ⟨W, hW, hd⟩ := exists_commutant_separating_all e ht hBracket6
  obtain ⟨N, ω, hN, hω⟩ := exists_int_multiple_matrix W
  have hNNeZero : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have hOmegaMap : ω.map (Int.cast : ℤ → K) = (N : K) • W.map (algebraMap ℚ K) := by
    have h1 : ω.map (Int.cast : ℤ → K) = (ω.map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
      ext a b; simp
    rw [h1, hω]
    ext a b; simp [Matrix.smul_apply, map_mul]
  have hm : ∀ A B : Matrix (Fin n) (Fin n) ℤ, (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
    fun A B => by simpa using Matrix.map_mul (f := Int.castRingHom ℚ) (L := A) (M := B)
  refine ⟨ω, fun s => (N : K) * blockScalar e s W, ?_, ?_, ?_⟩
  · intro s t h
    by_contra hst
    exact hd s t hst (mul_left_cancel₀ hNNeZero h)
  · intro x
    have hRatApply := commutes_ad_of_commutes_basis L W ((mem_adCommutant L W).mp hW) (fun i => ((x i : ℤ) : ℚ))
    have hAdCast : (ad L ℤ x).map (Int.cast : ℤ → ℚ) = ad L ℚ (fun i => ((x i : ℤ) : ℚ)) := by
      simpa using ad_map_ringHom4 L (Int.castRingHom ℚ) x
    refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    show (ω * ad L ℤ x).map (Int.cast : ℤ → ℚ) = (ad L ℤ x * ω).map (Int.cast : ℤ → ℚ)
    rw [hm, hm, hω, hAdCast, smul_mul_assoc, mul_smul_comm, hRatApply]
  · rintro ⟨s, k⟩
    have hs := equivariant_scalar_on_block e ht hBracket6 (matrixEndo L K (W.map (algebraMap ℚ K)))
      (matrixEndo_bracket L K _ (map_commutes_of_mem_adCommutant L K W hW)) s k
    rw [hOmegaMap, matrixEndo_smul, hs, smul_smul]
    rfl

end AdjointMaps

section CoordinateExpansion
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def baseChangeVec {ι : Type} (x : ι → F) : ι → K := fun i => algebraMap F K (x i)

theorem exists_base_decomposition {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → F),
    LinearIndependent F l ∧ x = ∑ k, l k • baseChangeVec (K := K) (v k) := by
  let W := Submodule.span F (Set.range x)
  haveI : FiniteDimensional F W := FiniteDimensional.span_of_finite F (Set.finite_range x)
  let b := Module.finBasis F W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank F W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, baseChangeVec, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem base_coeffs_eq_zero_of_indep {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent F l) (w : Fin d → ι → F)
    (h : ∑ k, l k • baseChangeVec (K := K) (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, baseChangeVec] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem linearIndependent_baseChangeVec {ι' m : Type} [Fintype ι'] [Fintype m] (b : ι' → m → F) (hb : LinearIndependent F b) :
    LinearIndependent K (fun j => baseChangeVec (K := K) (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := exists_base_decomposition (F := F) μ
  have h1 : ∑ k, l k • baseChangeVec (K := K) (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, baseChangeVec, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := base_coeffs_eq_zero_of_indep l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [baseChangeVec, h3]

theorem map_mulVec_baseChangeVec {m : Type} [Fintype m] (A : Matrix m m F) (v : m → F) :
    A.map (algebraMap F K) *ᵥ baseChangeVec (K := K) v = baseChangeVec (K := K) (A *ᵥ v) := by
  funext i
  simp [baseChangeVec, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem baseChangeVec_smul {m : Type} (c : F) (v : m → F) : baseChangeVec (K := K) (c • v) = algebraMap F K c • baseChangeVec (K := K) v := by
  funext i; simp [baseChangeVec]

theorem baseChangeVec_add {m : Type} (v w : m → F) : baseChangeVec (K := K) (v + w) = baseChangeVec (K := K) v + baseChangeVec (K := K) w := by
  funext i; simp [baseChangeVec]

theorem baseChangeVec_neg {m : Type} (v : m → F) : baseChangeVec (K := K) (-v) = -baseChangeVec (K := K) v := by
  funext i; simp [baseChangeVec]

theorem baseChangeVec_zero {m : Type} : baseChangeVec (K := K) (0 : m → F) = 0 := by
  funext i; simp [baseChangeVec]

theorem rank_map_algebraMap {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m F) : (A.map (algebraMap F K)).rank = A.rank := by
  classical
  let R := LinearMap.range A.mulVecLin
  let b := Module.finBasis F R
  have hli : LinearIndependent K (fun j => baseChangeVec (K := K) (b j : m → F)) :=
    linearIndependent_baseChangeVec (K := K) (fun j => (b j : m → F)) (b.linearIndependent.map' R.subtype (Submodule.ker_subtype R))
  have hSpanEq26 : Submodule.span K (Set.range fun j => baseChangeVec (K := K) (b j : m → F)) =
      LinearMap.range (A.map (algebraMap F K)).mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨v, hWitness⟩ := (b j).2
      refine ⟨baseChangeVec (K := K) v, ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [map_mulVec_baseChangeVec]
      rw [show A *ᵥ v = (b j : m → F) from hWitness]
    · rintro _ ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      have hPiSingle : ∀ i, (Pi.single i (1 : K) : m → K) = baseChangeVec (K := K) (Pi.single i (1 : F)) := by
        intro i; funext j; by_cases h : j = i
        · subst h; simp [baseChangeVec]
        · simp [baseChangeVec, Pi.single_apply, h]
      have hSingleExpansion : w = ∑ i, w i • (Pi.single i (1 : K) : m → K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      have hw : A.map (algebraMap F K) *ᵥ w = ∑ i, w i • baseChangeVec (K := K) (A *ᵥ Pi.single i 1) := by
        conv_lhs => rw [hSingleExpansion]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, hPiSingle, map_mulVec_baseChangeVec]
      rw [hw]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have hmem : A *ᵥ Pi.single i 1 ∈ R := ⟨Pi.single i 1, rfl⟩
      have hr' : A *ᵥ Pi.single i 1 = ∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F) := by
        have hs0 := congrArg Subtype.val (b.sum_repr ⟨_, hmem⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hs0
        exact hs0.symm
      rw [hr']
      have hs : baseChangeVec (K := K) (∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F)) =
          ∑ j, algebraMap F K (b.repr ⟨_, hmem⟩ j) • baseChangeVec (K := K) (b j : m → F) := by
        funext t; simp [baseChangeVec, Finset.sum_apply, map_sum, map_mul, Algebra.smul_def]
      rw [hs]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  unfold Matrix.rank
  rw [← hSpanEq26, finrank_span_eq_card hli, Fintype.card_fin]

end CoordinateExpansion

section EvaluationMaps
open Module
local notation "𝕜" => algebraicClosure ℚ ℂ

theorem ad_baseChangeVec {n : ℕ} (L : LieLattice2 n) (x : Fin n → 𝕜) :
    ad L ℂ (baseChangeVec (K := ℂ) x) = (ad L 𝕜 x).map (algebraMap 𝕜 ℂ) :=
  (ad_map_ringHom4 L (algebraMap 𝕜 ℂ) x).symm

theorem complexify_rat_eq_baseChangeVec {n : ℕ} (L : LieLattice2 n) (y : Fin n → ℚ) :
    permutationTags (countable_algebraicClosure_rat y) = baseChangeVec (K := ℂ) ((toCarrierEquiv L 𝕜).symm (embedRat L 𝕜 y)) := by
  funext j
  simp only [embedRat, LinearEquiv.symm_apply_apply, baseChangeVec, castVec, permutationTags, countable_algebraicClosure_rat]
  rw [← IsScalarTower.algebraMap_apply ℚ 𝕜 ℂ, eq_ratCast (algebraMap ℚ ℂ)]
  simp

theorem baseChangeVec_mem_of_mem_torusSpan {n : ℕ} (L : LieLattice2 n) (𝔱 : Submodule ℚ (Fin n → ℚ)) (v : StructLieAlgebra L 𝕜)
    (hWitness : v ∈ torusSpan L 𝕜 𝔱) : baseChangeVec (K := ℂ) ((toCarrierEquiv L 𝕜).symm v) ∈ degreeBlock 𝔱 := by
  induction hWitness using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨y, hy, complexify_rat_eq_baseChangeVec L y⟩
  | zero => rw [map_zero, baseChangeVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add, baseChangeVec_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul, baseChangeVec_smul]; exact Submodule.smul_mem _ _ hx

theorem torusSpan_eq_span_basis {n : ℕ} (L : LieLattice2 n) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) {r : ℕ} (hr : r = finrank ℚ 𝔱)
    (e : Module.Basis (Fin r × Fin 3) 𝕜 (StructLieAlgebra L 𝕜)) (he : ∀ σ, e (σ, 1) ∈ torusSpan L 𝕜 𝔱) :
    torusSpan L 𝕜 𝔱 = Submodule.span 𝕜 (Set.range fun σ => e (σ, 1)) := by
  have hli : LinearIndependent 𝕜 (fun σ => e (σ, 1)) :=
    e.linearIndependent.comp (fun σ => (σ, 1)) (fun a b h => (Prod.mk.inj h).1)
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro _ ⟨σ, rfl⟩; exact he σ
  · rw [finrank_span_eq_card hli, Fintype.card_fin, hr]
    exact (finrank_torusSubalgebra L 𝕜 𝔱 hab).symm

theorem exists_complex_sl2_data (D : Datum2) (𝔱 : RationalSubspace D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) ℂ (Vec2 D.n ℂ)) (ω : SquareMatrix D.n ℤ) (a : Fin r → ℂ),
      (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ σ, e (σ, 1) ∈ degreeBlock 𝔱) ∧
      (∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i) ∧
      (Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
        ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i) ∧
      ∀ v ∈ degreeBlock 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1)) := by
  classical
  obtain ⟨r, e₀, α, hr, h1, h2, h3, h4⟩ := exists_algebraic_sl2_basis D 𝔱 h hpos
  obtain ⟨ω, a₀, hinj, hcomm, hOmegaSpec⟩ := exists_integral_separating_matrix e₀ h2 h4
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hli : LinearIndependent ℂ (fun i => baseChangeVec (K := ℂ) ((toCarrierEquiv D.L 𝕜).symm (e₀ i))) :=
    linearIndependent_baseChangeVec (K := ℂ) (fun i => (toCarrierEquiv D.L 𝕜).symm (e₀ i))
      (e₀.linearIndependent.map' (toCarrierEquiv D.L 𝕜).symm.toLinearMap (LinearEquiv.ker _))
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have hFinrank12 := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at hFinrank12
    exact hFinrank12
  have hcard : Fintype.card (Fin r × Fin 3) = finrank ℂ (Vec2 D.n ℂ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Module.finrank_fin_fun, hn3, hr, mul_comm]
  haveI : Nonempty (Fin r × Fin 3) := ⟨(⟨0, hr ▸ hpos⟩, 0)⟩
  have he : ∀ i, (basisOfLinearIndependentOfCardEqFinrank hli hcard) i =
      baseChangeVec (K := ℂ) ((toCarrierEquiv D.L 𝕜).symm (e₀ i)) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have hSpanRange := torusSpan_eq_span_basis D.L 𝔱 hab hr e₀ h1
  refine ⟨r, basisOfLinearIndependentOfCardEqFinrank hli hcard, ω, fun s => algebraMap 𝕜 ℂ (a₀ s),
    ?_, ?_, ?_, ⟨?_, hcomm, ?_⟩, ?_⟩
  · intro i j
    rw [he]
    exact mem_algebraicClosure_iff.mp (((toCarrierEquiv D.L 𝕜).symm (e₀ i)) j).2
  · intro σ; rw [he]; exact baseChangeVec_mem_of_mem_torusSpan D.L 𝔱 _ (h1 σ)
  · intro σ i
    rw [he, he, ad_baseChangeVec, map_mulVec_baseChangeVec]
    have ht := h2 σ i
    rw [bracket_eq_ad_mulVec] at ht
    have ht' : ad D.L 𝕜 ((toCarrierEquiv D.L 𝕜).symm (e₀ (σ, 1))) *ᵥ (toCarrierEquiv D.L 𝕜).symm (e₀ i) =
        (if σ = i.1 then 1 - ((i.2 : ℕ) : 𝕜) else 0) • (toCarrierEquiv D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (toCarrierEquiv D.L 𝕜).symm ht
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [ht', baseChangeVec_smul]
    congr 1
    split_ifs <;> simp
  · exact (algebraMap 𝕜 ℂ).injective.comp hinj
  · intro i
    rw [he]
    have hm : ω.map (Int.cast : ℤ → ℂ) = (ω.map (Int.cast : ℤ → 𝕜)).map (algebraMap 𝕜 ℂ) := by
      ext a b; simp
    rw [hm, map_mulVec_baseChangeVec]
    have hi := hOmegaSpec i
    rw [matrixEndo_apply] at hi
    have hi' : ω.map (Int.cast : ℤ → 𝕜) *ᵥ (toCarrierEquiv D.L 𝕜).symm (e₀ i) = a₀ i.1 • (toCarrierEquiv D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (toCarrierEquiv D.L 𝕜).symm hi
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [hi', baseChangeVec_smul]
  · intro v hWitness
    refine (Submodule.span_le.mpr ?_) hWitness
    rintro _ ⟨y, hy, rfl⟩
    show permutationTags (countable_algebraicClosure_rat y) ∈ _
    have hMemSpan : embedRat D.L 𝕜 y ∈ torusSpan D.L 𝕜 𝔱 := Submodule.subset_span ⟨y, hy, rfl⟩
    rw [hSpanRange] at hMemSpan
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hMemSpan
    rw [complexify_rat_eq_baseChangeVec D.L y, ← hc', map_sum]
    have hsum : ∀ (w : Fin r → Fin D.n → 𝕜), baseChangeVec (K := ℂ) (∑ σ, w σ) = ∑ σ, baseChangeVec (K := ℂ) (w σ) := by
      intro w; funext j; simp [baseChangeVec, Finset.sum_apply, map_sum]
    rw [hsum]
    refine Submodule.sum_mem _ fun σ _ => ?_
    rw [map_smul, baseChangeVec_smul, ← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

end EvaluationMaps

section AlgebraicEvaluation
open Module

def adAt {n : ℕ} (L : LieLattice2 n) (K : Type) [Field K] (v : Fin n → K) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun x := ad L K x *ᵥ v
  map_add' x y := by rw [ad_add4, Matrix.add_mulVec]
  map_smul' c x := by rw [ad_smul4, Matrix.smul_mulVec, RingHom.id_apply]

theorem complexify_mem_of_mem {n : ℕ} (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ) (hy : y ∈ project2 U) : permutationTags y ∈ degreeBlock U := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero =>
    have h0 : permutationTags (0 : Fin n → ℝ) = 0 := by funext j; simp [permutationTags]
    rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h0 : permutationTags (x + y) = permutationTags x + permutationTags y := by funext j; simp [permutationTags]
    rw [h0]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h0 : permutationTags (c • x) = (c : ℂ) • permutationTags x := by funext j; simp [permutationTags]
    rw [h0]; exact Submodule.smul_mem _ _ hx

theorem rank_eq_card_nonzero_eigen {K : Type} [Field K] {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι]
    (e : Module.Basis ι K (m → K)) (B : Matrix m m K) (l : ι → K) (T : Finset ι) (hT : ∀ i, i ∈ T ↔ l i ≠ 0)
    (hB : ∀ i, B *ᵥ e i = l i • e i) : B.rank = T.card := by
  have hli : LinearIndependent K (e ∘ (Subtype.val : T → ι)) := e.linearIndependent.comp _ Subtype.val_injective
  have hSpanEq26 : Submodule.span K (Set.range (e ∘ (Subtype.val : T → ι))) = LinearMap.range B.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      have ht : l t.1 ≠ 0 := (hT t.1).mp t.2
      refine ⟨(l t.1)⁻¹ • e t.1, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hB, smul_smul, inv_mul_cancel₀ ht, one_smul,
        Function.comp_apply]
    · rintro _ ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      rw [← e.sum_repr w, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Matrix.mulVec_smul, hB, smul_smul]
      by_cases hi : l i = 0
      · rw [hi, mul_zero, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, (hT i).mpr hi⟩, rfl⟩)
  unfold Matrix.rank
  rw [← hSpanEq26, finrank_span_eq_card hli, Fintype.card_coe]

theorem card_nonzero_weights_eq_two_mul {r : ℕ} (c : Fin r → ℂ) (T : Finset (Fin r × Fin 3)) (S : Finset (Fin r))
    (hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0) (hS : ∀ s, s ∈ S ↔ c s ≠ 0) : T.card = 2 * S.card := by
  have h : T = S ×ˢ ({0, 2} : Finset (Fin 3)) := by
    ext ⟨s, k⟩
    rw [hT, Finset.mem_product, hS]
    rcases fin_three_cases2 k with rfl | rfl | rfl
    · simp
    · simp
    · simp only [fin_two_val]; norm_num
  rw [h, Finset.card_product, show ({0, 2} : Finset (Fin 3)).card = 2 by decide, mul_comm]

theorem cube_eq_neg_cases (c : ℂ) (h : c ^ 3 = -c) : c = 0 ∨ c = Complex.I ∨ c = -Complex.I := by
  have h1 : c * ((c - Complex.I) * (c + Complex.I)) = 0 := by
    linear_combination h - c * Complex.I_sq
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inl h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))

theorem pow_mulVec_of_eigen {K m : Type} [Field K] [Fintype m] [DecidableEq m] (B : Matrix m m K) (v : m → K) (μ : K)
    (h : B *ᵥ v = μ • v) : ∀ k : ℕ, (B ^ k) *ᵥ v = μ ^ k • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul]
    congr 1
    ring

def flipThree : Fin 3 → Fin 3 := ![2, 1, 0]

theorem flipThree_involutive : ∀ k, flipThree (flipThree k) = k := by decide

theorem neg_I_ne_I : -Complex.I ≠ Complex.I := by
  intro h
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact Complex.I_ne_zero h3

theorem nonempty_torus_data_of_basis (D : Datum2) (𝔱 : RationalSubspace D.n) (h : One D 𝔱) {r : ℕ} (e : Module.Basis (Fin r × Fin 3) ℂ (Vec2 D.n ℂ))
    (ω : SquareMatrix D.n ℤ) (a : Fin r → ℂ) (halg : ∀ i j, IsAlgebraic ℚ (e i j)) (hCartanMem : ∀ σ, e (σ, 1) ∈ degreeBlock 𝔱)
    (hwt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i)
    (hWeightSpec7 : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
      ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i)
    (hSpanEq26 : ∀ v ∈ degreeBlock 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1))) : Nonempty (firstRadius D 𝔱) := by
  classical
  have hy : permutationTags D.y₀ ∈ degreeBlock 𝔱 := complexify_mem_of_mem 𝔱 D.y₀ h.1.1.2.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hSpanEq26 _ hy)
  have hB : ∀ i, ad D.L ℂ (permutationTags D.y₀) *ᵥ e i = (c i.1 * (1 - ((i.2 : ℕ) : ℂ))) • e i := by
    intro i
    rw [← hc]
    have h1 := map_sum (adAt D.L ℂ (e i)) (fun σ => c σ • e (σ, 1)) Finset.univ
    simp only [adAt, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1]
    simp only [ad_smul4, Matrix.smul_mulVec, hwt, smul_smul]
    rw [Finset.sum_eq_single i.1 (fun σ _ hσ => by rw [if_neg hσ, mul_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  have hm : ad D.L ℂ (permutationTags D.y₀) = (ad D.L ℝ D.y₀).map Complex.ofRealHom :=
    (ad_map_ringHom4 D.L Complex.ofRealHom D.y₀).symm
  have hAdCube : ad D.L ℂ (permutationTags D.y₀) ^ 3 = -ad D.L ℂ (permutationTags D.y₀) := by
    rw [hm, ← Matrix.map_pow, D.mem.1]
    ext a b; simp
  have hCoeffCases : ∀ s, c s = 0 ∨ c s = Complex.I ∨ c s = -Complex.I := by
    intro s
    apply cube_eq_neg_cases
    have h0 := hB (s, 0)
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, mul_one] at h0
    have hWitness := pow_mulVec_of_eigen _ _ _ h0 3
    rw [hAdCube, Matrix.neg_mulVec, h0, ← neg_smul] at hWitness
    exact (smul_left_injective ℂ (e.ne_zero (s, 0)) hWitness).symm
  let π : Fin r × Fin 3 → Fin r × Fin 3 := fun i => if c i.1 = Complex.I then (i.1, flipThree i.2) else i
  have hπ : Function.Involutive π := by
    intro i
    by_cases hi : c i.1 = Complex.I
    · simp [π, hi, flipThree_involutive]
    · simp [π, hi]
  have hPiFst : ∀ i, (π i).1 = i.1 := by
    intro i; by_cases hi : c i.1 = Complex.I
    · simp [π, hi]
    · simp [π, hi]
  let u : Fin r × Fin 3 → ℂˣ := fun i => if c i.1 = Complex.I ∧ i.2 = 1 then -1 else 1
  let e' := (e.reindex (hπ.toPerm π)).unitsSMul u
  have hBasisRel : ∀ i, e' i = ((u i : ℂˣ) : ℂ) • e (π i) := by
    intro i
    simp only [e', Basis.unitsSMul_apply, Basis.reindex_apply, Function.Involutive.toPerm_symm,
      Function.Involutive.coe_toPerm, Units.smul_def]
  have hσ1 : ∀ σ, e' (σ, 1) = (if c σ = Complex.I then -1 else 1 : ℂ) • e (σ, 1) := by
    intro σ
    rw [hBasisRel]
    by_cases hf : c σ = Complex.I
    · simp [u, π, hf, flipThree]
    · simp [u, π, hf]
  let S := Finset.univ.filter fun s => c s ≠ 0
  have hS : ∀ s, s ∈ S ↔ c s ≠ 0 := fun s => by simp [S]
  let T := Finset.univ.filter fun i : Fin r × Fin 3 => c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0
  have hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0 := fun i => by simp [T]
  have hAdComplexify : (ad D.L ℝ D.y₀).map (algebraMap ℝ ℂ) = ad D.L ℂ (permutationTags D.y₀) := by
    rw [hm]; rfl
  have hdm : complexDimension2 D.L D.y₀ = S.card := by
    show (ad D.L ℝ D.y₀).rank / 2 = S.card
    rw [← rank_map_algebraMap (F := ℝ) (K := ℂ), hAdComplexify, rank_eq_card_nonzero_eigen e _ _ T hT hB, card_nonzero_weights_eq_two_mul c T S hT hS]
    omega
  let E : Fin (complexDimension2 D.L D.y₀) ≃ S := (finCongr hdm).trans S.equivFin.symm
  refine ⟨⟨r, e', ?_, ?_, ?_, ω, a, ⟨hWeightSpec7.1, hWeightSpec7.2.1, ?_⟩,
    ⟨fun j => (E j).1, fun x y hxy => E.injective (Subtype.ext hxy)⟩, ?_⟩⟩
  · intro i j
    rw [hBasisRel]
    by_cases hu : c i.1 = Complex.I ∧ i.2 = 1
    · simp only [u, if_pos hu, Units.val_neg, Units.val_one, neg_smul, one_smul, Pi.neg_apply]
      exact (halg _ j).neg
    · simp only [u, if_neg hu, Units.val_one, one_smul]
      exact halg _ j
  · intro σ
    rw [hσ1]
    exact Submodule.smul_mem _ _ (hCartanMem σ)
  · rintro σ ⟨s, k⟩
    rw [hσ1, hBasisRel, ad_smul4, Matrix.smul_mulVec, Matrix.mulVec_smul, hwt, smul_smul, smul_smul, smul_smul]
    congr 1
    by_cases hs : σ = s
    · subst hs
      by_cases hf : c σ = Complex.I
      · rcases fin_three_cases2 k with rfl | rfl | rfl <;> simp [π, u, hf, flipThree, fin_two_val] <;> norm_num
      · simp [π, u, hf]
    · have h1 : σ ≠ (π (s, k)).1 := by rw [hPiFst]; exact hs
      simp [h1, hs]
  · rintro ⟨s, k⟩
    rw [hBasisRel, Matrix.mulVec_smul, hWeightSpec7.2.2, hPiFst, smul_comm]
  · have hfin : ∑ j, e' ((E j).1, 1) = ∑ σ ∈ S, e' (σ, 1) := by
      rw [← Finset.sum_coe_sort S]; exact Equiv.sum_comp E (fun x : S => e' (x.1, 1))
    show Complex.I • permutationTags D.y₀ = ∑ j, e' ((E j).1, 1)
    rw [hfin, ← hc, Finset.smul_sum]
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_smul, hσ1]
    rcases hCoeffCases σ with h0 | h0 | h0
    · simp [h0]
    · simp [h0]
    · simp [h0, neg_I_ne_I]

theorem exists_torus_data : ExistsBoundedBaseRep := by
  intro D 𝔱 h
  by_cases hpos : 0 < finrank ℚ 𝔱
  · obtain ⟨r, e, ω, a, halg, hCartanMem, hwt, hWeightSpec7, hSpanEq26⟩ := exists_complex_sl2_data D 𝔱 h hpos
    exact nonempty_torus_data_of_basis D 𝔱 h e ω a halg hCartanMem hwt hWeightSpec7 hSpanEq26
  · have h0 : finrank ℚ 𝔱 = 0 := by omega
    have hn : D.n = 0 := by
      have hFinrank12 := h.2.2.2.1
      rw [finrank_top, Module.finrank_fin_fun, top_inf_eq, h0] at hFinrank12
      simpa using hFinrank12
    haveI : IsEmpty (Fin D.n) := by rw [hn]; infer_instance
    have hdm : complexDimension2 D.L D.y₀ = 0 := by
      show (ad D.L ℝ D.y₀).rank / 2 = 0
      have h1 := Matrix.rank_le_card_width (ad D.L ℝ D.y₀)
      rw [Fintype.card_fin] at h1
      omega
    exact ⟨⟨0, Module.Basis.empty _, fun i => isEmptyElim i, fun σ => σ.elim0, fun σ => σ.elim0, 0,
      fun σ => σ.elim0, ⟨fun x y _ => Subsingleton.elim x y, fun x => by simp, fun i => isEmptyElim i⟩,
      ⟨fun j => (Fin.cast hdm j).elim0, fun x => (Fin.cast hdm x).elim0⟩, Subsingleton.elim _ _⟩⟩

end AlgebraicEvaluation

end PureShimura2.ModPFrobenius
