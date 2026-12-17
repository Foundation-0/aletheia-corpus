/- Reading edition
Lifts coefficient derivations and matrix representations to polynomials, computes traces
of kernel expressions, and establishes congruences for truncated matrix power series.
-/

module
public import P.Consequences.D.DifferentialKernelExpansionStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Finset

namespace DetCongruenceFromSeriesIdentities

def ratDerivationOfLeibniz {A : Type} [CommRing A] [Algebra ℚ A] (f : A → A) (hAddRelation : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = a * f b + b * f a) : Derivation ℚ A A where
  toFun := f
  map_add' := hAddRelation
  map_smul' q a := by simpa using map_rat_smul (AddMonoidHom.mk' f hAddRelation) q a
  map_one_eq_zero' := by
    have h := hmul 1 1
    simp only [mul_one] at h
    linear_combination -h
  leibniz' a b := by simp [hmul, smul_eq_mul]

def mapCoefficients2 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (q : MvPolynomial M E) : MvPolynomial M E' :=
  ∑ β ∈ q.support, MvPolynomial.monomial β (f (q.coeff β))

lemma coeff_mapCoefficients {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (q : MvPolynomial M E)
    (β : M →₀ ℕ) : (mapCoefficients2 f q).coeff β = f (q.coeff β) := by
  classical
  rw [mapCoefficients2, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with hβ
  · rfl
  · rw [not_not.mp hβ, h]

lemma mapCoefficients_monomial {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (β : M →₀ ℕ) (c : E) :
    mapCoefficients2 f (MvPolynomial.monomial β c) = MvPolynomial.monomial β (f c) := by
  classical
  ext β'
  rw [coeff_mapCoefficients f h, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · exact h

lemma mapCoefficients_comp {M E E' E'' : Type} [CommRing E] [CommRing E'] [CommRing E''] (f : E → E') (h : f 0 = 0)
    (g : E' → E'') (h' : g 0 = 0) (q : MvPolynomial M E) : mapCoefficients2 g (mapCoefficients2 f q) = mapCoefficients2 (g ∘ f) q := by
  ext β
  rw [coeff_mapCoefficients g h', coeff_mapCoefficients f h, coeff_mapCoefficients (g ∘ f) (by simp [h, h'])]
  rfl

lemma derivation_sum_eq_X_mul_mapCoeffs {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (q : MvPolynomial M E) :
    weightedCoeffDerivative D q = ∑ i, MvPolynomial.X i * mapCoefficients2 (D i) q :=
  rfl

section Step
variable {E M : Type} [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E)
  (δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E)) (hδ : ∀ q, δ q = weightedCoeffDerivative (fun i => D i) q)
include hδ

lemma polynomial_derivation_C (c : E) : δ (MvPolynomial.C c) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i c) := by
  rw [hδ, derivation_sum_eq_X_mul_mapCoeffs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MvPolynomial.monomial_zero', mapCoefficients_monomial _ (map_zero (D i)), MvPolynomial.monomial_zero']

lemma polynomial_derivation_X (j : M) : δ (MvPolynomial.X j) = 0 := by
  rw [hδ, derivation_sum_eq_X_mul_mapCoeffs]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : mapCoefficients2 (D i) (MvPolynomial.X j : MvPolynomial M E) = 0 := by
    rw [show (MvPolynomial.X j : MvPolynomial M E) = MvPolynomial.monomial (Finsupp.single j 1) 1 from rfl,
      mapCoefficients_monomial _ (map_zero (D i)), Derivation.map_one_eq_zero, MvPolynomial.monomial_zero]
  rw [h0, mul_zero]

end Step

section Mat
variable {O R₀ ι M : Type} [CommRing O] [CommRing R₀] [Fintype ι] [DecidableEq ι]

def polynomialMatrixHom (φ : O →+* Matrix ι ι R₀) : MvPolynomial M O →+* Matrix ι ι (MvPolynomial M R₀) :=
  AddMonoidAlgebra.liftNCRingHom ((MvPolynomial.C : R₀ →+* MvPolynomial M R₀).mapMatrix.comp φ)
    ((Matrix.scalar ι : MvPolynomial M R₀ →+* _).toMonoidHom.comp (MvPolynomial.monomialOneHom R₀ M))
    (fun _ _ => (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).symm)

lemma polynomialMatrixHom_apply (φ : O →+* Matrix ι ι R₀) (q : MvPolynomial M O) (a b : ι) :
    polynomialMatrixHom φ q a b = mapCoefficients2 (fun o => φ o a b) q := by
  induction q using MvPolynomial.induction_on' with
  | monomial u o =>
    rw [mapCoefficients_monomial _ (by simp), ← MvPolynomial.single_eq_monomial]
    simp [polynomialMatrixHom, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [show MvPolynomial.monomialOneHom R₀ M (Multiplicative.ofAdd u) = MvPolynomial.monomial u 1 from rfl,
      MvPolynomial.C_mul_monomial, mul_one]
  | add p q hp hq =>
    rw [map_add, Matrix.add_apply, hp, hq]
    have hz : (fun o : O => φ o a b) 0 = 0 := by simp
    ext β
    simp [coeff_mapCoefficients (fun o : O => φ o a b) hz]

lemma polynomialMatrixHom_X_mul (φ : O →+* Matrix ι ι R₀) (i : M) (q : MvPolynomial M O) (a b : ι) :
    polynomialMatrixHom φ (MvPolynomial.X i * q) a b = MvPolynomial.X i * polynomialMatrixHom φ q a b := by
  have hX : polynomialMatrixHom φ (MvPolynomial.X i) = Matrix.scalar ι (MvPolynomial.X i) := by
    rw [show (MvPolynomial.X i : MvPolynomial M O) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
      ← MvPolynomial.single_eq_monomial]
    simp only [polynomialMatrixHom, AddMonoidAlgebra.liftNCRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    simp
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    rfl
  rw [map_mul, hX, Matrix.scalar_apply, Matrix.diagonal_mul]

lemma polynomialMatrixHom_C (φ : O →+* Matrix ι ι R₀) (o : O) (a b : ι) :
    polynomialMatrixHom (M := M) φ (MvPolynomial.C o) a b = MvPolynomial.C (φ o a b) := by
  rw [polynomialMatrixHom_apply, ← MvPolynomial.monomial_zero', mapCoefficients_monomial _ (by simp), MvPolynomial.monomial_zero']

lemma det_sub_mem_ideal_of_entrywise {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (I : Ideal R) (A B : Matrix n n R)
    (h : ∀ a b, A a b - B a b ∈ I) : A.det - B.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact Ideal.Quotient.eq.mpr (h a b)

end Mat

section ProductCompatibility
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι M : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P) {e : ℕ} (Φ : RelativeHeightBounds Y e) (p : M → ι)

def weightedBaseDerivation (i : M) : Derivation ℚ P.L P.L :=
  ratDerivationOfLeibniz (fun c => ∑ j, kernelCorrectionCoeff P (p i) j • P.pd (.inl j) c)
    (fun a b => by simp [Finset.sum_add_distrib, mul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring)

lemma weightedBaseDerivation_apply (i : M) (c : P.L) : weightedBaseDerivation p i c = ∑ j, kernelCorrectionCoeff P (p i) j • P.pd (.inl j) c := rfl

def weightedExtensionDerivation (i : M) : Derivation ℚ Y.E Y.E :=
  ratDerivationOfLeibniz (fun g => ∑ j, kernelCorrectionCoeff P (p i) j • Y.pd (.inl j) g)
    (fun a b => by simp [Finset.sum_add_distrib, smul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, smul_add, mul_smul_comm, Finset.sum_add_distrib,
        Finset.mul_sum])

lemma weightedExtensionDerivation_apply (i : M) (g : Y.E) : weightedExtensionDerivation Y p i g = ∑ j, kernelCorrectionCoeff P (p i) j • Y.pd (.inl j) g := rfl

lemma weightedExtensionDerivation_mem (i : M) (g : Y.E) (hg : g ∈ Φ.O) : weightedExtensionDerivation Y p i g ∈ Φ.O :=
  Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.bounded_images_form_sublattice _ g hg) _

def weightedSubringDerivation (i : M) : Derivation ℚ Φ.O Φ.O :=
  ratDerivationOfLeibniz (fun g => ⟨weightedExtensionDerivation Y p i g, weightedExtensionDerivation_mem Y Φ p i g g.2⟩)
    (fun a b => Subtype.ext (map_add (weightedExtensionDerivation Y p i) (a : Y.E) b))
    (fun a b => Subtype.ext (by simp))

lemma coe_weightedSubringDerivation (i : M) (g : Φ.O) : (weightedSubringDerivation Y Φ p i g : Y.E) = weightedExtensionDerivation Y p i g := rfl

def rationalDualDerivation (a : 𝓑.Index2) : Derivation ℚ P.L P.L :=
  ratDerivationOfLeibniz (coordinateDerivation P a) (map_add _) (fun a b => by simp [Derivation.leibniz, smul_eq_mul])

lemma matrix_weightedSubringDerivation (i : M) (g : Φ.O) (a b : Fin (𝓑.m + 1)) : Φ.mat (weightedSubringDerivation Y Φ p i g) a b = weightedBaseDerivation p i (Φ.mat g a b) := by
  have h : weightedSubringDerivation Y Φ p i g = ∑ j, kernelCorrectionCoeff P (p i) j • (⟨_, Φ.bounded_images_form_sublattice (.inl j) g g.2⟩ : Φ.O) := by
    apply Subtype.ext
    simp [coe_weightedSubringDerivation, weightedExtensionDerivation_apply]
  rw [h, map_sum, weightedBaseDerivation_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.smul_apply, Φ.matPd, Matrix.map_apply, smul_eq_mul]

end ProductCompatibility

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P) {e : ℕ} (Φ : RelativeHeightBounds Y e)

lemma nat_cast_sub_coord_ne_zero (q : 𝓑.Index2 ⊕ ι) : ((e : P.L) - P.x q 𝓑.t) ≠ 0 := by
  intro h
  have h1 : P.x q 𝓑.t = P.x q (e : K) := by
    rw [map_natCast]
    linear_combination -h
  have h2 : 𝓑.t = (e : K) := (P.x q).toRingHom.injective h1
  apply 𝓑.transcendental
  rw [h2, ← map_natCast (algebraMap k K) e]
  exact isAlgebraic_algebraMap _

lemma left_partial_right_embedding (j : 𝓑.Index2) (q : ι) (f : K) : P.pd (.inl j) (P.x (.inr q) f) = 0 := by
  rw [P.pdOnVars]
  simp

lemma partial_shiftedParameterProduct (j : 𝓑.Index2) :
    P.pd (.inl j) (shiftedParameterProduct P e) = -(((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ * shiftedParameterProduct P e) := by
  have hN : shiftedParameterProduct P e = ((e : P.L) - P.x (.inl j) 𝓑.t) * ∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t) :=
    (Finset.mul_prod_erase _ _ (mem_univ j)).symm
  have hDerivZero : P.pd (.inl j) (∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t)) = 0 := by
    apply Finset.prod_induction _ (fun x => P.pd (.inl j) x = 0)
    · intro a b ha hb
      rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro l hl
      rw [map_sub, Derivation.map_natCast, P.pdOnVars]
      simp [Ne.symm (Finset.ne_of_mem_erase hl)]
  have hj : P.pd (.inl j) ((e : P.L) - P.x (.inl j) 𝓑.t) = -1 := by
    rw [map_sub, Derivation.map_natCast, P.pdOnVars]
    simp [𝓑.hTrans4]
  rw [hN, Derivation.leibniz, hDerivZero, hj, smul_zero, zero_add, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (nat_cast_sub_coord_ne_zero (e := e) (.inl j)), one_mul, mul_neg_one]

lemma dual_derivation_eq_inverse_sum (a : 𝓑.Index2) (c : P.L) :
    coordinateDerivation P a c = ∑ j, (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ a j * P.pd (.inl j) c := by
  simp [coordinateDerivation]

lemma dual_derivation_parameter (a : 𝓑.Index2) (j : 𝓑.Index2) :
    coordinateDerivation P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ a j := by
  rw [dual_derivation_eq_inverse_sum]
  simp [P.pdOnVars, 𝓑.hTrans4]

lemma kernel_difference_coeff_mem (q : ι) (n : ℕ) : Y.normalizedKernelTaylorCoeff q n ∈ Φ.O := by
  have h0 : Y.kernel (.inr q) - ∑ j, kernelCorrectionCoeff P q j • Y.kernel (.inl j) ∈ Φ.O :=
    Φ.O.sub_mem (Φ.kernelMem _) (Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.kernelMem _) _)
  have hIterMem4 : ∀ m, (Y.pd (.inr q))^[m] (Y.kernel (.inr q) - ∑ j, kernelCorrectionCoeff P q j • Y.kernel (.inl j)) ∈ Φ.O := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Φ.bounded_images_form_sublattice _ _ ih
  rw [IndependentDifferentialExtension.normalizedKernelTaylorCoeff, Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact Φ.O.mul_mem (Φ.O.algebraMap_mem _) (hIterMem4 n)

lemma trace_kernel_difference_zero (q : ι) : (Φ.mat ⟨Y.normalizedKernelTaylorCoeff q 0, kernel_difference_coeff_mem Y Φ q 0⟩).trace =
    ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ - ∑ j, kernelCorrectionCoeff P q j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ := by
  have h : (⟨Y.normalizedKernelTaylorCoeff q 0, kernel_difference_coeff_mem Y Φ q 0⟩ : Φ.O) =
      ⟨_, Φ.kernelMem (.inr q)⟩ - ∑ j, kernelCorrectionCoeff P q j • (⟨_, Φ.kernelMem (.inl j)⟩ : Φ.O) := by
    apply Subtype.ext
    simp [IndependentDifferentialExtension.normalizedKernelTaylorCoeff]
  rw [h, map_sub, map_sum, Matrix.trace_sub, Matrix.trace_sum, Φ.traceEq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.trace_smul, Φ.traceEq, smul_eq_mul]

end Points

section BasisOps
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι M : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (p : M → ι)

lemma weighted_derivation_right_embedding (i : M) (q : ι) (f : K) : weightedBaseDerivation p i (P.x (.inr q) f) = 0 := by
  simp [weightedBaseDerivation_apply, left_partial_right_embedding]

lemma weighted_derivation_inv_shift (i : M) (e : ℕ) (q : ι) : weightedBaseDerivation p i ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ = 0 := by
  rw [weightedBaseDerivation_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Derivation.leibniz_inv, map_sub, Derivation.map_natCast, left_partial_right_embedding]
  simp

lemma weighted_derivation_eq_dual_sum (i : M) (c : P.L) : weightedBaseDerivation p i c = ∑ a, coordinateValue P (.inr (p i)) a * coordinateDerivation P a c := by
  simp only [weightedBaseDerivation_apply, kernelCorrectionCoeff, dual_derivation_parameter]
  simp only [dual_derivation_eq_inverse_sum, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end BasisOps

section Main
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P) {e : ℕ} (Φ : RelativeHeightBounds Y e) (p : M → ι)

lemma weighted_and_dual_poly_derivations (deltaBase : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (hProductAux13 : ∀ q, deltaBase q = weightedCoeffDerivative (fun i => ⇑(weightedBaseDerivation p i)) q)
    (delta8 : Derivation ℚ (MvPolynomial 𝓑.Index2 P.L) (MvPolynomial 𝓑.Index2 P.L))
    (hPsMap : ∀ q, delta8 q = weightedCoeffDerivative (fun a => ⇑(rationalDualDerivation (P := P) a)) q) (q : MvPolynomial 𝓑.Index2 P.L) :
    segmentPoint (fun i => coordinateValue P (.inr (p i))) (directionalDerivation P q) = deltaBase (segmentPoint (fun i => coordinateValue P (.inr (p i))) q) := by
  have hF : ∀ q, directionalDerivation P q = delta8 q := fun q => (hPsMap q).symm
  have hDeltaZero : ∀ a, deltaBase (segmentPoint (fun i => coordinateValue P (.inr (p i))) (MvPolynomial.X a)) = 0 := by
    intro a
    rw [segmentPoint, MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, polynomial_derivation_X _ deltaBase hProductAux13, polynomial_derivation_C _ deltaBase hProductAux13]
    simp [coordinateValue, weighted_derivation_right_embedding]
  induction q using MvPolynomial.induction_on
  next c =>
    rw [hF, polynomial_derivation_C _ delta8 hPsMap, segmentPoint, segmentPoint, map_sum, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      polynomial_derivation_C _ deltaBase hProductAux13]
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, weighted_derivation_eq_dual_sum,
      Finset.sum_mul, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [show ∀ b c, rationalDualDerivation (P := P) b c = coordinateDerivation P b c from fun _ _ => rfl]
      ring
  next f g hf hg =>
    rw [hF, map_add, ← hF, ← hF]
    simp only [segmentPoint, map_add] at hf hg ⊢
    rw [hf, hg]
  next f a hf =>
    rw [hF, Derivation.leibniz, polynomial_derivation_X _ delta8 hPsMap, smul_zero, zero_add, smul_eq_mul, ← hF]
    have h := hDeltaZero a
    simp only [segmentPoint, map_mul] at hf h ⊢
    rw [hf, Derivation.leibniz, h, smul_zero, zero_add, smul_eq_mul]

lemma polynomialMatrixHom_derivation (derivation3 : Derivation ℚ (MvPolynomial M Φ.O) (MvPolynomial M Φ.O))
    (hPsHom : ∀ q, derivation3 q = weightedCoeffDerivative (fun i => ⇑(weightedSubringDerivation Y Φ p i)) q)
    (deltaBase : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (hProductAux13 : ∀ q, deltaBase q = weightedCoeffDerivative (fun i => ⇑(weightedBaseDerivation p i)) q) (g : MvPolynomial M Φ.O) :
    polynomialMatrixHom Φ.mat.toRingHom (derivation3 g) = (polynomialMatrixHom Φ.mat.toRingHom g).map deltaBase := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.map_apply, hPsHom, hProductAux13, derivation_sum_eq_X_mul_mapCoeffs, derivation_sum_eq_X_mul_mapCoeffs, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialMatrixHom_X_mul, polynomialMatrixHom_apply, polynomialMatrixHom_apply, mapCoefficients_comp (⇑(weightedSubringDerivation Y Φ p i)) (map_zero _) _ (by simp),
    mapCoefficients_comp _ (by simp) (⇑(weightedBaseDerivation p i)) (map_zero _)]
  congr 2
  funext o
  exact matrix_weightedSubringDerivation Y Φ p i o a b

lemma trace_weighted_kernel_polynomial :
    (polynomialMatrixHom Φ.mat.toRingHom (∑ i, MvPolynomial.X i * MvPolynomial.C
      (⟨Y.normalizedKernelTaylorCoeff (p i) 0, kernel_difference_coeff_mem Y Φ (p i) 0⟩ : Φ.O))).trace =
    (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) +
      ∑ i, MvPolynomial.X i * MvPolynomial.C (-∑ j, kernelCorrectionCoeff P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹) := by
  rw [map_sum, Matrix.trace_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (polynomialMatrixHom Φ.mat.toRingHom (MvPolynomial.X i * MvPolynomial.C
      (⟨Y.normalizedKernelTaylorCoeff (p i) 0, kernel_difference_coeff_mem Y Φ (p i) 0⟩ : Φ.O))).trace =
      MvPolynomial.X i * MvPolynomial.C (Φ.mat ⟨Y.normalizedKernelTaylorCoeff (p i) 0, kernel_difference_coeff_mem Y Φ (p i) 0⟩).trace := by
    simp only [Matrix.trace, Matrix.diag, polynomialMatrixHom_X_mul, polynomialMatrixHom_C, ← Finset.mul_sum, map_sum]
    rfl
  rw [h, trace_kernel_difference_zero, sub_eq_add_neg, map_add]
  ring

end Main

section Trunc
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P) {e : ℕ} (Φ : RelativeHeightBounds Y e) (p : M → ι)

lemma X_pow_dvd_matrix_series_sub (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L))
    (hKernel24 : Y.IsKernelSeriesExpansion p κ γ) (T : PowerSeries (MvPolynomial M Φ.O))
    (hB : ∀ m β, ((PowerSeries.coeff m T).coeff β : Y.E) = (PowerSeries.coeff m (Y.kernelSeries p)).coeff β)
    (n : ℕ) (a b : Fin (𝓑.m + 1)) :
    PowerSeries.X ^ n ∣ (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n, γ l j •
      (Φ.matrixValue (Y.normalizedKernelTaylorCoeff (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a) :
        Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) (PowerSeries (MvPolynomial M P.L))) a b -
      PowerSeries.mk (fun m => polynomialMatrixHom Φ.mat.toRingHom (PowerSeries.coeff m T) a b) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
  ext β
  rw [polynomialMatrixHom_apply, coeff_mapCoefficients _ (by simp)]
  have hu : (PowerSeries.coeff m T).coeff β = algebraMap P.L Φ.O ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β •
        (⟨Y.normalizedKernelTaylorCoeff (p l) j, kernel_difference_coeff_mem Y Φ (p l) j⟩ : Φ.O) := by
    apply Subtype.ext
    rw [hB, hKernel24.2]
    simp
  have hEntryEq : ∀ l j, Φ.matrixValue (Y.normalizedKernelTaylorCoeff (p l) j) = Φ.mat ⟨_, kernel_difference_coeff_mem Y Φ (p l) j⟩ := fun l j => by
    unfold RelativeHeightBounds.matrixValue
    simp [kernel_difference_coeff_mem Y Φ (p l) j]
  have hCoeffMulC : ∀ (q : MvPolynomial M P.L) (x : P.L) β, (q * MvPolynomial.C x).coeff β = q.coeff β * x :=
    fun q x β => by rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
  have hsum : ∀ F : M → ℕ → P.L, ∑ l, ∑ j ∈ range n, (PowerSeries.coeff m (γ l j)).coeff β * F l j =
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β * F l j := by
    intro F
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_subset (Finset.range_mono hm.le) fun j _ hj => ?_).symm
    have hz := PowerSeries.X_pow_dvd_iff.mp (hKernel24.1 l j) m (by simp at hj; omega)
    simp [hz]
  rw [hu]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, hEntryEq, smul_eq_mul,
    map_add, map_sum, PowerSeries.coeff_mul_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, Matrix.algebraMap_matrix_apply, map_smul]
  by_cases hab : a = b
  · subst hab
    simp [hsum, hCoeffMulC]
  · simp [hab, hsum, hCoeffMulC]

end Trunc

end DetCongruenceFromSeriesIdentities

open DetCongruenceFromSeriesIdentities in
theorem matrix_series_of_derivation_hypotheses : DetCongruenceFromSeriesIdentities := by
  intro hP hps k K _ _ _ _ 𝓑 ι M _ _ P Y e Φ p κ γ hKernel24 n
  obtain ⟨derivation3, hPsHom⟩ := (hps Φ.O M (weightedSubringDerivation Y Φ p)).1
  obtain ⟨deltaBase, hProductAux13⟩ := (hps P.L M (weightedBaseDerivation p)).1
  obtain ⟨delta8, hPsMap⟩ := (hps P.L 𝓑.Index2 (rationalDualDerivation (P := P))).1
  set linSum : MvPolynomial M Φ.O :=
    ∑ i, MvPolynomial.X i * MvPolynomial.C (⟨Y.normalizedKernelTaylorCoeff (p i) 0, kernel_difference_coeff_mem Y Φ (p i) 0⟩ : Φ.O) with hfLocal
  have hB : ∀ m β, ((PowerSeries.coeff m (frobeniusRootMatrix derivation3 linSum)).coeff β : Y.E) =
      (PowerSeries.coeff m (Y.kernelSeries p)).coeff β := by
    intro m β
    have h1 : frobeniusRootMatrix (⇑derivation3) linSum = frobeniusRootMatrix (weightedCoeffDerivative fun i => ⇑(weightedSubringDerivation Y Φ p i)) linSum := by
      congr 1
      funext q
      exact hPsHom q
    have h2 : MvPolynomial.map Φ.O.val.toRingHom linSum =
        ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.normalizedKernelTaylorCoeff (p i) 0) := by
      simp [hfLocal]
    have h3 := (hps Φ.O M (weightedSubringDerivation Y Φ p)).2 Y.E (weightedExtensionDerivation Y p) Φ.O.val.toRingHom (fun _ _ => rfl) linSum m
    rw [h2] at h3
    have h4 := congrArg (fun q => q.coeff β) h3
    rw [MvPolynomial.coeff_map] at h4
    rw [h1]
    exact h4.symm
  obtain ⟨-, -, -, hSlotFourth⟩ := hP (MvPolynomial M Φ.O) derivation3
  have hA := hSlotFourth (MvPolynomial M P.L) (Fin (𝓑.m + 1)) deltaBase (polynomialMatrixHom Φ.mat.toRingHom)
    (polynomialMatrixHom_derivation Y Φ p derivation3 hPsHom deltaBase hProductAux13) linSum
  obtain ⟨hSlotFirst, hSlotSecond, hSlotThird, -⟩ := hP (MvPolynomial M P.L) deltaBase
  rw [trace_weighted_kernel_polynomial, hSlotFirst, hSlotSecond] at hA
  · have hDeltaC : deltaBase (MvPolynomial.C (shiftedParameterProduct P e)) = (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, kernelCorrectionCoeff P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) * MvPolynomial.C (shiftedParameterProduct P e) := by
      rw [polynomial_derivation_C _ deltaBase hProductAux13, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [weightedBaseDerivation_apply, mul_assoc, ← map_mul]
      congr 2
      simp only [partial_shiftedParameterProduct, smul_eq_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hCoeffMul : ∀ (c : P.L) (q : MvPolynomial 𝓑.Index2 P.L),
        segmentPoint (fun i => coordinateValue P (.inr (p i))) (c • q) = c • segmentPoint (fun i => coordinateValue P (.inr (p i))) q :=
      fun c q => map_smul (MvPolynomial.aeval _) c q
    have hC : segmentPoint (fun i => coordinateValue P (.inr (p i))) (MvPolynomial.C (shiftedParameterProduct P e)) = MvPolynomial.C (shiftedParameterProduct P e) :=
      MvPolynomial.aeval_C _ _
    have hIterMem4 : ∀ r q, segmentPoint (fun i => coordinateValue P (.inr (p i))) ((directionalDerivation P)^[r] q) =
        (⇑deltaBase)^[r] (segmentPoint (fun i => coordinateValue P (.inr (p i))) q) := by
      intro r
      induction r with
      | zero => exact fun q => rfl
      | succ r ih =>
        intro q
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', weighted_and_dual_poly_derivations p deltaBase hProductAux13 delta8 hPsMap, ih]
    have hT : PowerSeries.C (MvPolynomial.C (shiftedParameterProduct P e)) * frobeniusRootMatrix deltaBase (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, kernelCorrectionCoeff P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) =
        restrictedTaylorSeries P p (shiftedParameterProduct P e) := by
      ext m
      rw [PowerSeries.coeff_C_mul, hSlotThird _ _ m hDeltaC, restrictedTaylorSeries, PowerSeries.coeff_mk, taylorCoeff, hCoeffMul, hIterMem4, hC,
        ← algebraMap_smul P.L ((m.factorial : ℚ)⁻¹)]
      congr 1
      simp
    have key : ∀ c D₁ D₂ E t : PowerSeries (MvPolynomial M P.L), PowerSeries.X ^ n ∣ D₁ - D₂ → D₂ = E * t →
        PowerSeries.X ^ n ∣ c * D₁ - E * (c * t) := by
      intro c D₁ D₂ E t h h2
      rw [show c * D₁ - E * (c * t) = c * (D₁ - D₂) by rw [h2]; ring]
      exact dvd_mul_of_dvd_right h _
    rw [← hT]
    refine key _ _ _ _ _ ?_ hA
    rw [← Ideal.mem_span_singleton]
    refine det_sub_mem_ideal_of_entrywise _ _ _ fun a b => Ideal.mem_span_singleton.mpr ?_
    rw [Matrix.of_apply]
    exact X_pow_dvd_matrix_series_sub Y Φ p κ γ hKernel24 _ hB n a b
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, polynomial_derivation_X _ deltaBase hProductAux13, polynomial_derivation_C _ deltaBase hProductAux13]
    simp [weighted_derivation_inv_shift]

end ArithmeticResults.Curves2
