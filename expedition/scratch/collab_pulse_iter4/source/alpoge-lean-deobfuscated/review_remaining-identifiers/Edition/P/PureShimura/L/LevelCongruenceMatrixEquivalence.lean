/- Reading edition
Defines level-M equivalence of rational matrices up to powers of a prime l, integral
matrices over a valuation subring, and a combined agreement relation, proving symmetry,
transitivity, and compatibility with multiplication and congruence subgroups.
-/

import P.PureShimura.C.CongruenceSubgroupLevelArithmetic
import P.PureShimura.V.VectorFieldJetsAndConjugationAxioms
import P.Siegel.T.ThetaRootsOfUnityAlgebraicity
import P.Siegel.P.PolynomialBoundedFunctionsAndValuations

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.Q
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds
open PureShimura2.LinearGroup.SubmoduleModel (intMatrixToRat_mul intMatrixToRat_injective)
open PureShimura2.LinearGroup (weights5 queryKey adjoint_map_ringHom congr_refl2 sameValueAt_symm sameValueAt_trans sameValueAt_mul2 sameValueAt_of_dvd correspondenceOfDatum inverse_matching_holds roundedWeight_le_scaled)
open PureShimura2.normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion IsAdaptedSelfCentralizingSubspace ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet inSomeLocalChart SubFamily)
variable {D : Datum2} {p d M N j n : ℕ} {v : Place2 p} {V : ValuationSubring ℂ}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, Place2 p → Prop}
theorem mono_of_valuation_lt_one (h : ForAlmostAllPrimes P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : ForAlmostAllPrimes Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem valData_of_large_primes (h : ForAlmostAllPrimes P) : HasBoundedProjectiveCoords fun p v => P p v.V := mono_of_valuation_lt_one h fun _ _ _ _ a _ => a
theorem valData_mono_imp (h : HasBoundedProjectiveCoords R) (k : ∀ p v, p.Prime → R p v → R' p v) : HasBoundedProjectiveCoords R' := mono_of_valuation_lt_one h fun p _ a _ b l => k p _ a (b l)
theorem valData_and (h : HasBoundedProjectiveCoords R) (k : HasBoundedProjectiveCoords R') : HasBoundedProjectiveCoords fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem valData_forall {ι : Type} [Finite ι] {R : ι → ∀ p, Place2 p → Prop} (h : ∀ i, HasBoundedProjectiveCoords (R i)) : HasBoundedProjectiveCoords fun p v => ∀ i, R i p v := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem valData_coprime (h : 0 < N) : HasBoundedProjectiveCoords fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem valuation_natCast_eq_one8 (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  Siegel2.uniformHeightOrSubspace.AnalyticRigidity.valuation_natCast_eq_one6 v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem valData_mem {c : ℂ} (h : IsAlgebraic ℚ c) : HasBoundedProjectiveCoords fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine valData_mono_imp (valData_coprime (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (Siegel2.ValuationGaloisDescent.integers_mem_valuationSubring v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, valuation_natCast_eq_one8 a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem valData_to_split (h : HasBoundedProjectiveCoords R) : FunctionalTranscendence R := ⟨⊥, inferInstance, valData_mono_imp h fun _ _ _ a _ => a⟩
theorem splitData_mono_imp (h : FunctionalTranscendence R) (k : ∀ p v, p.Prime → R p v → R' p v) : FunctionalTranscendence R' :=
  h.imp fun _ a => ⟨a.1, valData_mono_imp a.2 fun p v b c s => k p v b (c s)⟩
theorem splitData_and (h : FunctionalTranscendence R) (k : FunctionalTranscendence R') : FunctionalTranscendence fun p v => R p v ∧ R' p v := by
  obtain ⟨K, _, a⟩ := h
  obtain ⟨L, _, b⟩ := k
  exact ⟨K ⊔ L, inferInstance, valData_mono_imp (valData_and a b) fun p v _ c s =>
    ⟨c.1 fun x t => s x (le_sup_left (b := L) t), c.2 fun x t => s x (le_sup_right (a := K) t)⟩⟩
theorem splitData_hypothesis (K : TriBits) [f : FiniteDimensional ℚ K] : FunctionalTranscendence fun p v => IteratedContraction K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
end

section
variable {l : ℕ} {α β γ : SquareMatrix n ℚ} {A B : SquareMatrix n ℤ}
def IntegralAfterPower (l : ℕ) (α : SquareMatrix n ℚ) : Prop := ∃ (k : ℕ) (A : SquareMatrix n ℤ), queryKey A = (l : ℚ) ^ k • α
theorem lPowDen_intCast (A : SquareMatrix n ℤ) : IntegralAfterPower l (queryKey A) := ⟨0, A, by simp⟩
theorem lPowDen_of_degree_pow {α : SquareMatrix D.n ℚ} (h : IsBoundedIsogeny D D (l ^ j) α) : IntegralAfterPower l α := ⟨j, by simpa using exists_int_scaled_of_height h⟩
theorem eqv_refl : Eqv l M α α := ⟨0, 0, by simp⟩
theorem eqv_symm (h : Eqv l M α β) : Eqv l M β α := let ⟨k, A, e⟩ := h
  ⟨k, -A, by rw [← neg_sub, smul_neg, e, ← smul_neg]; exact congrArg _ (Matrix.map_neg _ Int.cast_neg A).symm⟩
theorem eqv_trans (h : Eqv l M α β) (h' : Eqv l M β γ) : Eqv l M α γ := let ⟨k, A, e⟩ := h; let ⟨k', B, e'⟩ := h'
  ⟨k + k', (l : ℤ) ^ k' • A + (l : ℤ) ^ k • B, Matrix.ext fun i j => by
    have a := congrFun₂ e i j
    have b := congrFun₂ e' i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, map_apply, smul_eq_mul] at a b ⊢
    push_cast
    linear_combination l ^ k' * a + l ^ k * b⟩
theorem eqv_mul_mul_of_lPowDen {δ δ' : SquareMatrix n ℚ} (a : IntegralAfterPower l δ) (b : IntegralAfterPower l δ') (h : Eqv l M α β) : Eqv l M (δ * α * δ') (δ * β * δ') :=
  let ⟨k, A, e⟩ := h; let ⟨i, B, f⟩ := a; let ⟨i', B', f'⟩ := b
  ⟨i + k + i', B * A * B', by
    change _ = (M : ℚ) • queryKey _
    rw [intMatrixToRat_mul, intMatrixToRat_mul, ← smul_mul_assoc, ← mul_smul_comm, show (M : ℚ) • queryKey A = _ from e.symm, f, f', smul_mul_smul_comm,
      smul_mul_smul_comm, pow_add, pow_add, mul_sub, sub_mul]⟩
theorem castMatrix_one3 : queryKey (1 : SquareMatrix n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem mul_left4 {δ : SquareMatrix n ℚ} (a : IntegralAfterPower l δ) (h : Eqv l M α β) : Eqv l M (δ * α) (δ * β) := by
  simpa only [castMatrix_one3, mul_one] using eqv_mul_mul_of_lPowDen a (lPowDen_intCast 1) h
theorem eqv_mul_right {δ : SquareMatrix n ℚ} (a : IntegralAfterPower l δ) (h : Eqv l M α β) : Eqv l M (α * δ) (β * δ) := by
  simpa only [castMatrix_one3, one_mul] using eqv_mul_mul_of_lPowDen (lPowDen_intCast 1) a h
theorem eqv_of_dvd (c : M ∣ N) (h : Eqv l N α β) : Eqv l M α β := let ⟨k, A, e⟩ := h; let ⟨c, f⟩ := c
  ⟨k, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [f, Transfer4.queryKey, map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩
theorem exists_sub_eq_smul_of_sameValueAt (h : sameValueAt M A B) : ∃ W, queryKey A - queryKey B = (M : ℚ) • queryKey W := by
  choose w e using h
  exact ⟨of w, Matrix.ext fun i j => by simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)⟩
theorem eqv_of_same_value (h : sameValueAt M A B) : Eqv l M (queryKey A) (queryKey B) := let ⟨W, e⟩ := exists_sub_eq_smul_of_sameValueAt h; ⟨0, W, by rw [pow_zero, one_smul]; exact e⟩
theorem congr_of_eqv_of_coprime (c : M.Coprime l) (h : Eqv l M (queryKey A) (queryKey B)) : sameValueAt M A B := fun i j => let ⟨k, W, e⟩ := h
  (Nat.isCoprime_iff_coprime.2 (c.pow_right k)).dvd_of_dvd_mul_left ⟨W i j, Int.cast_injective (α := ℚ) (by simpa using congrFun₂ e i j)⟩
end

def matrixSubring2 (V : ValuationSubring ℂ) (n : ℕ) : Subring (SquareMatrix n ℂ) := V.subtype.mapMatrix.range
theorem mem_integralMatrices_iff {A : SquareMatrix n ℂ} : A ∈ matrixSubring2 V n ↔ ∀ i j, A i j ∈ V :=
  ⟨fun ⟨B, e⟩ i j => e ▸ (B i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem intCast_mem_integralMatrices (A : SquareMatrix n ℤ) : ratMatrixToComplex (queryKey A) ∈ matrixSubring2 V n := mem_integralMatrices_iff.2 fun i j => by simp
theorem rat_cast_int_matrix_mulVec (A B : SquareMatrix n ℚ) : ratMatrixToComplex (A * B) = ratMatrixToComplex A * ratMatrixToComplex B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem ratMatrixCast_sub (A B : SquareMatrix n ℚ) : ratMatrixToComplex (A - B) = ratMatrixToComplex A - ratMatrixToComplex B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem rat_cast_single_one : ratMatrixToComplex (1 : SquareMatrix n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem cast_nat_smul (c : ℕ) (A : SquareMatrix n ℚ) : ratMatrixToComplex ((c : ℚ) • A) = (c : ℂ) • ratMatrixToComplex A := Matrix.ext fun i j => by simp
theorem mem_integralMatrices_of_coprime_degree {α : SquareMatrix D.n ℚ} (hp : p.Prime) (c : d.Coprime p) (h : IsBoundedIsogeny D D d α) : ratMatrixToComplex α ∈ matrixSubring2 v.V D.n := mem_integralMatrices_iff.2 fun i j => by
  obtain ⟨A, e⟩ := exists_int_scaled_of_height h
  have := (v.V.valuation_le_one_iff _).2 (mem_integralMatrices_iff.1 (intCast_mem_integralMatrices A) i j)
  rwa [e, cast_nat_smul, Matrix.smul_apply, smul_eq_mul, map_mul, valuation_natCast_eq_one8 hp c, one_mul, v.V.valuation_le_one_iff] at this
def Db (v : Place2 p) (j : ℕ) (A : SquareMatrix n ℂ) : Prop := ∃ W ∈ matrixSubring2 v.V n, A = (p : ℂ) ^ j • W
section
variable {A B : SquareMatrix n ℂ}
theorem Db.add (h : Db v j A) (k : Db v j B) : Db v j (A + B) :=
  let ⟨_, a, e⟩ := h; let ⟨_, b, f⟩ := k; ⟨_, add_mem a b, by rw [e, f, smul_add]⟩
theorem Db.mul_left3 (h : Db v j A) (k : B ∈ matrixSubring2 v.V n) : Db v j (B * A) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem k a, by rw [e, mul_smul_comm]⟩
theorem Db.r (h : Db v j A) (k : B ∈ matrixSubring2 v.V n) : Db v j (A * B) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem a k, by rw [e, smul_mul_assoc]⟩
theorem Db.neg2 (h : Db v j A) : Db v j (-A) := by simpa using h.mul_left3 (neg_mem (one_mem _))
theorem Db.of_dist_le2 (h : Db v j A) (e : B = A) : Db v j B := e ▸ h
theorem pDivisible_zero : Db v j (0 : SquareMatrix n ℂ) := ⟨0, zero_mem _, by simp⟩
theorem pDivisible_sub_of_congr {A B : SquareMatrix n ℤ} (h : sameValueAt (p ^ j) A B) : Db v j (ratMatrixToComplex (queryKey A) - ratMatrixToComplex (queryKey B)) := let ⟨W, e⟩ := exists_sub_eq_smul_of_sameValueAt h
  ⟨_, intCast_mem_integralMatrices W, by rw [← ratMatrixCast_sub, e, cast_nat_smul, Nat.cast_pow]⟩
end
def KilledByAll (D : Datum2) (x : Vec2 D.n ℂ) : Prop := ∀ y ∈ D.X, D.complexAdjoint y *ᵥ x = 0
structure KernelProjector (D : Datum2) (E : SquareMatrix D.n ℂ) : Prop where
  kl : ∀ x, KilledByAll D x ↔ E *ᵥ x = x
  sq : E * E = E
  hk : ∀ d α, IsBoundedIsogeny D D d α → ratMatrixToComplex α * E = E * ratMatrixToComplex α
def IsEquivariantProjection (v : Place2 p) (E : SquareMatrix D.n ℂ) : Prop := E ∈ matrixSubring2 v.V D.n ∧ ∀ (C : D.ThetaFamilyData) σ y y' u j N, C.GaloisCompatibleData σ y y' u → 0 < N → p ^ j ∣ N →
  Db v j (ratMatrixToComplex (queryKey (u N)) * E - E * ratMatrixToComplex (queryKey (u N)))
theorem hasHomogeneousRepresentation_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : SquareMatrix D.n R} (h : harm D.L g) : harm D.L (g.map f) :=
  LinearMap.congr_fun ((Pi.basisFun S _).ext (f₁ := LinearMap.mulLeft S (g.map f) ∘ₗ adLinear D.L S)
    (f₂ := LinearMap.mulRight S (g.map f) ∘ₗ adLinear D.L S ∘ₗ (g.map f).mulVecLin) fun i => by
      have := congrArg (·.map f) (h (Pi.single i 1))
      have e : f ∘ Pi.single i 1 = Pi.single i 1 := funext fun s => by simp [Pi.single_apply, apply_ite f]
      have e' : f ∘ (g *ᵥ Pi.single i 1) = g.map f *ᵥ Pi.single i 1 := funext fun s => by simp
      simp only [Matrix.map_mul, adjoint_map_ringHom, e, e'] at this
      rw [Pi.basisFun_apply]; exact this)
theorem projective_chart_result_of_embedding {ι : Type} [Finite ι] (x : ι → ℂ) (al : ∀ s, IsAlgebraic ℚ (x s)) : ∃ (k : ℕ) (b : Fin k → ℂ) (φ : Fin k → ℂ →ₗ[ℚ] ℚ),
    (∀ i, IsAlgebraic ℚ (b i)) ∧ ∀ s, x s = ∑ i, b i * φ i (x s) := by
  obtain ⟨W, f, m, l⟩ : ∃ W : Submodule ℚ ℂ, FiniteDimensional ℚ W ∧ (∀ s, x s ∈ W) ∧ ∀ y ∈ W, IsIntegral ℚ y :=
    ⟨.span ℚ (Set.range x), .span_of_finite ℚ (Set.finite_range _), fun s => Submodule.subset_span ⟨s, rfl⟩, fun y h => by
      induction h using Submodule.span_induction with
      | mem _ h => obtain ⟨s, rfl⟩ := h; exact (al s).isIntegral
      | zero => exact isIntegral_zero
      | add _ _ _ _ a b => exact a.add b
      | smul c _ _ a => exact a.smul c⟩
  have b := Module.finBasis ℚ W
  choose φ hφ using fun i => (b.coord i).exists_extend
  refine ⟨_, fun i => b i, φ, fun i => (l _ (b i).2).isAlgebraic, fun s =>
    (congrArg W.subtype (b.sum_repr ⟨x s, m s⟩)).symm.trans ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Rat.smul_def, mul_comm, show φ i (x s) = b.repr ⟨x s, m s⟩ i from LinearMap.congr_fun (hφ i) ⟨x s, m s⟩]
  rfl
theorem exists_scaled_trace_projection {e : SquareMatrix D.n ℂ} (al : ∀ i j, IsAlgebraic ℚ (e i j)) (hCommute29 : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) :
    ∃ (k : ℕ) (a : Fin k → ℂ) (Z : Fin k → SquareMatrix D.n ℤ), (∀ i, IsAlgebraic ℚ (a i)) ∧
      (∀ i x, Z i * ad D.L ℤ x = ad D.L ℤ x * Z i) ∧ e = ∑ i, a i • ratMatrixToComplex (queryKey (Z i)) := by
  obtain ⟨k, b, φ, hPhiSpec, hb⟩ := projective_chart_result_of_embedding (fun i : Fin D.n × Fin D.n => e i.1 i.2) fun i => al i.1 i.2
  choose d Z _ d0 hDataZ _ using fun i => LinearGroup.exists_common_denominator_matrix (e.map (φ i)) (e.map (φ i))
  refine ⟨k, fun i => b i / d i, Z, fun i => mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (hPhiSpec i)) (natCast_mem _ _)),
    fun i x => intMatrixToRat_injective ?_, Matrix.ext fun s t => (hb (s, t)).trans ?_⟩
  · have c := hCommute29 fun i => x i
    rw [show ad D.L ℂ (fun i => x i) = (ad D.L ℤ x).map Int.cast from (adjoint_map_ringHom D.L (Int.castRingHom ℂ) x).symm] at c
    generalize ad D.L ℤ x = A at c ⊢
    rw [intMatrixToRat_mul, intMatrixToRat_mul, hDataZ, smul_mul_assoc, mul_smul_comm]
    refine congrArg (_ • ·) (Matrix.ext fun s t => ?_)
    have u : ∀ (z : ℤ) y, φ i (z * y) = z * φ i y := fun z y => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := congrArg (φ i) (congrFun₂ c s t)
    simp only [Matrix.mul_apply, map_apply, map_sum, mul_comm (e s _), u] at this
    simpa only [Matrix.mul_apply, map_apply, mul_comm (φ i (e s _))] using this
  · rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hDataZ, cast_nat_smul, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 i).ne')]
    rfl
theorem consequence_of_common_and_shared (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) (eq_zero_of_posDef_conj : LinearGroup.CorrespondenceCommutesWithCentralizer) (D : Datum2) : ∃ E, KernelProjector D E ∧ HasBoundedProjectiveCoords fun _ v => IsEquivariantProjection v E := by
  obtain ⟨e, hElementCondition, al, cm, -⟩ := hIdempotentExists D
  obtain ⟨sq, hCommute29, -⟩ := e2 D e hElementCondition
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have hComplexMapMulVec : ∀ y, r e *ᵥ permutationTags y = permutationTags (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace hCommute29 : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := hCommute29
  obtain ⟨k, a, Z, a1, hTraceOrthBounds, hTopGram⟩ := exists_scaled_trace_projection (e := r e) (fun i j => (al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))
    fun x => (hCommute29 x).1.trans (hCommute29 x).2.symm
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    valData_mono_imp (valData_forall fun i => valData_mem (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [hTopGram]; exact sum_mem fun i _ => mem_integralMatrices_iff.2 fun s t => mul_mem (h i) (mem_integralMatrices_iff.1 (intCast_mem_integralMatrices _) s t)), fun C σ y y' u j N m hMem c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => eq_zero_of_ad_eq_zero D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [Datum2.complexAdjoint, ← hElementCondition.1 y t, ← hComplexMapMulVec, ← (hCommute29 _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (hCommute29 x).2, ← mulVec_mulVec, show (Pi.single i 1 : Vec2 D.n ℂ) = permutationTags (Pi.single i 1) from
      funext fun s => by simp [permutationTags, Pi.single_apply, apply_ite], hComplexMapMulVec, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ permutationTags w = 0) (fun y t => by rw [ad_mul_vec_antisymm, neg_eq_zero]; exact h y t)
      (by rw [show permutationTags 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show permutationTags (w + w') = permutationTags w + permutationTags w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show permutationTags (c • w) = (c : ℂ) • permutationTags w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (hElementCondition.2 _).1
  · obtain ⟨β, -, -, b⟩ := exists_inverse_denomIso h
    have := congrArg r (cm (realMatrix α) ⟨⟨isUnit_det_of_right_inverse ((ratMatrixToReal_mul α β).symm.trans (by rw [b]; exact realMatrix_one)),
      hasHomogeneousRepresentation_map (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (realMatrix α) = ratMatrixToComplex α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, hTopGram, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (Db v j) (fun _ _ => Db.add) pDivisible_zero fun i _ => ((pDivisible_sub_of_congr (sameValueAt_of_dvd c (sameValueAt_symm
      (eq_zero_of_posDef_conj D C σ y y' u m _ (hTraceOrthBounds i) N hMem)))).mul_left3 (B := a i • 1) (mem_integralMatrices_iff.2 fun s t => mul_mem (h i) (mem_integralMatrices_iff.1 (one_mem _) s t))).of_dist_le2 ?_
    rw [intMatrixToRat_mul, intMatrixToRat_mul, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
variable {E : SquareMatrix D.n ℂ} (P : KernelProjector D E) (i : IsEquivariantProjection v E) {α β γ : SquareMatrix D.n ℚ} {A B U : SquareMatrix D.n ℤ}
include P i
theorem isAdapted_iff_heightDominated : IsAdapted v D j α β ↔ Db v j ((ratMatrixToComplex α - ratMatrixToComplex β) * E) := by
  rw [← ratMatrixCast_sub]
  refine ⟨fun h => ?_, fun ⟨W, a, e⟩ x b c s => ⟨(W *ᵥ x) s, show ∑ t, W s t * x t ∈ v.V from sum_mem fun t _ => mul_mem (mem_integralMatrices_iff.1 a s t) (b t), by
    rw [← congrArg (_ *ᵥ ·) ((P.kl x).1 c), mulVec_mulVec, e, smul_mulVec]; rfl⟩⟩
  choose w a b using fun t => h (E · t) (fun s => mem_integralMatrices_iff.1 i.1 s t) ((P.kl _).2 (funext fun s => congrFun₂ P.sq s t))
  exact ⟨of fun s t => w t s, mem_integralMatrices_iff.2 fun s t => a t s, Matrix.ext fun s t => b t s⟩
theorem agree_symm (h : IsRelated2 v N j α β) : IsRelated2 v N j β α :=
  ⟨eqv_symm h.1, (isAdapted_iff_heightDominated P i).2 (((isAdapted_iff_heightDominated P i).1 h.2).neg2.of_dist_le2 (by noncomm_ring))⟩
theorem agree_trans (h : IsRelated2 v N j α β) (k : IsRelated2 v N j β γ) : IsRelated2 v N j α γ :=
  ⟨eqv_trans h.1 k.1, (isAdapted_iff_heightDominated P i).2 ((((isAdapted_iff_heightDominated P i).1 h.2).add ((isAdapted_iff_heightDominated P i).1 k.2)).of_dist_le2 (by noncomm_ring))⟩
theorem agree_of_congr_mul_pow (h : sameValueAt (N * p ^ j) A B) : IsRelated2 v N j (queryKey A) (queryKey B) :=
  ⟨eqv_of_same_value (sameValueAt_of_dvd (Dvd.intro _ rfl) h), (isAdapted_iff_heightDominated P i).2 ((pDivisible_sub_of_congr (sameValueAt_of_dvd (Dvd.intro_left _ rfl) h)).r i.1)⟩
theorem agree_intMatrix_mul_left (U : SquareMatrix D.n ℤ) (h : IsRelated2 v N j α β) : IsRelated2 v N j (queryKey U * α) (queryKey U * β) :=
  ⟨mul_left4 (lPowDen_intCast U) h.1, (isAdapted_iff_heightDominated P i).2 ((((isAdapted_iff_heightDominated P i).1 h.2).mul_left3 (intCast_mem_integralMatrices U)).of_dist_le2 (by rw [rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec]; noncomm_ring))⟩
theorem agree_mul_congruence_right (g : IntGL D.n) (k : g ∈ D.level2 M) (h : IsRelated2 v N j α β) : IsRelated2 v N j (α * queryKey g.1) (β * queryKey g.1) :=
  ⟨eqv_mul_right (lPowDen_intCast _) h.1, (isAdapted_iff_heightDominated P i).2 ((((isAdapted_iff_heightDominated P i).1 h.2).r (intCast_mem_integralMatrices g.1)).of_dist_le2 (by
    rw [rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, ← sub_mul, mul_assoc, P.hk _ _ (exists_denomIso_of_mem_congruence k).choose_spec, mul_assoc]))⟩
theorem agree_mul_right_of_commutator (c : Db v j (ratMatrixToComplex (queryKey U) * E - E * ratMatrixToComplex (queryKey U))) (h : IsRelated2 v N j (queryKey A) (queryKey B)) : IsRelated2 v N j (queryKey (A * U)) (queryKey (B * U)) := by
  rw [intMatrixToRat_mul, intMatrixToRat_mul]
  exact ⟨eqv_mul_right (lPowDen_intCast _) h.1, (isAdapted_iff_heightDominated P i).2 (((((isAdapted_iff_heightDominated P i).1 h.2).r (intCast_mem_integralMatrices U)).add (c.mul_left3 (sub_mem (intCast_mem_integralMatrices A) (intCast_mem_integralMatrices B)))).of_dist_le2 (by
    rw [rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec]; noncomm_ring))⟩
theorem adapted_level_zero : IsAdapted v D 0 (queryKey A) (queryKey B) := (isAdapted_iff_heightDominated P i).2 ⟨_, mul_mem (sub_mem (intCast_mem_integralMatrices A) (intCast_mem_integralMatrices B)) i.1, by simp⟩
omit P i
theorem agree_of_dvd (c : M ∣ N) (h : IsRelated2 v N j α β) : IsRelated2 v M j α β := ⟨eqv_of_dvd c h.1, h.2⟩
theorem agree_one_of_mem_levelSubgroup {g : IntGL D.n} (h : g ∈ affineLineGrading v D N j) : IsRelated2 v N j (queryKey g.1) (queryKey 1) := ⟨eqv_of_same_value (congr_one_of_mem_congruence h.1), castMatrix_one3 (n := D.n) ▸ h.2⟩
theorem mem_levelSubgroup_of_agree_one {g : IntGL D.n} (c : N.Coprime p) (k : g ∈ D.level2 M) (h : IsRelated2 v N j (queryKey g.1) (queryKey 1)) : g ∈ affineLineGrading v D N j :=
  ⟨mem_principalCongruenceSubgroup_of_congr k (congr_of_eqv_of_coprime c h.1), castMatrix_one3 (n := D.n) ▸ h.2⟩

end PureShimura2.Lattice3.Q
