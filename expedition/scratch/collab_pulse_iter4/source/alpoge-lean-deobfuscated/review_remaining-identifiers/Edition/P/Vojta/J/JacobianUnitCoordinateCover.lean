/- Reading edition
Studies Jacobians of derivation bases, shows they are nonzero on transcendence bases and
on unit triples z, 1+z, 1+z⁻¹, and builds valuation-unit coordinates making scaled form
coefficients integral, yielding a Gaussian witness.
-/

module

public import P.Vojta.C.ChartCoordinatesAndFunctionFieldEval

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2.ChartHeightSupport

open ArithmeticCore.V.SchemeSetting2 MvPolynomial NumberField Module ArithmeticCore.V.Vojta StatementData

theorem is_algebraic_adjoin_of_alg_of_size5 {K : Type} [Field K] [CharZero K] {n g : ℕ}
    {t : Fin n → K} {x : K} (ht : AlgebraicIndependent ℚ t) (hx : AlgOfSize2 g t x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) x := by
  by_contra hnot
  obtain ⟨H, hH, -, hHSpec⟩ := hx
  have hind : AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim x t :=
    AlgebraicIndependent.option_iff.2 ⟨ht, hnot⟩
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  apply algebraicIndependent_iff_injective_aeval.1 hind
  rw [MvPolynomial.aeval_map_algebraMap, map_zero, map_zero, hHSpec]

theorem hasTrdeg_of_algebraic_generators {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] {n g : ℕ} {ι : Type} (t : Fin n → K) (w : ι → K)
    (ht : AlgebraicIndependent ℚ t) (hw : ∀ o, AlgOfSize2 g t (w o)) (hgen : gen w = ⊤) :
    HasTrdeg2 k K n := by
  set L := IntermediateField.adjoin ℚ (Set.range t)
  have hIntegral89 : ∀ o, IsIntegral L (w o) := fun o =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (is_algebraic_adjoin_of_alg_of_size5 ht (hw o))).isIntegral
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
      (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  have halg : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
    IntermediateField.isAlgebraic_adjoin fun _ ⟨o, ho⟩ => ho ▸ hIntegral89 o
  have hL : Algebra.IsAlgebraic L K := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin L (Set.range w) := by
      have : z ∈ gen w := hgen ▸ IntermediateField.mem_top
      exact hle this
    exact (IntermediateField.isAlgebraic_iff
      (x := (⟨z, hz⟩ : IntermediateField.adjoin L (Set.range w)))).1 (halg.isAlgebraic _)
  have hTranscBasis : IsTranscendenceBasis ℚ t :=
    ht.isTranscendenceBasis_iff_isAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff_top.1 hL)
  exact ⟨t, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).1 hTranscBasis⟩

theorem algebra_map_mem_valuation_subring {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (a : k) :
    algebraMap k K a ∈ O := by
  set x := algebraMap k K a
  have hx : IsIntegral ℚ x := (Algebra.IsIntegral.isIntegral a).map (algebraMap k K).toRatAlgHom
  let φ : ℚ →+* O := (algebraMap ℚ K).codRestrict O fun q => by
    rw [eq_ratCast]
    exact hO q
  have hφ : (algebraMap O K).comp φ = algebraMap ℚ K := by
    ext q
    rfl
  have hIntegralX : IsIntegral O x := by
    refine ⟨(minpoly ℚ x).map φ, (minpoly.monic hx).map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ, ← Polynomial.aeval_def, minpoly.aeval]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hIntegralX
  rw [← hy]
  exact y.2

theorem valuation_eq_one_or_one_add {K : Type} [Field K] (O : ValuationSubring K) {u : K}
    (hu : u ∈ O) : O.valuation u = 1 ∨ O.valuation (1 + u) = 1 := by
  rcases (O.valuation_le_one_iff u).mpr hu |>.lt_or_eq with h | h
  · right
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  · exact Or.inl h

theorem exists_integral_chart_rescaling {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hS : ChartDifferentialExpansion) (hR : DivisorialRegularity) (hF : LocalFormGenerator)
    {n m : ℕ} (hn : HasTrdeg2 k K n) (y : Fin 0 → K) (A : JacobianChart y n) (t : Fin n → K)
    (f : Fin (n + 1) → K) (hf : BigDivisorial2 k m t f) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (hA : ∀ i, A.x i ∈ O) (i : Fin (n + 1)) :
    ∃ h ∈ O, (f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD2 k n t : PluriForm2 k K n m)) =
      h • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD2 k n fun l => A.x (.inl l)) := by
  set B : Subalgebra k K := Algebra.adjoin k (Set.range A.x) with hB
  obtain ⟨baseB, hdiff⟩ := hS k K n y A hn
  have hBSubO : ∀ z ∈ B, z ∈ O := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hA j
    | algebraMap a => exact hk a
    | add a b _ _ ha hb => exact O.add_mem _ _ ha hb
    | mul a b _ _ ha hb => exact O.mul_mem _ _ ha hb
  let ι : B →+* O :=
    { toFun := fun z => ⟨z, hBSubO z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let q : PrimeSpectrum B := ⟨(IsLocalRing.maximalIdeal O).comap ι, inferInstance⟩
  have hloc : ∀ z ∈ localizationSet B q, z ∈ O := by
    rintro z ⟨s, hs, hzEq⟩
    have hunit : IsUnit (ι s) := by
      by_contra hUnit
      exact hs ((IsLocalRing.mem_maximalIdeal _).2 hUnit)
    obtain ⟨v, hWitness⟩ := hunit.exists_left_inv
    have hv' : (v : K) * (s : K) = 1 := by
      have := congrArg (fun r : O => (r : K)) hWitness
      simpa [ι] using this
    have hz : z = (v : K) * ((s : K) * z) := by
      rw [← mul_assoc, hv', one_mul]
    rw [hz]
    exact O.mul_mem _ _ v.2 (hBSubO _ hzEq)
  have hInlMem : ∀ l, A.x (.inl l) ∈ localizationSet B q := by
    intro l
    refine ⟨1, ?_, ?_⟩
    · exact q.2.ne_top' ∘ fun h => (Ideal.eq_top_iff_one _).2 h
    · rw [OneMemClass.coe_one, one_mul]
      exact Algebra.subset_adjoin (Set.mem_range_self _)
  have hreg := hR k K n m B baseB hn _ (hf.2 i) q
  obtain ⟨h, hh, he⟩ := hF k K n m B q (fun l => A.x (.inl l)) hInlMem (hdiff q) q le_rfl _ hreg
  exact ⟨h, hloc h hh, he⟩

def jacobianDet3 {K : Type} [Field K] [CharZero K] {n : ℕ} (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K))
    (z : Fin n → K) : K :=
  (Matrix.of fun i j => shiftDerivation j (z i)).det

theorem jacobian_pow_eq_of_form_eq {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : PluriFormEvaluation) {n m : ℕ} (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K))
    {t u : Fin n → K} {a h : K}
    (he : (a • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD2 k n t : PluriForm2 k K n m)) =
      h • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD2 k n u)) :
    a * jacobianDet3 shiftDerivation t ^ m = h * jacobianDet3 shiftDerivation u ^ m := by
  obtain ⟨ev, -, homogeneousEvaluation⟩ := hE k K n m shiftDerivation
  have ht := homogeneousEvaluation fun _ => t
  have hu := homogeneousEvaluation fun _ => u
  have h1 := congrArg ev he
  rw [map_smul, map_smul, ht, hu] at h1
  simpa [jacobianDet3, smul_eq_mul, Finset.prod_const] using h1

theorem jacobian_ne_zero_of_form_ne_zero {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : PluriFormEvaluation) {n m : ℕ} (hm : 0 < m)
    (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) {u : Fin n → K} {h : K}
    (he : (h • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD2 k n u : PluriForm2 k K n m)) ≠ 0) :
    jacobianDet3 shiftDerivation u ≠ 0 := by
  intro h0
  obtain ⟨ev, hinj, homogeneousEvaluation⟩ := hE k K n m shiftDerivation
  have hu := homogeneousEvaluation fun _ => u
  apply he
  apply hinj
  rw [map_zero, map_smul, hu]
  simp only [jacobianDet3] at h0
  simp [Finset.prod_const, h0, hm.ne']

theorem log_jacobian_eq_det_div_prod2 (P : Pair) (z : Fin P.n → P.K) :
    P.logJacobian2 z = jacobianDet3 P.basisOfQDerivations z / ∏ i, z i := by
  have h := Matrix.det_mul_column (fun i => (z i)⁻¹) (Matrix.of fun i j => P.basisOfQDerivations j (z i))
  simp only [Matrix.of_apply] at h
  rw [Pair.logJacobian2, jacobianDet3, div_eq_inv_mul, ← Finset.prod_inv_distrib, ← h]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem jacobian_shift_one_invariant {K : Type} [Field K] [CharZero K] {n : ℕ}
    (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) (u : Fin n → K) (c : Fin n → Bool) :
    jacobianDet3 shiftDerivation (fun i => if c i then 1 + u i else u i) = jacobianDet3 shiftDerivation u := by
  unfold jacobianDet3
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  split_ifs <;> simp

def derivationConstants {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) :
    IntermediateField ℚ K where
  carrier := {z | D z = 0}
  mul_mem' {a b} (ha : D a = 0) (hb : D b = 0) := show D (a * b) = 0 by
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} (ha : D a = 0) (hb : D b = 0) := show D (a + b) = 0 by
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' q := D.map_algebraMap q
  inv_mem' a (ha : D a = 0) := show D a⁻¹ = 0 by rw [Derivation.leibniz_inv, ha, smul_zero]

def derivationOverIntermediateField {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (D : Derivation ℚ K K) (hD : ∀ a ∈ L, D a = 0) : Derivation L K K where
  toFun := D
  map_add' := D.map_add
  map_smul' a z := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    rw [Derivation.leibniz, show D (algebraMap L K a) = 0 from hD _ a.2, smul_zero, add_zero,
      smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem derivation_eq_zero_of_kills_basis {K : Type} [Field K] [CharZero K]
    {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (D : Derivation ℚ K K)
    (hD : ∀ i, D (t i) = 0) : D = 0 := by
  set L := IntermediateField.adjoin ℚ (Set.range t)
  have hL : ∀ a ∈ L, D a = 0 := fun a ha =>
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hD i) : L ≤ derivationConstants D) ha
  have : Algebra.IsAlgebraic L K := ht.isAlgebraic_field
  ext z
  have hsep : (minpoly L z).Separable := Algebra.IsSeparable.isSeparable L z
  have hz := (derivationOverIntermediateField L D hL).map_aeval (minpoly L z) z
  rw [minpoly.aeval, map_zero] at hz
  have hNonzero := hsep.aeval_derivative_ne_zero (minpoly.aeval L z)
  have hDerivZero13 : Polynomial.aeval z (Polynomial.derivative (minpoly L z)) * D z = 0 := by
    rw [hz]; rfl
  simpa [hNonzero] using hDerivZero13

theorem isTranscendenceBasis_of_algebraic_generators {K : Type} [Field K] [CharZero K] {n g : ℕ}
    {ι : Type} (t : Fin n → K) (w : ι → K) (ht : AlgebraicIndependent ℚ t)
    (hw : ∀ o, AlgOfSize2 g t (w o)) (hgen : gen w = ⊤) : IsTranscendenceBasis ℚ t := by
  set L := IntermediateField.adjoin ℚ (Set.range t)
  have hIntegral89 : ∀ o, IsIntegral L (w o) := fun o =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (is_algebraic_adjoin_of_alg_of_size5 ht (hw o))).isIntegral
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
      (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  have halg : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
    IntermediateField.isAlgebraic_adjoin fun _ ⟨o, ho⟩ => ho ▸ hIntegral89 o
  have hL : Algebra.IsAlgebraic L K := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin L (Set.range w) := by
      have : z ∈ gen w := hgen ▸ IntermediateField.mem_top
      exact hle this
    exact (IntermediateField.isAlgebraic_iff
      (x := (⟨z, hz⟩ : IntermediateField.adjoin L (Set.range w)))).1 (halg.isAlgebraic _)
  exact ht.isTranscendenceBasis_iff_isAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff_top.1 hL)

theorem jacobian_ne_zero_of_transcendence_basis {K : Type} [Field K] [CharZero K] {n : ℕ}
    (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (ht : IsTranscendenceBasis ℚ t) :
    jacobianDet3 shiftDerivation t ≠ 0 := by
  intro h
  obtain ⟨v, hWitness, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply hWitness
  have hD : ∑ j, v j • shiftDerivation j = 0 := by
    apply derivation_eq_zero_of_kills_basis ht
    intro i
    have := congrFun hMulVecZero i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    have hsum : (∑ j, v j • shiftDerivation j : Derivation ℚ K K) (t i) = ∑ j, v j • shiftDerivation j (t i) := by
      rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
      simp
    rw [hsum, ← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact funext fun j => Fintype.linearIndependent_iff.1 shiftDerivation.linearIndependent v hD j

def unitTriple2 {K : Type} [Field K] (z : K) : Fin 3 → K := ![z, 1 + z, 1 + z⁻¹]

theorem derivation_unitTriple {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (z : K)
    (c : Fin 3) : D (unitTriple2 z c) = ![1, 1, -(z⁻¹ ^ 2)] c * D z := by
  fin_cases c
  · simp [unitTriple2]
  · simp [unitTriple2]
  · simp [unitTriple2, Derivation.leibniz_inv, smul_eq_mul]

theorem exists_unitTriple_valuation_one {K : Type} [Field K] (O : ValuationSubring K) (z : K) :
    ∃ c, O.valuation (unitTriple2 z c) = 1 := by
  rcases lt_trichotomy (O.valuation z) 1 with h | h | h
  · refine ⟨1, ?_⟩
    change O.valuation (1 + z) = 1
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  · exact ⟨0, h⟩
  · refine ⟨2, ?_⟩
    change O.valuation (1 + z⁻¹) = 1
    have hWitness : O.valuation z⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans h)).2 h
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]

theorem jacobian_unitTriple_ne_zero {K : Type} [Field K] [CharZero K] {n : ℕ}
    (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (ht : ∀ l, t l ≠ 0)
    (c : Fin n → Fin 3) (hj : jacobianDet3 shiftDerivation t ≠ 0) :
    jacobianDet3 shiftDerivation (fun l => unitTriple2 (t l) (c l)) ≠ 0 := by
  have h : jacobianDet3 shiftDerivation (fun l => unitTriple2 (t l) (c l)) =
      (∏ l, (![1, 1, -((t l)⁻¹ ^ 2)] : Fin 3 → K) (c l)) * jacobianDet3 shiftDerivation t := by
    unfold jacobianDet3
    rw [← Matrix.det_mul_column]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact derivation_unitTriple (shiftDerivation j) (t i) (c i)
  rw [h]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => ?_) hj
  have hl := ht l
  generalize c l = d
  fin_cases d <;> simp [hl]

def chartAndUnitTripleCoords {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K}
    (A : Fin J → JacobianChart y n) (t : Fin n → K) : (Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3) → K
  | .inl p => if p.2.2 then 1 + (A p.1).x (.inl p.2.1) else (A p.1).x (.inl p.2.1)
  | .inr p => unitTriple2 (t p.1) p.2

theorem exists_indexed_unit_coords_integral_ratio {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : PluriFormEvaluation) (hS : ChartDifferentialExpansion) (hR : DivisorialRegularity)
    (hF : LocalFormGenerator) {n m J : ℕ} (hn : HasTrdeg2 k K n)
    (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (hTrBasis4 : IsTranscendenceBasis ℚ t)
    (f : Fin (n + 1) → K) (hf : BigDivisorial2 k m t f) (y : Fin 0 → K)
    (A : Fin J → JacobianChart y n) (hA : CoversValuations A) (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) :
    ∃ I : Fin n → (Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3), jacobianDet3 shiftDerivation (chartAndUnitTripleCoords A t ∘ I) ≠ 0 ∧
      (∀ l, O.valuation (chartAndUnitTripleCoords A t (I l)) = 1) ∧
      ∀ i, f i * jacobianDet3 shiftDerivation t ^ m / (jacobianDet3 shiftDerivation (chartAndUnitTripleCoords A t ∘ I) / ∏ l, chartAndUnitTripleCoords A t (I l)) ^ m ∈ O := by
  classical
  have hk := algebra_map_mem_valuation_subring (k := k) O hO
  have hgy : ∀ c ∈ gen y, c ∈ O := by
    intro c hc
    have hy : gen y = ⊥ := by
      rw [gen, Set.range_eq_empty, IntermediateField.adjoin_empty]
    rw [hy, IntermediateField.mem_bot] at hc
    obtain ⟨q, rfl⟩ := hc
    simpa [eq_ratCast] using hO q
  obtain ⟨j, hj⟩ := hA O hgy
  have hfNe17 := hf.1.1
  have hDerivTNeZero : jacobianDet3 shiftDerivation t ≠ 0 := jacobian_ne_zero_of_transcendence_basis shiftDerivation t hTrBasis4
  have hNonzero : ∀ z : K, O.valuation z = 1 → z ≠ 0 := fun z hz h => by
    rw [h, map_zero] at hz; exact zero_ne_one hz
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hc : ∀ l, ∃ c, O.valuation (unitTriple2 (t l) c) = 1 := fun l =>
      exists_unitTriple_valuation_one O (t l)
    choose c hc using hc
    refine ⟨fun l => .inr (l, c l), ?_, fun l => hc l, fun i => ?_⟩
    · exact jacobian_unitTriple_ne_zero shiftDerivation t (fun l => hTrBasis4.1.ne_zero l) c hDerivTNeZero
    · simp only [pow_zero, div_one, mul_one]
      obtain ⟨h, hhSpec2, he⟩ := exists_integral_chart_rescaling hS hR hF hn y (A j) t f hf O hk hj i
      have hW : (PiTensorProduct.tprod K fun _ : Fin 0 => wedgeD2 k n t : PluriForm2 k K n 0) =
          PiTensorProduct.tprod K fun _ : Fin 0 => wedgeD2 k n fun l => (A j).x (.inl l) :=
        congrArg _ (Subsingleton.elim _ _)
      rw [← hW] at he
      have hTprodNe : (PiTensorProduct.tprod K fun _ : Fin 0 => wedgeD2 k n t : PluriForm2 k K n 0) ≠ 0 :=
        fun h0 => hfNe17 (by simp only [h0, smul_zero])
      have hfi : f i = h := by
        rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at he
        exact sub_eq_zero.1 (he.resolve_right hTprodNe)
      rw [hfi]; exact hhSpec2
  · set u : Fin n → K := fun l => (A j).x (.inl l) with hu
    set c : Fin n → Bool := fun l => decide (O.valuation (u l) ≠ 1) with hc
    have hcu : ∀ l, O.valuation (if c l then 1 + u l else u l) = 1 := by
      intro l
      by_cases h1 : O.valuation (u l) = 1
      · simp [hc, h1]
      · simpa [hc, h1] using (valuation_eq_one_or_one_add O (hj (.inl l))).resolve_left h1
    have hframe : chartAndUnitTripleCoords A t ∘ (fun l => .inl (j, l, c l)) = fun l => if c l then 1 + u l else u l := by
      funext l; simp [chartAndUnitTripleCoords, hu]
    obtain ⟨h0, -, he0⟩ := exists_integral_chart_rescaling hS hR hF hn y (A j) t f hf O hk hj 0
    have hDerivUNeZero : jacobianDet3 shiftDerivation u ≠ 0 := jacobian_ne_zero_of_form_ne_zero hE hm shiftDerivation (by rw [← he0]; exact hfNe17)
    refine ⟨fun l => .inl (j, l, c l), ?_, fun l => ?_, fun i => ?_⟩
    · rw [hframe, jacobian_shift_one_invariant]; exact hDerivUNeZero
    · have := congrFun hframe l
      simp only [Function.comp_apply] at this
      rw [this]; exact hcu l
    · obtain ⟨h, hhSpec2, he⟩ := exists_integral_chart_rescaling hS hR hF hn y (A j) t f hf O hk hj i
      have key : f i * jacobianDet3 shiftDerivation t ^ m = h * jacobianDet3 shiftDerivation u ^ m := jacobian_pow_eq_of_form_eq hE shiftDerivation he
      have hz : ∀ l, chartAndUnitTripleCoords A t (.inl (j, l, c l)) = if c l then 1 + u l else u l := fun l =>
        congrFun hframe l
      have hProdNeZero : ∏ l, chartAndUnitTripleCoords A t (.inl (j, l, c l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun l _ => by rw [hz]; exact hNonzero _ (hcu l)
      have heq : f i * jacobianDet3 shiftDerivation t ^ m / (jacobianDet3 shiftDerivation (chartAndUnitTripleCoords A t ∘ fun l => .inl (j, l, c l)) /
          ∏ l, chartAndUnitTripleCoords A t (.inl (j, l, c l))) ^ m = h * (∏ l, chartAndUnitTripleCoords A t (.inl (j, l, c l))) ^ m := by
        rw [hframe, jacobian_shift_one_invariant, key, div_pow, div_div_eq_mul_div, mul_right_comm,
          mul_div_cancel_right₀ _ (pow_ne_zero _ hDerivUNeZero)]
      rw [heq]
      refine mul_mem hhSpec2 (pow_mem (prod_mem fun l _ => ?_) _)
      rw [hz]
      split_ifs
      · exact add_mem (one_mem _) (hj (.inl l))
      · exact hj (.inl l)

theorem algebraicIndependent_ratios_of_big_divisorial {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] {n m : ℕ} {t : Fin n → K} {f : Fin (n + 1) → K} (hf : BigDivisorial2 k m t f)
    {c : K} (hc : c ≠ 0) : AlgebraicIndependent ℚ fun i : Fin n => f i.succ * c / (f 0 * c) := by
  obtain ⟨⟨hfNe17, gg, hgi, hgr⟩, -⟩ := hf
  have hTprodNe : (PiTensorProduct.tprod K fun _ : Fin m => wedgeD2 k n t : PluriForm2 k K n m) ≠ 0 :=
    fun h0 => hfNe17 (by simp only [h0, smul_zero])
  have hfZeroNeZero : f 0 ≠ 0 := fun h0 => hfNe17 (by simp only [h0, zero_smul])
  have hfSuccEq : ∀ i, f i.succ = gg i * f 0 := by
    intro i
    have h := hgr i
    simp only [smul_smul] at h
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_right hTprodNe)
  have hRatioEq : (fun i : Fin n => f i.succ * c / (f 0 * c)) = gg := by
    funext i; rw [hfSuccEq]; field_simp
  rw [hRatioEq]
  exact hgi.restrictScalars (algebraMap ℚ k).injective

theorem exceptional_congr {e : ℕ} {σ F : Type} [CommRing F] {t t' : σ → F}
    (h : ∀ l, t l = t' l) (hE : Exceptional2 e t) : Exceptional2 e t' := by
  obtain ⟨H, h0, hb, hWitness⟩ := hE
  exact ⟨H, h0, hb, funext h ▸ hWitness⟩

theorem ne_zero_of_valuation_eq_one2 {K : Type} [Field K] (O : ValuationSubring K) {z : K}
    (h : O.valuation z = 1) : z ≠ 0 := fun h0 => by
  rw [h0, map_zero] at h; exact zero_ne_one h

def candidateCoords {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K}
    (A : Fin J → JacobianChart y n) (t : Fin n → K) :
    Fin (Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3))) → K :=
  fun j => chartAndUnitTripleCoords A t ((Fintype.equivFin _).symm j)

theorem exists_unit_coords_integral_ratio {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : PluriFormEvaluation) (hS : ChartDifferentialExpansion) (hR : DivisorialRegularity)
    (hF : LocalFormGenerator) {n m J : ℕ} (hn : HasTrdeg2 k K n)
    (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (hTrBasis4 : IsTranscendenceBasis ℚ t)
    (f : Fin (n + 1) → K) (hf : BigDivisorial2 k m t f) (y : Fin 0 → K)
    (A : Fin J → JacobianChart y n) (hA : CoversValuations A) (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) :
    ∃ I : Fin n → Fin (Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3))),
      jacobianDet3 shiftDerivation (fun l => candidateCoords A t (I l)) / ∏ l, candidateCoords A t (I l) ≠ 0 ∧
      (∀ l, O.valuation (candidateCoords A t (I l)) = 1) ∧
      ∀ i, f i * jacobianDet3 shiftDerivation t ^ m /
        (jacobianDet3 shiftDerivation (fun l => candidateCoords A t (I l)) / ∏ l, candidateCoords A t (I l)) ^ m ∈ O := by
  obtain ⟨I, hIProp, hIAux, hIm⟩ := exists_indexed_unit_coords_integral_ratio hE hS hR hF hn shiftDerivation t hTrBasis4 f hf y A hA O hO
  have hc : (fun l => candidateCoords A t (Fintype.equivFin _ (I l))) = fun l => chartAndUnitTripleCoords A t (I l) := by
    funext l; simp [candidateCoords]
  have hNonzero : ∀ l, chartAndUnitTripleCoords A t (I l) ≠ 0 := fun l => ne_zero_of_valuation_eq_one2 O (hIAux l)
  refine ⟨fun l => Fintype.equivFin _ (I l), ?_, fun l => ?_, fun i => ?_⟩
  · rw [hc]
    exact div_ne_zero hIProp (Finset.prod_ne_zero_iff.2 fun l _ => hNonzero l)
  · have := congrFun hc l
    rw [this]; exact hIAux l
  · rw [hc]; exact hIm i

theorem gaussian_witness_of_chart_cover {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : PluriFormEvaluation) (hS : ChartDifferentialExpansion) (hR : DivisorialRegularity)
    (hF : LocalFormGenerator) {ι : Type} [Fintype ι] (w : ι → K) (hw : gen w = ⊤) {n m J : ℕ}
    (hn : HasTrdeg2 k K n) (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K)
    (hTrBasis4 : IsTranscendenceBasis ℚ t) (f : Fin (n + 1) → K) (hf : BigDivisorial2 k m t f)
    (y : Fin 0 → K) (A : Fin J → JacobianChart y n) (hA : CoversValuations A) :
    EffectiveHeights.IsGaussianWitness (chartPairOfGenerators w hw shiftDerivation) m 0 (candidateCoords A t : _ → K)
      (fun i => f i * jacobianDet3 shiftDerivation t ^ m) := by
  intro O b' hO _
  obtain ⟨I, h1, h2, h3⟩ := exists_unit_coords_integral_ratio hE hS hR hF hn shiftDerivation t hTrBasis4 f hf y A hA O hO
  refine ⟨I, ?_, fun i => ?_, fun _ l => h2 l⟩
  · rw [log_jacobian_eq_det_div_prod2]; exact h1
  · rw [log_jacobian_eq_det_div_prod2, pow_zero, one_mul]; exact h3 i

theorem mul_pow_div_jacobian_pow {K : Type} [Field K] {m : ℕ} {a J p : K} (hIndexJ : J ≠ 0) : a * J ^ m / (J / p) ^ m = a * p ^ m := by
  rw [div_pow, div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hIndexJ)]

theorem card_candidates_le_growth {G : ℕ → ℕ} (hG : Good G) {J n c : ℕ} (hIndexJ : J ≤ c)
    (hn : 2 * n + 3 ≤ c) :
    Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)) ≤ G (G c) := by
  have h1 := mul_le_growth3 hG (a := J) (b := n * 2) (c := c) hIndexJ (by omega)
  have h3 := mul_le_growth3 hG (a := n) (b := 3) (c := c) (by omega) (by omega)
  have h4 := add_le_growth2 hG (a := J * (n * 2)) (b := n * 3) (c := G c) h1 h3
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

theorem add_two_le_growth2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)


end ArithmeticCore.V.SchemeSetting2.ChartHeightSupport
