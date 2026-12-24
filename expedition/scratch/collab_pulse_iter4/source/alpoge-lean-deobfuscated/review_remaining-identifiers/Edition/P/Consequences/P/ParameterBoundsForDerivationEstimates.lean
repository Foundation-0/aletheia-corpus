/- Reading edition
Collects size bounds for integer-polynomial quotient representations, height and value
basics, iterated growth function inequalities, and degree compatibility of powers,
derivatives and basis elements used in later parameter estimates.
-/

module
public import P.Consequences.L.LocalRestrictionAndPointHeightInputs
public import P.Consequences.L.LocalBoundsPipelineStatements
import P.Arithmetic.N.NormalizedEvaluationDerivatives

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.QuotientSizeBounds
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds ArithmeticResults.Curves2 Finset

def quotSizeBound (I : ℕ) : ℕ := (I + 10) ^ 10

theorem bounded_polynomial_closure_properties (hB : PolynomialBoundProperties) {σ τ : Type} :
    (∀ {g g' : ℕ} {p : MvPolynomial σ ℤ}, g ≤ g' → Bounded2 g p → Bounded2 g' p) ∧
    (∀ {g : ℕ}, Bounded2 g (0 : MvPolynomial σ ℤ)) ∧ (∀ i : σ, Bounded2 1 (MvPolynomial.X i : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ}, 1 ≤ g → Bounded2 g (1 : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, Bounded2 g p → Bounded2 g (-p)) ∧
    (∀ {g : ℕ} {p q : MvPolynomial σ ℤ}, Bounded2 g p → Bounded2 g q → Bounded2 (g + 1) (p + q)) ∧
    (∀ {g g' : ℕ} {p q : MvPolynomial σ ℤ}, Bounded2 g p → Bounded2 g' q → Bounded2 (g + g') (p * q)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, Bounded2 g p → ∀ f : σ → τ, Bounded2 g (MvPolynomial.rename f p)) := by
  refine ⟨fun hg h => (hB σ τ _ _ _ 0).1 hg h, (hB σ τ _ 0 0 0).2.1, (hB σ τ 0 0 0 0).2.2.1,
    fun hg => ?_, fun h => (hB σ τ _ 0 _ 0).2.2.2.2.1 h, fun hp hq => (hB σ τ _ 0 _ _).2.2.2.2.2.1 hp hq,
    fun hp hq => (hB σ τ _ _ _ _).2.2.2.2.2.2.1 hp hq, fun h f => (hB σ τ _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 h f⟩
  rw [← MvPolynomial.C_1]
  exact (hB σ τ _ 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow.trans (Nat.pow_le_pow_right (by norm_num) (Nat.zero_le _)))

theorem quot_of_size_of_eval {τ L : Type} [CommRing L] {g : ℕ} (w : τ → L) {u : L}
    (a b : MvPolynomial τ ℤ) (ha : Bounded2 g a) (hb : Bounded2 g b) (hEvalNe59 : MvPolynomial.aeval w b ≠ 0)
    (hab : MvPolynomial.aeval w b * u = MvPolynomial.aeval w a) : QuotOfSize2 g w u :=
  ⟨a, b, ha, hb, hEvalNe59, hab⟩

theorem quot_of_size_of_reindex (hB : PolynomialBoundProperties) {τ τ' L : Type} [CommRing L] {g : ℕ} (w : τ → L)
    (w' : τ' → L) (f : τ' → τ) (hf : ∀ p, w' p = w (f p)) {u : L} (h : QuotOfSize2 g w' u) : QuotOfSize2 g w u := by
  obtain ⟨a, b, ha, hb, hEvalNe59, hab⟩ := h
  have hw : w ∘ f = w' := funext fun p => (hf p).symm
  refine ⟨MvPolynomial.rename f a, MvPolynomial.rename f b, (bounded_polynomial_closure_properties hB (τ := τ)).2.2.2.2.2.2.2 ha f,
    (bounded_polynomial_closure_properties hB (τ := τ)).2.2.2.2.2.2.2 hb f, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename, hw]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, hw]

theorem quot_of_size_mono (hB : PolynomialBoundProperties) {τ L : Type} [CommRing L] {g g' : ℕ} (hg : g ≤ g') (w : τ → L)
    {u : L} (h : QuotOfSize2 g w u) : QuotOfSize2 g' w u := by
  obtain ⟨a, b, ha, hb, hEvalNe59, hab⟩ := h
  exact ⟨a, b, (bounded_polynomial_closure_properties hB (τ := τ)).1 hg ha, (bounded_polynomial_closure_properties hB (τ := τ)).1 hg hb, hEvalNe59, hab⟩

theorem quot_of_size_basic (hB : PolynomialBoundProperties) {τ L : Type} [CommRing L] [Nontrivial L] (w : τ → L)
    (p p' : τ) : QuotOfSize2 2 w (w p) ∧ QuotOfSize2 2 w (w p - w p') ∧ QuotOfSize2 2 w 1 := by
  obtain ⟨hmono, -, hX, h1, hneg, hAddRelation, -, -⟩ := bounded_polynomial_closure_properties hB (σ := τ) (τ := τ)
  have h12 : Bounded2 2 (1 : MvPolynomial τ ℤ) := h1 (by norm_num)
  have hEvalNe59 : MvPolynomial.aeval w (1 : MvPolynomial τ ℤ) ≠ 0 := by simp
  refine ⟨⟨MvPolynomial.X p, 1, hmono (by norm_num) (hX p), h12, hEvalNe59, by simp⟩,
    ⟨MvPolynomial.X p + -MvPolynomial.X p', 1, hAddRelation (hX p) (hneg (hX p')), h12, hEvalNe59, ?_⟩,
    ⟨1, 1, h12, h12, hEvalNe59, by simp⟩⟩
  simp [sub_eq_add_neg]

theorem residue_ratio_quot_of_size (hB : PolynomialBoundProperties) {k K : Type} [Field k] [Field K] [Algebra k K]
    {𝓑 : IntegralBasisData k K} {M : Type} [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M) (o : M)
    (a₀ a₁ : 𝓑.Index2) {n : ℕ} (Φ : Fin n → K) (varIndex2 columnIndex : 𝓑.Index2 → Fin n) (hs : ∀ b, Φ (varIndex2 b) = 𝓑.s b)
    (hd : ∀ b, Φ (columnIndex b) = 𝓑.D (𝓑.s b)) (ho : o ∉ Set.range j)
    (hDetNe63 : (Matrix.of fun b c => coordinateValue P (.inr (j c)) b).det ≠ 0)
    (hNormEvalNe : ∀ a, ∀ i ∉ Set.range j, normalizedEvaluation P j a i ≠ 0) :
    QuotOfSize2 (quotSizeBound (Fintype.card 𝓑.Index2)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
        (Matrix.of fun b c => coordinateValue P (.inr (j c)) b).det ∧
      (∀ a, ∀ i ∉ Set.range j, QuotOfSize2 (quotSizeBound (Fintype.card 𝓑.Index2))
        (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) (normalizedEvaluation P j a i)) ∧
      ∀ i ∉ insert o (Set.range j),
        QuotOfSize2 (quotSizeBound (Fintype.card 𝓑.Index2)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (relativeEvalRatio P j o a₀ a₁ i) ∧
        QuotOfSize2 (quotSizeBound (Fintype.card 𝓑.Index2)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (P.pd (.inr i) (relativeEvalRatio P j o a₀ a₁ i)) ∧
        QuotOfSize2 (quotSizeBound (Fintype.card 𝓑.Index2)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (normalizedFactor2 P j o a₀ a₁ i) := by
  classical
  set w : M × Fin n → P.L := fun p => P.x (.inr p.1) (Φ p.2) with hw
  obtain ⟨hmono, hBounded38, hX, h1, hneg, hAddRelation, hmul, -⟩ := bounded_polynomial_closure_properties hB (σ := M × Fin n) (τ := M × Fin n)
  set I := Fintype.card 𝓑.Index2 with hI
  let MX : Matrix 𝓑.Index2 𝓑.Index2 (MvPolynomial (M × Fin n) ℤ) :=
    Matrix.of fun b c => MvPolynomial.X (j c, varIndex2 b)
  set evalMatrix : Matrix 𝓑.Index2 𝓑.Index2 P.L := Matrix.of fun b c => coordinateValue P (.inr (j c)) b with hMove
  let f : MvPolynomial (M × Fin n) ℤ →+* P.L := (MvPolynomial.aeval w).toRingHom
  have hfe : ∀ q, MvPolynomial.aeval w q = f q := fun q => rfl
  have hfX : ∀ p, f (MvPolynomial.X p) = w p := fun p => by simp [f]
  have hf : f.mapMatrix MX = evalMatrix := by
    ext b c
    simp [MX, evalMatrix, hfX, hw, hs, coordinateValue]
  have hDetMap : f MX.det = evalMatrix.det := by rw [RingHom.map_det, hf]
  have hMapAdjugate : ∀ a b, f (MX.adjugate a b) = evalMatrix.adjugate a b := fun a b => by
    rw [← hf, ← RingHom.map_adjugate]
    rfl
  set D := evalMatrix.det with hD
  have hDUnit : IsUnit D := isUnit_iff_ne_zero.2 hDetNe63
  have hdc : ∀ a b, D * inverseEvaluationEntry P j a b = evalMatrix.adjugate a b := by
    intro a b
    change D * evalMatrix⁻¹ a b = _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Ring.mul_inverse_cancel _ hDUnit, one_mul]
  let num : 𝓑.Index2 → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, varIndex2 b)
  let derivNumerator : 𝓑.Index2 → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, columnIndex b)
  have hnum : ∀ a i, f (num a i) = D * normalizedEvaluation P j a i := by
    intro a i
    simp only [num, map_sum, map_mul, hMapAdjugate, hfX, normalizedEvaluation, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hs, coordinateValue]
  have hMapDerivNumerator : ∀ a, ∀ i ∉ Set.range j, f (derivNumerator a i) = D * P.pd (.inr i) (normalizedEvaluation P j a i) := by
    intro a i hi
    rw [ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.EvaluationDerivatives.pd_normalized_evaluation P j hi]
    simp only [derivNumerator, map_sum, map_mul, hMapAdjugate, hfX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hd]
  set A := I * (1 + I) with hA
  have hentry : ∀ b c, Bounded2 1 (MX b c) := fun b c => hX _
  have hDetBounded : Bounded2 A MX.det := by
    have := (hB (M × Fin n) 𝓑.Index2 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 MX hentry
    simpa [hA, hI, add_comm] using this
  have hAdjBounded : ∀ a b, Bounded2 A (MX.adjugate a b) := by
    intro a b
    rw [Matrix.adjugate_apply]
    have hRowBounded : ∀ r c, Bounded2 1 ((MX.updateRow b (Pi.single a 1)) r c) := by
      intro r c
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact h1 le_rfl
        · exact hBounded38
      · exact hentry r c
    have := (hB (M × Fin n) 𝓑.Index2 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hRowBounded
    simpa [hA, hI, add_comm] using this
  set B := A + 1 + I with hBDef
  have hSumBounded : ∀ (t : 𝓑.Index2 → MvPolynomial (M × Fin n) ℤ), (∀ b, Bounded2 (A + 1) (t b)) →
      Bounded2 B (∑ b, t b) := by
    intro t ht
    have := ((hB (M × Fin n) 𝓑.Index2 (A + 1) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ t
      fun b _ => ht b).1
    simpa [hBDef, hI] using this
  have hNumBounded : ∀ a i, Bounded2 B (num a i) := fun a i => hSumBounded _ fun b => hmul (hAdjBounded a b) (hX _)
  have hDerivNumBounded : ∀ a i, Bounded2 B (derivNumerator a i) := fun a i => hSumBounded _ fun b => hmul (hAdjBounded a b) (hX _)
  have hDetBoundedMono : Bounded2 B MX.det := hmono (by omega) hDetBounded
  have hQ : 4 * B + 1 ≤ quotSizeBound I := by
    have h3 : 4 * B + 1 ≤ (I + 10) ^ 3 := by
      simp only [hBDef, hA]
      ring_nf
      nlinarith [Nat.zero_le I]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hDegTransfer : ∀ {g : ℕ} {q : MvPolynomial (M × Fin n) ℤ}, g ≤ 4 * B + 1 → Bounded2 g q →
      Bounded2 (quotSizeBound I) q := fun hg hq => hmono (hg.trans hQ) hq
  have hNumNe : ∀ a, ∀ i ∉ Set.range j, f (num a i) ≠ 0 := fun a i hi => by
    rw [hnum]; exact mul_ne_zero hDetNe63 (hNormEvalNe a i hi)
  refine ⟨quot_of_size_of_eval w MX.det 1 (hDegTransfer (by omega) hDetBoundedMono) (hDegTransfer (g := 1) (by omega) (h1 le_rfl))
      (by simp) (by simp only [hfe]; rw [hDetMap, map_one, one_mul]), fun a i hi => ?_, fun i hi => ?_⟩
  · exact quot_of_size_of_eval w (num a i) MX.det (hDegTransfer (by omega) (hNumBounded a i)) (hDegTransfer (by omega) hDetBoundedMono)
      (by rw [hfe, hDetMap]; exact hDetNe63) (by simp only [hfe]; rw [hDetMap, hnum])
  have hij : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
  have hoNe : o ≠ i := fun h => hi (h ▸ Set.mem_insert _ _)
  have hWeightLeftI := hNormEvalNe a₀ i hij
  have hWeightRightI := hNormEvalNe a₁ i hij
  have hWeightLeftO := hNormEvalNe a₀ o ho
  have hWeightRightO := hNormEvalNe a₁ o ho
  have hWronsk := ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.EvaluationDerivatives.residue_ratio_eq_derivative_quotient P j a₀ a₁ hij hoNe hWeightLeftI hWeightLeftO hWeightRightO
  have hPdIdentity : P.pd (.inr i) (relativeEvalRatio P j o a₀ a₁ i) = normalizedFactor2 P j o a₀ a₁ i * normalizedEvaluation P j a₀ i := by
    unfold ArithmeticResults.Curves2.normalizedFactor2
    rw [div_mul_cancel₀ _ hWeightLeftI]
  set W := num a₀ i * derivNumerator a₁ i + -(num a₁ i * derivNumerator a₀ i) with hW
  have hWBounded : Bounded2 (B + B + 1) W := hAddRelation (hmul (hNumBounded _ _) (hDerivNumBounded _ _)) (hneg (hmul (hNumBounded _ _) (hDerivNumBounded _ _)))
  have hWEval : f W = D ^ 2 * (normalizedEvaluation P j a₀ i * P.pd (.inr i) (normalizedEvaluation P j a₁ i) -
      normalizedEvaluation P j a₁ i * P.pd (.inr i) (normalizedEvaluation P j a₀ i)) := by
    rw [hW, map_add, map_neg, map_mul, map_mul, hnum, hnum, hMapDerivNumerator _ _ hij, hMapDerivNumerator _ _ hij]
    ring
  have hLeftI := hNumNe a₀ i hij
  have hRightO := hNumNe a₁ o ho
  have hRightI := hNumNe a₁ i hij
  refine ⟨?_, ?_, ?_⟩
  · refine quot_of_size_of_eval w (num a₁ i * num a₀ o) (num a₁ o * num a₀ i)
      (hDegTransfer (by omega) (hmul (hNumBounded _ _) (hNumBounded _ _))) (hDegTransfer (by omega) (hmul (hNumBounded _ _) (hNumBounded _ _)))
      (by rw [hfe, map_mul]; exact mul_ne_zero hRightO hLeftI) ?_
    simp only [hfe, map_mul, hnum]
    unfold relativeEvalRatio
    field_simp
  · refine quot_of_size_of_eval w (num a₀ o * W) (num a₁ o * (num a₀ i * num a₀ i))
      (hDegTransfer (by omega) (hmul (hNumBounded _ _) hWBounded))
      (hDegTransfer (by omega) (hmul (hNumBounded _ _) (hmul (hNumBounded _ _) (hNumBounded _ _))))
      (by rw [hfe, map_mul, map_mul]; exact mul_ne_zero hRightO (mul_ne_zero hLeftI hLeftI)) ?_
    simp only [hfe, map_mul, hnum, hWEval]
    rw [hPdIdentity, hWronsk]
    field_simp
  · refine quot_of_size_of_eval w (num a₀ o * W * MX.det) (num a₁ o * (num a₀ i * num a₀ i * num a₀ i))
      (hDegTransfer (by omega) (hmul (hmul (hNumBounded _ _) hWBounded) hDetBoundedMono))
      (hDegTransfer (by omega) (hmul (hNumBounded _ _) (hmul (hmul (hNumBounded _ _) (hNumBounded _ _)) (hNumBounded _ _))))
      (by rw [hfe, map_mul, map_mul, map_mul]; exact mul_ne_zero hRightO (mul_ne_zero (mul_ne_zero hLeftI hLeftI) hLeftI)) ?_
    simp only [hfe, map_mul, hnum, hWEval, hDetMap]
    rw [hWronsk]
    field_simp


theorem ht_nonneg5 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem ht_zero2 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  change Height.logHeight₁ (0 : F) / _ = 0
  rw [Height.logHeight₁_zero, zero_div]

theorem ht_one4 {F : Type} [Field F] [NumberField F] : ht (1 : F) = 0 := by
  change Height.logHeight₁ (1 : F) / _ = 0
  rw [Height.logHeight₁_one, zero_div]

theorem height_nonneg5 {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ height2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg5 _

theorem value_zero3 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : points2 F K) : residueValue O (0 : K) = 0 := by
  have h0 : (0 : K) ∈ O.1 := O.1.zero_mem
  unfold residueValue
  split_ifs
  have hspec := (O.2.2 0 h0).choose_spec
  set c := (O.2.2 0 h0).choose
  by_contra hNonzero
  rw [zero_sub, Valuation.map_neg] at hspec
  have h1 : O.1.valuation (algebraMap F K c⁻¹) ≤ 1 := (O.1.valuation_le_one_iff _).2 (O.2.1 c⁻¹)
  have hValInv : O.1.valuation (algebraMap F K c) * O.1.valuation (algebraMap F K c⁻¹) = 1 := by
    rw [← Valuation.map_mul, ← map_mul, mul_inv_cancel₀ hNonzero, map_one, Valuation.map_one]
  have := mul_le_of_le_one_right' (a := O.1.valuation (algebraMap F K c)) h1
  rw [hValInv] at this
  exact absurd (lt_of_le_of_lt this hspec) (lt_irrefl _)

theorem iterate_growth_bounds (hbl : GrowthClosureProperties) {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (g k : ℕ) :
    (∀ i ≤ 105, ∀ b ≤ g + k, G^[i] b ≤ G^[110] (g + k)) ∧ (∀ i ≤ 105, ∀ b ≤ g, G^[i] b ≤ G^[110] g) ∧
      G^[110] g ≤ G^[110] (g + k) ∧ g + k + 1 ≤ G^[110] g + k ∧ g + k + 1 ≤ G^[110] (g + k) ∧
      10 ^ 6 * 2 ^ g ≤ G^[110] g ∧ 1000 * G^[110] (g + k) ^ 10 ≤ G' (g + k) ∧ 1000 * G^[110] g ^ 10 ≤ G' g := by
  obtain ⟨hGJ, hJ'⟩ := hIndexJ
  obtain ⟨hlt, -, -, hmono, hClosed33, hGrowth, -, -, hIterMono, -, -⟩ := hbl G hGJ
  have hGLeIter : ∀ b, G b ≤ G^[110] b := fun b => by
    simpa using hmono 1 110 b b (by norm_num) le_rfl
  have key : ∀ b, 1000 * G^[110] b ^ 10 ≤ G' b := fun b => by
    set T := G^[110] b with hT
    have h2 : T * T ≤ G^[111] b := (hClosed33 110 b _ _ le_rfl le_rfl).2.1
    have h4 : T * T * (T * T) ≤ G^[112] b := (hClosed33 111 b _ _ h2 h2).2.1
    have h2' : T * T ≤ G^[112] b := h2.trans (hmono 111 112 b b (by norm_num) le_rfl)
    have hTEightLe : T * T * (T * T) * (T * T * (T * T)) ≤ G^[113] b := (hClosed33 112 b _ _ h4 h4).2.1
    have hTSqLe : T * T ≤ G^[113] b := h2'.trans (hmono 112 113 b b (by norm_num) le_rfl)
    have hTTenLe : T * T * (T * T) * (T * T * (T * T)) * (T * T) ≤ G^[114] b :=
      (hClosed33 113 b _ _ hTEightLe hTSqLe).2.1
    have hk : 1000 ≤ G^[114] b :=
      le_trans (by norm_num) ((hGrowth b).trans (hmono 3 114 b b (by norm_num) le_rfl))
    have h5 : 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) ≤ G^[115] b :=
      (hClosed33 114 b _ _ hk hTTenLe).2.1
    have hIterLe25 : G^[115] b ≤ G^[99 ^ 2] b := hmono 115 (99 ^ 2) b b (by norm_num) le_rfl
    have h7 : jump2 G b ≤ G' b := by simpa using hJ' b
    calc 1000 * T ^ 10 = 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) := by ring
      _ ≤ G' b := h5.trans (hIterLe25.trans ((hIterMono 2 (by norm_num) b).trans h7))
  refine ⟨fun i hi b hb => hmono i 110 b (g + k) (by omega) hb,
    fun i hi b hb => hmono i 110 b g (by omega) hb,
    hmono 110 110 g (g + k) le_rfl (by omega), ?_, ?_, ?_, key _, key _⟩
  · have := (hlt g).trans_le (hGLeIter g)
    omega
  · have := (hlt (g + k)).trans_le (hGLeIter (g + k))
    omega
  · have h2g : 2 ^ g ≤ G^[1] g := (hClosed33 0 g g g le_rfl le_rfl).2.2.2.1
    have hTwoPowG : 2 ^ g ≤ G^[3] g := h2g.trans (hmono 1 3 g g (by norm_num) le_rfl)
    have hIterLe25 : 10 ^ 6 ≤ G^[3] g := le_trans (by norm_num) (hGrowth g)
    exact ((hClosed33 3 g _ _ hIterLe25 hTwoPowG).2.1).trans (hmono 4 110 g g (by norm_num) le_rfl)

theorem degree_compatible_mono {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : DegreeCompatible F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBAux, hAH, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBAux.trans hg,
    fun i j => (hAH i j).trans hH,
    fun j => (hBc j).trans hH, he⟩

theorem derivative_compatible_and_value_bound {G : ℕ → ℕ} (hrep : FunctionArithmeticAndValueBounds G) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {𝓑 : IntegralBasisData F K} {P₀ : F[X][X]} {y : K} {g g' : ℕ} {H₀ H' : ℝ} (hSized5 : BoundedSmoothModel 𝓑 P₀ y g H₀)
    (hg : g ≤ g') (hH : H₀ ≤ H') {f : K} (hf : DegreeCompatible F 𝓑.t y g' H' f) :
    DegreeCompatible F 𝓑.t y (G g') (G g' * (1 + H')) (𝓑.D f) ∧ ∃ B : Set (points2 F K), B.encard ≤ G g' ∧
      ∀ O ∉ B, ht (residueValue O f) ≤ G g' * (1 + H' + ht (residueValue O 𝓑.t) + ht (residueValue O y)) := by
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g' H' hSized5.model 𝓑.hTrans4
    ⟨hSized5.degree.1.trans hg, fun i => (hSized5.degree.2 i).trans hg⟩ (hSized5.height_le.trans hH)
  obtain ⟨hClosed33, hBounded38, -⟩ := hab f f hf hf
  refine ⟨hClosed33 _ (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
  by_cases hfZero18 : f = 0
  · refine ⟨∅, by simp, fun O _ => ?_⟩
    rw [hfZero18, value_zero3 O, ht_zero2]
    have hHNonneg : 0 ≤ H' := (height_nonneg5 P₀).trans (hSized5.height_le.trans hH)
    have := ht_nonneg5 (residueValue O 𝓑.t)
    have := ht_nonneg5 (residueValue O y)
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · refine ⟨_, hBounded38 hfZero18, fun O hO => ?_⟩
    simp only [Set.mem_ofPred_eq, not_or, not_lt] at hO
    exact hO.2

theorem degree_compatible_pow {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g : ℕ}
    {H₀ : ℝ} (hInitialHeightNonneg : 0 ≤ H₀) {j : ℕ} (hj : j ≤ g) : DegreeCompatible F t y g H₀ (t ^ j) := by
  refine ⟨Polynomial.C (Polynomial.X ^ j), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp,
    fun i l => ?_,
    fun l => ?_, by rw [Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    · simpa using hj
    · simp
  · rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]
      split_ifs
      · rw [ht_one4]; exact hInitialHeightNonneg
      · rw [ht_zero2]; exact hInitialHeightNonneg
    · rw [Polynomial.coeff_zero, ht_zero2]; exact hInitialHeightNonneg
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [ht_one4]; exact hInitialHeightNonneg
    · rw [ht_zero2]; exact hInitialHeightNonneg

theorem degree_compatible_coord_basis_and_deriv {G : ℕ → ℕ} (hrep : FunctionArithmeticAndValueBounds G) (hG : ∀ b, b < G b) {F K : Type} [Field F]
    [NumberField F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ : ℝ}
    (hSized5 : BoundedSmoothModel 𝓑 P₀ y g H₀) (hg : 2 ≤ g) :
    DegreeCompatible F 𝓑.t y g H₀ 𝓑.t ∧ ∀ a, DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) ∧
      DegreeCompatible F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s a)) := by
  have hInitialHeightNonneg : 0 ≤ H₀ := (height_nonneg5 P₀).trans hSized5.height_le
  have hGLe : g ≤ G g := (hG g).le
  refine ⟨by simpa using degree_compatible_pow (t := 𝓑.t) (y := y) (F := F) hInitialHeightNonneg (j := 1) (by omega),
    fun a => ?_⟩
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g H₀ hSized5.model 𝓑.hTrans4 hSized5.degree hSized5.height_le
  have hj : (a.2 : ℕ) ≤ g := by
    have h1 := a.2.isLt
    have h2 := hSized5.hSuccDegreeLePow a.1
    omega
  have hs : DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) :=
    (hab _ _ (degree_compatible_pow hInitialHeightNonneg hj) (hSized5.basis a.1).2).1 _ (Or.inr (Or.inl rfl))
  refine ⟨hs, ?_⟩
  have hOneLeG : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hG g; omega)
  have hHZeroLe : H₀ ≤ G g * (1 + H₀) := by nlinarith
  obtain ⟨-, hab'⟩ := hrep F K P₀ 𝓑.t y 𝓑.D (G g) (G g * (1 + H₀)) hSized5.model 𝓑.hTrans4
    ⟨hSized5.degree.1.trans hGLe, fun i => (hSized5.degree.2 i).trans hGLe⟩ (hSized5.height_le.trans hHZeroLe)
  exact (hab' _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))

open Height in
theorem ht_add_le3 {E : Type} [Field E] [NumberField E] (x y : E) :
    ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hWeightEq2 : ((totalWeight E : ℕ) : ℝ) = finrank ℚ E := by
    exact_mod_cast totalWeight_eq_finrank E
  have h := logHeight₁_add_le x y
  rw [hWeightEq2] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

theorem ht_nat_cast_le12 {E : Type} [Field E] [NumberField E] (c : ℕ) : ht (c : E) ≤ c := by
  induction c with
  | zero => rw [Nat.cast_zero, ht_zero2, Nat.cast_zero]
  | succ c ih =>
    have h := ht_add_le3 (c : E) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [ht_one4] at h
    push_cast
    linarith

theorem nested_affine_bound {X Y T H₀ H : ℝ} (hX : 0 ≤ X) (hXLeT4 : X ≤ T) (hY : 0 ≤ Y) (hYLeT : Y ≤ T)
    (hInitialHeightNonneg : 0 ≤ H₀) (hHLe16 : H₀ ≤ H) : X * (1 + Y * (1 + H₀)) ≤ T * (1 + T * (1 + H)) := by
  have h1 : Y * (1 + H₀) ≤ T * (1 + H) := mul_le_mul hYLeT (by linarith) (by linarith) (hY.trans hYLeT)
  have h2 : 0 ≤ Y * (1 + H₀) := mul_nonneg hY (by linarith)
  exact mul_le_mul hXLeT4 (by linarith) (by linarith) (hX.trans hXLeT4)

theorem affine_bound_le_nested {X T H₀ H : ℝ} (hX : 0 ≤ X) (hXLeT4 : X ≤ T) (hT : 1 ≤ T) (hInitialHeightNonneg : 0 ≤ H₀)
    (hHLe16 : H₀ ≤ H) : X * (1 + H₀) ≤ T * (1 + T * (1 + H)) := by
  refine le_trans ?_ (nested_affine_bound hX hXLeT4 zero_le_one hT hInitialHeightNonneg hHLe16)
  nlinarith

theorem degree_compatible_of_bounds {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {a T G' : ℕ} {b H : ℝ} (h : DegreeCompatible F t y a b f) (ha : a ≤ T) (hb : b ≤ T * (1 + T * (1 + H)))
    (hT : 2 * T ^ 2 ≤ G') (hH : 0 ≤ H) : DegreeCompatible F t y G' (G' * (1 + H)) f := by
  have hTLeSq : T ≤ T ^ 2 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0]
    · exact Nat.le_self_pow (by norm_num) T
  refine degree_compatible_mono h (by omega) (hb.trans ?_)
  have h1 : (T : ℝ) ≤ (T : ℝ) ^ 2 := by exact_mod_cast hTLeSq
  have h2 : 2 * (T : ℝ) ^ 2 ≤ G' := by exact_mod_cast hT
  have h3 : 0 ≤ (T : ℝ) ^ 2 * H := by positivity
  have h4 : 2 * (T : ℝ) ^ 2 * (1 + H) ≤ G' * (1 + H) := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

end ArithmeticResults.Curves2.QuotientSizeBounds
