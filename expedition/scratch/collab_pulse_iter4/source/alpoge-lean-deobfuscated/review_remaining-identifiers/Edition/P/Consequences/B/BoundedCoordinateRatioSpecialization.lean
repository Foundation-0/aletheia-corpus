/- Reading edition
Uses adjugate formulas and polynomial bounds to construct specialization conditions
ensuring nonzero coordinates and derivative ratios and pairwise distinct coordinate
ratios.
-/

module
public import P.Consequences.L.LocalRestrictionAndPointHeightInputs

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

section Merge

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma degreeCompatible_mono {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : DegreeCompatible F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hPolyBound25, hAHeight, hBHeight, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hPolyBound25.trans hg,
    fun i j => (hAHeight i j).trans hH, fun j => (hBHeight j).trans hH, he⟩

private lemma quot_of_size_reindex_mono (hPolyBound25 : PolynomialBoundProperties) {τ τ' L : Type} [CommRing L] {w : τ' → L} (e : τ → τ')
    {g g' : ℕ} {x : L} (h : QuotOfSize2 g (w ∘ e) x) (hg : g ≤ g') : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, hEvalNe58, he⟩ := h
  have hr := fun (P : MvPolynomial τ ℤ) (hP : Bounded2 g P) =>
    (hPolyBound25 τ' τ' g g' (MvPolynomial.rename e P) 0).1 hg ((hPolyBound25 τ τ' g g' P 0).2.2.2.2.2.2.2.2.2.1 hP e)
  refine ⟨MvPolynomial.rename e a, MvPolynomial.rename e b, hr a ha, hr b hb, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]

private lemma ht_nonneg4 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma bivariate_height_nonneg (P : F[X][X]) : 0 ≤ height2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg4 _

end Merge

section Values

variable {L F : Type} [Field L] [Field F] (z : RationalPoint2 L F)

private lemma val_of_mem {x : L} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  simp [RationalPoint2.val, h]

private lemma mem_of_val_ne_zero {x : L} (h : z.val x ≠ 0) : x ∈ z.A := by
  by_contra hx
  exact h (by simp [RationalPoint2.val, hx])

private lemma val_mul_of_mem {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_of_mem z hx, val_of_mem z hy, val_of_mem z (z.A.mul_mem hx hy), ← map_mul]
  rfl

private lemma val_sub_of_mem {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [val_of_mem z hx, val_of_mem z hy, val_of_mem z (z.A.sub_mem hx hy), ← map_sub]
  rfl

private lemma val_mul_ne_zero {x y : L} (hx : z.val x ≠ 0) (hy : z.val y ≠ 0) : z.val (x * y) ≠ 0 := by
  rw [val_mul_of_mem z (mem_of_val_ne_zero z hx) (mem_of_val_ne_zero z hy)]
  exact mul_ne_zero hx hy

private lemma val_pow_ne_zero {x : L} (hx : z.val x ≠ 0) (n : ℕ) : z.val (x ^ n) ≠ 0 := by
  induction n with
  | zero =>
    rw [pow_zero, val_of_mem z z.A.one_mem]
    exact fun h => one_ne_zero ((map_one z.φ).symm.trans h)
  | succ n ih => rw [pow_succ]; exact val_mul_ne_zero z ih hx

private lemma val_inv_ne_zero (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x : L} (hx : z.val x ≠ 0) :
    z.val x⁻¹ ≠ 0 := by
  have hm := mem_of_val_ne_zero z hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx ((val_of_mem z z.A.zero_mem).trans (map_zero z.φ))
  have h := val_mul_of_mem z hm (hinv x hm hx)
  rw [mul_inv_cancel₀ hx0, val_of_mem z z.A.one_mem] at h
  intro h0
  rw [h0, mul_zero] at h
  exact one_ne_zero ((map_one z.φ).symm.trans h)

private lemma val_div_ne_zero (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x y : L} (hx : z.val x ≠ 0)
    (hy : z.val y ≠ 0) : z.val (x / y) ≠ 0 := by
  rw [div_eq_mul_inv]
  exact val_mul_ne_zero z hx (val_inv_ne_zero z hinv hy)

private lemma val_det2 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L) (h : ∀ b c, A b c ∈ z.A) :
    z.val A.det = (Matrix.of fun b c => z.val (A b c)).det := by
  let N : Matrix ι ι z.A := fun b c => ⟨_, h b c⟩
  have hN : z.A.subtype.mapMatrix N = A := by ext b c; rfl
  have hmem : A.det ∈ z.A := by rw [← hN, ← RingHom.map_det]; exact (N.det).2
  rw [val_of_mem z hmem]
  have : (⟨A.det, hmem⟩ : z.A) = N.det := by
    apply Subtype.ext
    change A.det = z.A.subtype N.det
    rw [RingHom.map_det, hN]
  rw [this, RingHom.map_det]
  congr 1
  ext b c
  simp only [Matrix.of_apply, val_of_mem z (h b c)]
  rfl

end Values

section AuxiliaryLemmas6

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K} {M : Type} [DecidableEq M]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M)

private def evaluationMatrix : Matrix 𝓑.Index2 𝓑.Index2 P.L := Matrix.of fun b c => coordinateValue P (.inr (j c)) b

private def coordinateNumerator (a : 𝓑.Index2) (i : M) : P.L := ∑ b, (evaluationMatrix P j).adjugate a b * coordinateValue P (.inr i) b

private def derivativeNumerator (a : 𝓑.Index2) (i : M) : P.L :=
  ∑ b, (evaluationMatrix P j).adjugate a b * P.x (.inr i) (𝓑.D (𝓑.s b))

private def constantsSubring (δ : Derivation F P.L P.L) : Subring P.L where
  carrier := {a | δ a = 0}
  mul_mem' {a b} ha hb := by simp_all [Derivation.leibniz]
  one_mem' := δ.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := δ.map_zero
  neg_mem' {a} ha := by simp_all

private lemma coordinate_eq_inv_det_mul_numerator (a : 𝓑.Index2) (i : M) :
    normalizedEvaluation P j a i = (evaluationMatrix P j).det⁻¹ * coordinateNumerator P j a i := by
  simp only [normalizedEvaluation, inverseEvaluationEntry, coordinateNumerator, evaluationMatrix, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma pd_adjugate_and_det_eq_zero {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.Index2) :
    P.pd (.inr i) ((evaluationMatrix P j).adjugate a b) = 0 ∧ P.pd (.inr i) (evaluationMatrix P j).det = 0 := by
  let S := constantsSubring P (P.pd (.inr i))
  have hmem : ∀ b c, evaluationMatrix P j b c ∈ S := fun b c => by
    change P.pd (.inr i) (P.x (.inr (j c)) (𝓑.s b)) = 0
    rw [P.pdOnVars]
    have : (Sum.inr i : 𝓑.Index2 ⊕ M) ≠ .inr (j c) := fun h => hi ⟨c, (Sum.inr_injective h).symm⟩
    simp [this]
  let N : Matrix 𝓑.Index2 𝓑.Index2 S := fun b c => ⟨_, hmem b c⟩
  have hN : S.subtype.mapMatrix N = evaluationMatrix P j := by ext b c; rfl
  constructor
  · have h := congrFun (congrFun (RingHom.map_adjugate S.subtype N) a) b
    rw [hN] at h
    rw [← h]
    exact (N.adjugate a b).2
  · rw [← hN, ← RingHom.map_det]
    exact (N.det).2

private lemma pd_coordinate_numerator {i : M} (hi : i ∉ Set.range j) (a : 𝓑.Index2) :
    P.pd (.inr i) (coordinateNumerator P j a i) = derivativeNumerator P j a i := by
  simp [coordinateNumerator, derivativeNumerator, map_sum, Derivation.leibniz, (pd_adjugate_and_det_eq_zero P j hi a _).1, coordinateValue, P.pdOnVars]

private lemma pd_other_numerator_eq_zero {i o : M} (hi : i ∉ Set.range j) (hiNeO2 : i ≠ o) (a : 𝓑.Index2) :
    P.pd (.inr i) (coordinateNumerator P j a o) = 0 := by
  have : (Sum.inr i : 𝓑.Index2 ⊕ M) ≠ .inr o := fun h => hiNeO2 (Sum.inr_injective h)
  simp [coordinateNumerator, map_sum, Derivation.leibniz, (pd_adjugate_and_det_eq_zero P j hi a _).1, coordinateValue, P.pdOnVars, this]

private lemma ratio_eq_numerator_quotient {o : M} {a₀ a : 𝓑.Index2} {i : M} (hd : (evaluationMatrix P j).det ≠ 0)
    (h₁ : coordinateNumerator P j a o ≠ 0) (h₂ : coordinateNumerator P j a₀ i ≠ 0) (h₃ : coordinateNumerator P j a₀ o ≠ 0) :
    relativeEvalRatio P j o a₀ a i = coordinateNumerator P j a i * coordinateNumerator P j a₀ o / (coordinateNumerator P j a o * coordinateNumerator P j a₀ i) := by
  simp only [relativeEvalRatio, coordinate_eq_inv_det_mul_numerator]
  field_simp

private lemma derivative_ratio_eq_quotient {o i : M} {a₀ a₁ : 𝓑.Index2} (hi : i ∉ Set.range j) (hiNeO2 : i ≠ o)
    (hd : (evaluationMatrix P j).det ≠ 0) (h₁ : coordinateNumerator P j a₁ o ≠ 0) (h₂ : coordinateNumerator P j a₀ i ≠ 0)
    (h₃ : coordinateNumerator P j a₀ o ≠ 0) :
    normalizedFactor2 P j o a₀ a₁ i = (evaluationMatrix P j).det * coordinateNumerator P j a₀ o *
      (derivativeNumerator P j a₁ i * coordinateNumerator P j a₀ i - coordinateNumerator P j a₁ i * derivativeNumerator P j a₀ i) /
        (coordinateNumerator P j a₁ o * coordinateNumerator P j a₀ i ^ 3) := by
  rw [normalizedFactor2, ratio_eq_numerator_quotient P j hd h₁ h₂ h₃, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz,
    pd_coordinate_numerator P j hi, pd_coordinate_numerator P j hi, pd_other_numerator_eq_zero P j hi hiNeO2, pd_other_numerator_eq_zero P j hi hiNeO2, coordinate_eq_inv_det_mul_numerator]
  simp only [smul_eq_mul]
  field_simp
  ring

private lemma ratio_sub_ratio_eq_quotient {o i i' : M} {a₀ a₁ : 𝓑.Index2} (hd : (evaluationMatrix P j).det ≠ 0)
    (h₁ : coordinateNumerator P j a₁ o ≠ 0) (h₂ : coordinateNumerator P j a₀ i ≠ 0) (h₂' : coordinateNumerator P j a₀ i' ≠ 0)
    (h₃ : coordinateNumerator P j a₀ o ≠ 0) :
    relativeEvalRatio P j o a₀ a₁ i - relativeEvalRatio P j o a₀ a₁ i' = coordinateNumerator P j a₀ o *
      (coordinateNumerator P j a₁ i * coordinateNumerator P j a₀ i' - coordinateNumerator P j a₁ i' * coordinateNumerator P j a₀ i) /
        (coordinateNumerator P j a₁ o * coordinateNumerator P j a₀ i * coordinateNumerator P j a₀ i') := by
  rw [ratio_eq_numerator_quotient P j hd h₁ h₂ h₃, ratio_eq_numerator_quotient P j hd h₁ h₂' h₃]
  field_simp

end AuxiliaryLemmas6

section SelectionBounds

variable (hPolyBound25 : PolynomialBoundProperties) {σ : Type}
include hPolyBound25

private lemma bounded_mono13 {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded2 g p) : Bounded2 g' p :=
  (hPolyBound25 σ σ g g' p 0).1 h hp

private lemma bounded_zero4 (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := (hPolyBound25 σ σ g g 0 0).2.1

private lemma bounded_X5 (i : σ) : Bounded2 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := (hPolyBound25 σ σ 0 0 0 0).2.2.1 i

private lemma bounded_one2 : Bounded2 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hPolyBound25 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

private lemma bounded_sub2 {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded2 g p) (hq : Bounded2 g q) :
    Bounded2 (g + 1) (p - q) := by
  rw [sub_eq_add_neg]
  exact (hPolyBound25 σ σ g g p (-q)).2.2.2.2.2.1 hp ((hPolyBound25 σ σ g g q 0).2.2.2.2.1 hq)

private lemma bounded_mul12 {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded2 g p) (hq : Bounded2 g' q) :
    Bounded2 (g + g') (p * q) := (hPolyBound25 σ σ g g' p q).2.2.2.2.2.2.1 hp hq

private lemma bounded_sum6 {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) := ((hPolyBound25 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private lemma bounded_det3 {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ} (A : Matrix ι ι (MvPolynomial σ ℤ))
    (h : ∀ b c, Bounded2 g (A b c)) : Bounded2 (Fintype.card ι * (g + Fintype.card ι)) A.det :=
  (hPolyBound25 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 A h

end SelectionBounds

section AuxLemmas23

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K} {M : Type} [DecidableEq M]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M)

private def copyGenerator (p : M × (𝓑.Index2 ⊕ 𝓑.Index2)) : P.L :=
  P.x (.inr p.1) (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) p.2)

private def formalEvaluationMatrix : Matrix 𝓑.Index2 𝓑.Index2 (MvPolynomial (M × (𝓑.Index2 ⊕ 𝓑.Index2)) ℤ) :=
  Matrix.of fun b c => MvPolynomial.X (j c, .inl b)

private def formalCoordinateNumerator (a : 𝓑.Index2) (i : M) : MvPolynomial (M × (𝓑.Index2 ⊕ 𝓑.Index2)) ℤ :=
  ∑ b, (formalEvaluationMatrix j).adjugate a b * MvPolynomial.X (i, .inl b)

private def formalDerivativeNumerator (a : 𝓑.Index2) (i : M) : MvPolynomial (M × (𝓑.Index2 ⊕ 𝓑.Index2)) ℤ :=
  ∑ b, (formalEvaluationMatrix j).adjugate a b * MvPolynomial.X (i, .inr b)

private lemma aeval_formal_evaluation_matrix : (MvPolynomial.aeval (copyGenerator P)).mapMatrix (formalEvaluationMatrix j) = evaluationMatrix P j := by
  ext b c
  simp [formalEvaluationMatrix, evaluationMatrix, copyGenerator, coordinateValue]

private lemma aeval_formal_det : MvPolynomial.aeval (copyGenerator P) (formalEvaluationMatrix j).det = (evaluationMatrix P j).det := by
  rw [AlgHom.map_det, aeval_formal_evaluation_matrix]

private lemma aeval_formal_adjugate (a b : 𝓑.Index2) :
    MvPolynomial.aeval (copyGenerator P) ((formalEvaluationMatrix j).adjugate a b) = (evaluationMatrix P j).adjugate a b := by
  rw [← aeval_formal_evaluation_matrix P j, ← AlgHom.map_adjugate]
  rfl

private lemma aeval_formal_coordinate_numerator (a : 𝓑.Index2) (i : M) :
    MvPolynomial.aeval (copyGenerator P) (formalCoordinateNumerator j a i) = coordinateNumerator P j a i := by
  simp [formalCoordinateNumerator, coordinateNumerator, aeval_formal_adjugate, copyGenerator, coordinateValue]

private lemma aeval_formal_derivative_numerator (a : 𝓑.Index2) (i : M) :
    MvPolynomial.aeval (copyGenerator P) (formalDerivativeNumerator j a i) = derivativeNumerator P j a i := by
  simp [formalDerivativeNumerator, derivativeNumerator, aeval_formal_adjugate, copyGenerator]

omit [DecidableEq M] in
private lemma bounded_formal_adjugate (hPolyBound25 : PolynomialBoundProperties) (a b : 𝓑.Index2) :
    Bounded2 (Fintype.card 𝓑.Index2 * (1 + Fintype.card 𝓑.Index2)) ((formalEvaluationMatrix (M := M) j).adjugate a b) := by
  rw [Matrix.adjugate_apply]
  apply bounded_det3 hPolyBound25
  intro r s
  by_cases hr : r = b
  · subst hr
    rw [Matrix.updateRow_self]
    by_cases hs : s = a
    · subst hs; simpa using bounded_one2 hPolyBound25
    · simpa [Pi.single_apply, hs] using bounded_zero4 hPolyBound25 1
  · rw [Matrix.updateRow_ne hr]
    exact bounded_X5 hPolyBound25 _

omit [DecidableEq M] in
private lemma bounded_formal_numerators (hPolyBound25 : PolynomialBoundProperties) (a : 𝓑.Index2) (i : M) :
    Bounded2 (Fintype.card 𝓑.Index2 * (1 + Fintype.card 𝓑.Index2) + 1 + Fintype.card 𝓑.Index2) (formalCoordinateNumerator j a i) ∧
    Bounded2 (Fintype.card 𝓑.Index2 * (1 + Fintype.card 𝓑.Index2) + 1 + Fintype.card 𝓑.Index2)
      (formalDerivativeNumerator j a i) := by
  constructor
  · simpa [formalCoordinateNumerator] using bounded_sum6 hPolyBound25 Finset.univ _ fun b _ => bounded_mul12 hPolyBound25 (bounded_formal_adjugate j hPolyBound25 a b) (bounded_X5 hPolyBound25 _)
  · simpa [formalDerivativeNumerator] using bounded_sum6 hPolyBound25 Finset.univ _ fun b _ => bounded_mul12 hPolyBound25 (bounded_formal_adjugate j hPolyBound25 a b) (bounded_X5 hPolyBound25 _)

end AuxLemmas23

section ScaledLevelEstimates

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma degree_compatible_parameter_pow {t y : K} {g m : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm : m ≤ g) : DegreeCompatible F t y g H (t ^ m) := by
  have hTrivHeight : ∀ x : F, (x = 0 ∨ x = 1) → ht x ≤ H := by
    rintro x (rfl | rfl) <;> simp [StatementData.ht, hH]
  refine ⟨Polynomial.C (Polynomial.X ^ m), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    fun j => ?_, by rw [map_one, one_mul, Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs <;> simp [hm]
  · apply hTrivHeight
    rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]; split_ifs <;> simp
    · simp
  · apply hTrivHeight
    rw [Polynomial.coeff_one]
    split_ifs <;> simp

private lemma basis_and_derivative_bounds (hGrowthClosure2 : GrowthClosureProperties) {G : ℕ → ℕ} (hG : Good G) (hFuncBounds : FunctionArithmeticAndValueBounds G) {𝓑 : IntegralBasisData F K}
    {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ H : ℝ} (hS : BoundedSmoothModel 𝓑 P₀ y g H₀) (hH : H₀ ≤ H) (b : 𝓑.Index2) :
    DegreeCompatible F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.s b) ∧
      DegreeCompatible F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.D (𝓑.s b)) := by
  obtain ⟨hlt, -, -, hmono, hBounded, -⟩ := hGrowthClosure2 G hG
  have hInitialHeightNonneg : 0 ≤ H₀ := (bivariate_height_nonneg P₀).trans hS.height_le
  have hm : (b.2 : ℕ) ≤ g := by have := b.2.2; have := hS.hSuccDegreeLePow b.1; omega
  have hs : DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s b) :=
    ((hFuncBounds F K P₀ 𝓑.t y 𝓑.D g H₀ hS.model 𝓑.hTrans4 hS.degree hS.height_le).2 _ _ (degree_compatible_parameter_pow hInitialHeightNonneg hm)
      (hS.basis b.1).2).1 _ (Or.inr (Or.inl rfl))
  have hGOne : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have hPDeg : DegreeLe2 P₀ (G g) := ⟨hS.degree.1.trans (hlt g).le, fun i => (hS.degree.2 i).trans (hlt g).le⟩
  have hPHeight : height2 P₀ ≤ G g * (1 + H₀) := hS.height_le.trans (by nlinarith)
  have hD : DegreeCompatible F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s b)) :=
    ((hFuncBounds F K P₀ 𝓑.t y 𝓑.D (G g) _ hS.model 𝓑.hTrans4 hPDeg hPHeight).2 _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))
  have h1 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
  have h2 : G (G g) ≤ G^[2] g := le_rfl
  have h3 : G (G g) * (1 + G g) ≤ G^[3] g :=
    (hBounded 2 g _ _ h2 (by have := hlt (G g); change 1 + G g ≤ G (G g); omega)).2.1
  have h4 : G^[3] g ≤ G^[10] g := hmono 3 10 g g (by norm_num) le_rfl
  constructor
  · exact degreeCompatible_mono hs h1 (mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity))
  · refine degreeCompatible_mono hD (h2.trans ((hmono 2 10 g g (by norm_num) le_rfl))) ?_
    have h5 : ((G (G g) * (1 + G g) : ℕ) : ℝ) ≤ G^[10] g := by exact_mod_cast h3.trans h4
    push_cast at h5
    have hA : (0 : ℝ) ≤ G (G g) := by positivity
    have hHeightMono : (G (G g) : ℝ) * (1 + G g * (1 + H₀)) ≤ G (G g) * (1 + G g) * (1 + H) := by
      nlinarith [mul_nonneg hA (mul_nonneg (Nat.cast_nonneg (G g)) (sub_nonneg.2 hH)),
        mul_nonneg hA (hInitialHeightNonneg.trans hH)]
    exact hHeightMono.trans (mul_le_mul_of_nonneg_right h5 (by linarith))

private theorem exists_ratio_specialization_data (hGrowthClosure2 : GrowthClosureProperties) (hIndepDet2 : IndependentEvaluationDetNonzero) (hEvalRatio2 : EvaluationRatioDerivativeProperties)
    (hPolyBound25 : PolynomialBoundProperties) {G : ℕ → ℕ} (hG : Good G) (hFuncBounds : FunctionArithmeticAndValueBounds G) (𝓑 : IntegralBasisData F K) (P₀ : F[X][X]) (y : K)
    (g : ℕ) (H₀ H : ℝ) (q : 𝓑.Index2 → points2 F K) (M : Type) [Fintype M] [DecidableEq M]
    (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M) (o : M) (a₀ a₁ : 𝓑.Index2) (hS : BoundedSmoothModel 𝓑 P₀ y g H₀)
    (hind : LinearIndependent F 𝓑.s) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) :
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L), n + 𝒰.card ≤ G^[10] g ∧
      (∀ f, DegreeCompatible F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize2 (G^[10] g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      ∀ (x : M → points2 F K) (z : RationalPoint2 P.L F), (∀ i, IsGoodPoint 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        CompatibleSpecialization P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => residueValue (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (normalizedEvaluation P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (normalizedEvaluation P j a₀ i) ≠ 0 ∧ z.val (normalizedFactor2 P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (relativeEvalRatio P j o a₀ a₁ i) ≠ z.val (relativeEvalRatio P j o a₀ a₁ i') := by
  classical
  obtain ⟨-, -, -, hmono, -, -⟩ := hGrowthClosure2 G hG
  have hK := hS.saturated_of_lift_base
  let e := Fintype.equivFin (𝓑.Index2 ⊕ 𝓑.Index2)
  let Φ : Fin (Fintype.card (𝓑.Index2 ⊕ 𝓑.Index2)) → K := fun f => Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f)
  have hDetNe : (evaluationMatrix P j).det ≠ 0 := by
    have h := hIndepDet2 F K 𝓑.D (𝓑.Index2 ⊕ M) 𝓑.Index2 P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s hind
    rwa [← Matrix.det_transpose] at h
  have hNumNe : ∀ a, ∀ i ∉ Set.range j, coordinateNumerator P j a i ≠ 0 := fun a i hi h => by
    have := (hEvalRatio2 F K hK 𝓑 M P j).1 a i hi
    rw [coordinate_eq_inv_det_mul_numerator, h, mul_zero] at this
    exact this rfl
  have hout : ∀ {i}, i ∉ insert o (Set.range j) → i ∉ Set.range j ∧ i ≠ o := fun hi =>
    ⟨fun h => hi (Set.mem_insert_of_mem _ h), fun h => hi (h ▸ Set.mem_insert _ _)⟩
  have hDetFormula : ∀ i ∉ insert o (Set.range j), normalizedFactor2 P j o a₀ a₁ i = (evaluationMatrix P j).det * coordinateNumerator P j a₀ o *
      (derivativeNumerator P j a₁ i * coordinateNumerator P j a₀ i - coordinateNumerator P j a₁ i * derivativeNumerator P j a₀ i) /
        (coordinateNumerator P j a₁ o * coordinateNumerator P j a₀ i ^ 3) := fun i hi =>
    derivative_ratio_eq_quotient P j (hout hi).1 (hout hi).2 hDetNe (hNumNe a₁ o ho) (hNumNe a₀ i (hout hi).1) (hNumNe a₀ o ho)
  have hWronskNe : ∀ i ∉ insert o (Set.range j),
      derivativeNumerator P j a₁ i * coordinateNumerator P j a₀ i - coordinateNumerator P j a₁ i * derivativeNumerator P j a₀ i ≠ 0 := fun i hi h => by
    have := ((hEvalRatio2 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [hDetFormula i hi, h, mul_zero, zero_div] at this
    exact this rfl
  have hPairwise : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      relativeEvalRatio P j o a₀ a₁ i - relativeEvalRatio P j o a₀ a₁ i' = coordinateNumerator P j a₀ o *
        (coordinateNumerator P j a₁ i * coordinateNumerator P j a₀ i' - coordinateNumerator P j a₁ i' * coordinateNumerator P j a₀ i) /
          (coordinateNumerator P j a₁ o * coordinateNumerator P j a₀ i * coordinateNumerator P j a₀ i') := fun i hi i' hi' =>
    ratio_sub_ratio_eq_quotient P j hDetNe (hNumNe a₁ o ho) (hNumNe a₀ i (hout hi).1) (hNumNe a₀ i' (hout hi').1) (hNumNe a₀ o ho)
  have hDistinct : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
      coordinateNumerator P j a₁ i * coordinateNumerator P j a₀ i' - coordinateNumerator P j a₁ i' * coordinateNumerator P j a₀ i ≠ 0 := fun i hi i' hi' hii h => by
    have hsub := hPairwise i hi i' hi'
    rw [h, mul_zero, zero_div, sub_eq_zero] at hsub
    have h1 := ((hEvalRatio2 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i' hi').2 i hi hii
    have h2 := ((hEvalRatio2 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [normalizedFactor2, hsub, h1, zero_div] at h2
    exact h2 rfl
  let numPoly : M → MvPolynomial (M × (𝓑.Index2 ⊕ 𝓑.Index2)) ℤ := fun i =>
    formalDerivativeNumerator j a₁ i * formalCoordinateNumerator j a₀ i - formalCoordinateNumerator j a₁ i * formalDerivativeNumerator j a₀ i
  let pairPoly : M × M → MvPolynomial (M × (𝓑.Index2 ⊕ 𝓑.Index2)) ℤ := fun p =>
    formalCoordinateNumerator j a₁ p.1 * formalCoordinateNumerator j a₀ p.2 - formalCoordinateNumerator j a₁ p.2 * formalCoordinateNumerator j a₀ p.1
  let poly : Unit ⊕ (𝓑.Index2 × M) ⊕ M ⊕ (M × M) → MvPolynomial (M × (𝓑.Index2 ⊕ 𝓑.Index2)) ℤ :=
    Sum.elim (fun _ => (formalEvaluationMatrix j).det) (Sum.elim (fun p => formalCoordinateNumerator j p.1 p.2) (Sum.elim numPoly pairPoly))
  let valid : Unit ⊕ (𝓑.Index2 × M) ⊕ M ⊕ (M × M) → Prop :=
    Sum.elim (fun _ => True) (Sum.elim (fun p => p.2 ∉ Set.range j) (Sum.elim (fun i => i ∉ insert o (Set.range j))
      fun p => p.1 ∉ insert o (Set.range j) ∧ p.2 ∉ insert o (Set.range j) ∧ p.1 ≠ p.2))
  let 𝒰 : Finset P.L := (Finset.univ.filter valid).image fun τ => MvPolynomial.aeval (copyGenerator P) (poly τ)
  have hEvalMem : ∀ τ, valid τ → MvPolynomial.aeval (copyGenerator P) (poly τ) ∈ 𝒰 := fun τ h =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hQ : ∀ i, MvPolynomial.aeval (copyGenerator P) (numPoly i) =
      derivativeNumerator P j a₁ i * coordinateNumerator P j a₀ i - coordinateNumerator P j a₁ i * derivativeNumerator P j a₀ i := fun i => by
    simp [numPoly, aeval_formal_coordinate_numerator, aeval_formal_derivative_numerator]
  have hR : ∀ p : M × M, MvPolynomial.aeval (copyGenerator P) (pairPoly p) =
      coordinateNumerator P j a₁ p.1 * coordinateNumerator P j a₀ p.2 - coordinateNumerator P j a₁ p.2 * coordinateNumerator P j a₀ p.1 := fun p => by
    simp [pairPoly, aeval_formal_coordinate_numerator]
  have hEvalNe : ∀ τ, valid τ → MvPolynomial.aeval (copyGenerator P) (poly τ) ≠ 0 := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩) h
    · simpa [poly, aeval_formal_det] using hDetNe
    · simpa [poly, aeval_formal_coordinate_numerator] using hNumNe a i h
    · simpa [poly, hQ] using hWronskNe i h
    · simpa [poly, hR] using hDistinct i h.1 i' h.2.1 h.2.2
  have hc : Fintype.card 𝓑.Index2 ≤ g := hS.card_le
  have hCardTwo : 2 ≤ Fintype.card 𝓑.Index2 := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have hIterBound : (g + 2) ^ 3 ≤ G^[10] g := by
    have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
    exact h1.trans ((hG.2 g).trans h2)
  have hcg : Fintype.card 𝓑.Index2 * (1 + Fintype.card 𝓑.Index2) ≤ g * (1 + g) := Nat.mul_le_mul hc (by omega)
  have hCubeBound : 2 * (g * (1 + g)) + 2 * g + 3 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
  have hsize : Fintype.card 𝓑.Index2 * (1 + Fintype.card 𝓑.Index2) + 1 + Fintype.card 𝓑.Index2 +
      (Fintype.card 𝓑.Index2 * (1 + Fintype.card 𝓑.Index2) + 1 + Fintype.card 𝓑.Index2) + 1 ≤ G^[10] g := by omega
  have hBoundedAll : ∀ τ, Bounded2 (Fintype.card 𝓑.Index2 * (1 + Fintype.card 𝓑.Index2) + 1 + Fintype.card 𝓑.Index2 +
      (Fintype.card 𝓑.Index2 * (1 + Fintype.card 𝓑.Index2) + 1 + Fintype.card 𝓑.Index2) + 1) (poly τ) := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩)
    · exact bounded_mono13 hPolyBound25 (by omega) (bounded_det3 hPolyBound25 (formalEvaluationMatrix (M := M) j) fun b c => bounded_X5 hPolyBound25 _)
    · exact bounded_mono13 hPolyBound25 (by omega) (bounded_formal_numerators j hPolyBound25 a i).1
    · exact bounded_sub2 hPolyBound25 (bounded_mul12 hPolyBound25 (bounded_formal_numerators j hPolyBound25 a₁ i).2 (bounded_formal_numerators j hPolyBound25 a₀ i).1)
        (bounded_mul12 hPolyBound25 (bounded_formal_numerators j hPolyBound25 a₁ i).1 (bounded_formal_numerators j hPolyBound25 a₀ i).2)
    · exact bounded_sub2 hPolyBound25 (bounded_mul12 hPolyBound25 (bounded_formal_numerators j hPolyBound25 a₁ i).1 (bounded_formal_numerators j hPolyBound25 a₀ i').1)
        (bounded_mul12 hPolyBound25 (bounded_formal_numerators j hPolyBound25 a₁ i').1 (bounded_formal_numerators j hPolyBound25 a₀ i).1)
  have hCompEq : (fun p : M × Fin (Fintype.card (𝓑.Index2 ⊕ 𝓑.Index2)) => P.x (.inr p.1) (Φ p.2)) ∘
      (fun p : M × (𝓑.Index2 ⊕ 𝓑.Index2) => (p.1, e p.2)) = copyGenerator P := by
    funext p
    simp [Φ, copyGenerator]
  refine ⟨Fintype.card (𝓑.Index2 ⊕ 𝓑.Index2), Φ, 𝒰, ?_, ?_, ?_, ?_⟩
  · have h1 : 𝒰.card ≤ Fintype.card (Unit ⊕ (𝓑.Index2 × M) ⊕ M ⊕ (M × M)) :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit] at h1 ⊢
    have h2 : Fintype.card 𝓑.Index2 * Fintype.card M ≤ g * g := Nat.mul_le_mul hc hM
    have h3 : Fintype.card M * Fintype.card M ≤ g * g := Nat.mul_le_mul hM hM
    have h4 : 2 * (g * g) + 3 * g + 1 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
    omega
  · intro f
    change DegreeCompatible F 𝓑.t y _ _ (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f))
    generalize e.symm f = s
    rcases s with b | b
    exacts [(basis_and_derivative_bounds hGrowthClosure2 hG hFuncBounds hS le_rfl b).1, (basis_and_derivative_bounds hGrowthClosure2 hG hFuncBounds hS le_rfl b).2]
  · intro u hu
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hu
    have hWitness := (Finset.mem_filter.1 hτ).2
    refine ⟨hEvalNe τ hWitness, quot_of_size_reindex_mono hPolyBound25 (fun p : M × (𝓑.Index2 ⊕ 𝓑.Index2) => (p.1, e p.2)) ?_ hsize⟩
    rw [hCompEq]
    exact ⟨poly τ, 1, hBoundedAll τ, bounded_mono13 hPolyBound25 (by omega) (bounded_one2 hPolyBound25), by simp, by simp⟩
  · intro x z hx hz hU
    have hWitness : ∀ τ, valid τ → z.val (MvPolynomial.aeval (copyGenerator P) (poly τ)) ≠ 0 := fun τ h => hU _ (hEvalMem τ h)
    have hDetValNe : z.val (evaluationMatrix P j).det ≠ 0 := by
      have := hWitness (Sum.inl ()) trivial
      simpa [poly, aeval_formal_det] using this
    have hNumeratorNeZero : ∀ a, ∀ i ∉ Set.range j, z.val (coordinateNumerator P j a i) ≠ 0 := fun a i hi => by
      have := hWitness (Sum.inr (Sum.inl (a, i))) hi
      simpa [poly, aeval_formal_coordinate_numerator] using this
    have hWronskValNe : ∀ i ∉ insert o (Set.range j), z.val (derivativeNumerator P j a₁ i * coordinateNumerator P j a₀ i -
        coordinateNumerator P j a₁ i * derivativeNumerator P j a₀ i) ≠ 0 := fun i hi => by
      have := hWitness (Sum.inr (Sum.inr (Sum.inl i))) hi
      simpa [poly, hQ] using this
    have hDistinct2 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
        z.val (coordinateNumerator P j a₁ i * coordinateNumerator P j a₀ i' - coordinateNumerator P j a₁ i' * coordinateNumerator P j a₀ i) ≠ 0 :=
      fun i hi i' hi' hii => by
        have := hWitness (Sum.inr (Sum.inr (Sum.inr (i, i')))) ⟨hi, hi', hii⟩
        simpa [poly, hR] using this
    refine ⟨?_, fun a => ?_, fun i hi => ⟨?_, ?_, fun i' hi' hii => ?_⟩⟩
    · have hEntryVal : ∀ b c, evaluationMatrix P j b c ∈ z.A ∧ z.val (evaluationMatrix P j b c) = residueValue (x (j c)) (𝓑.s b) :=
        fun b c => by
          have hs : 𝓑.s b ∈ (x (j c)).1 := by simpa [Φ] using (hx (j c)).2 (e (Sum.inl b))
          simpa [evaluationMatrix, coordinateValue] using hz.mem (.inr (j c)) (𝓑.s b) hs
      have hm : (Matrix.of fun b c => z.val (evaluationMatrix P j b c)) = Matrix.of fun b c => residueValue (x (j c)) (𝓑.s b) := by
        ext b c
        simp [(hEntryVal b c).2]
      intro h0
      apply hDetValNe
      rw [val_det2 z (evaluationMatrix P j) fun b c => (hEntryVal b c).1, hm]
      exact h0
    · rw [coordinate_eq_inv_det_mul_numerator]
      exact val_mul_ne_zero z (val_inv_ne_zero z hz.inv hDetValNe) (hNumeratorNeZero a o ho)
    · rw [coordinate_eq_inv_det_mul_numerator]
      exact val_mul_ne_zero z (val_inv_ne_zero z hz.inv hDetValNe) (hNumeratorNeZero a₀ i (hout hi).1)
    · rw [hDetFormula i hi]
      exact val_div_ne_zero z hz.inv (val_mul_ne_zero z (val_mul_ne_zero z hDetValNe (hNumeratorNeZero a₀ o ho)) (hWronskValNe i hi))
        (val_mul_ne_zero z (hNumeratorNeZero a₁ o ho) (val_pow_ne_zero z (hNumeratorNeZero a₀ i (hout hi).1) 3))
    · intro heq
      have hr : ∀ l ∉ insert o (Set.range j), z.val (relativeEvalRatio P j o a₀ a₁ l) ≠ 0 := fun l hl => by
        rw [ratio_eq_numerator_quotient P j hDetNe (hNumNe a₁ o ho) (hNumNe a₀ l (hout hl).1) (hNumNe a₀ o ho)]
        exact val_div_ne_zero z hz.inv (val_mul_ne_zero z (hNumeratorNeZero a₁ l (hout hl).1) (hNumeratorNeZero a₀ o ho))
          (val_mul_ne_zero z (hNumeratorNeZero a₁ o ho) (hNumeratorNeZero a₀ l (hout hl).1))
      have hd : z.val (relativeEvalRatio P j o a₀ a₁ i - relativeEvalRatio P j o a₀ a₁ i') ≠ 0 := by
        rw [hPairwise i hi i' hi']
        exact val_div_ne_zero z hz.inv (val_mul_ne_zero z (hNumeratorNeZero a₀ o ho) (hDistinct2 i hi i' hi' hii))
          (val_mul_ne_zero z (val_mul_ne_zero z (hNumeratorNeZero a₁ o ho) (hNumeratorNeZero a₀ i (hout hi).1)) (hNumeratorNeZero a₀ i' (hout hi').1))
      rw [val_sub_of_mem z (mem_of_val_ne_zero z (hr i hi)) (mem_of_val_ne_zero z (hr i' hi')), heq, sub_self] at hd
      exact hd rfl

private lemma basis_independent_of_point_data (hResidue21 : PlaceResidueProperties) {𝓑 : IntegralBasisData F K} {y : K} {H : ℝ}
    {q : 𝓑.Index2 → points2 F K} (hq : IsAdmissiblePointFamily 𝓑 q) (hp : ∀ b, IsGoodPoint 𝓑 y H (q b)) :
    LinearIndependent F 𝓑.s := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hWitness : Matrix.mulVec (Matrix.of fun r b => residueValue (q r) (𝓑.s b)) c = 0 := by
    funext r
    obtain ⟨φ, hφ, hconst, -⟩ := (hResidue21 F K).1 (q r)
    have ht : 𝓑.t ∈ (q r).1 := ((hp r).2.2 𝓑.t (Or.inl rfl)).1
    have hs : ∀ a, 𝓑.s a ∈ (q r).1 := fun a =>
      mul_mem (pow_mem ht _) ((hp r).2.2 _ (Or.inr (Or.inr (Or.inr ⟨a.1, rfl⟩)))).1
    have hCoeffMem : ∀ a, algebraMap F K (c a) ∈ (q r).1 := fun a => (q r).2.1 (c a)
    let v : (q r).1 := ∑ a, ⟨algebraMap F K (c a), hCoeffMem a⟩ * ⟨𝓑.s a, hs a⟩
    have hvc : (v : K) = ∑ a, c a • 𝓑.s a := by simp [v, Algebra.smul_def]
    have hVZero : v = 0 := Subtype.ext (by rw [hvc, hc]; rfl)
    have h := congrArg φ hVZero
    rw [map_zero, map_sum] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hφ, hφ]
    simp only [hconst]
    ring
  intro b
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hq.2.2 hWitness) b

end ScaledLevelEstimates

theorem ratio_specialization_bounds_of_lift : EvaluationRatioSeparationReduction := by
  intro hGrowthClosure2 hPolyBound25 hResidue21 hIndepDet2 hEvalRatio2 G G' hL hFuncBounds F K _ _ _ _ 𝓑 P₀ y g H₀ H q M _ _ P j o a₀ a₁ hS _ hq hn hM ho ha
  classical
  have hG : Good G := hL.1
  obtain ⟨-, -, -, hmono, -, -⟩ := hGrowthClosure2 G hG
  have hle : G^[10] g ≤ G' g := (hmono 10 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have hInitialHeightNonneg : 0 ≤ H₀ := (bivariate_height_nonneg P₀).trans hS.height_le
  obtain ⟨n, Φ, 𝒰, hc, hR, hU, hA⟩ := exists_ratio_specialization_data hGrowthClosure2 hIndepDet2 hEvalRatio2 hPolyBound25 hG hFuncBounds 𝓑 P₀ y g H₀ H q M P j o a₀ a₁
    hS (basis_independent_of_point_data hResidue21 hn hq) hM ho ha
  refine ⟨n, Φ, 𝒰, ∅, hc.trans hle, fun f => degreeCompatible_mono (hR f) hle ?_, fun u hu => by
    obtain ⟨a, b, ha, hb, hEvalNe58, he⟩ := (hU u hu).2
    exact ⟨(hU u hu).1, a, b, bounded_mono13 hPolyBound25 hle ha, bounded_mono13 hPolyBound25 hle hb, hEvalNe58, he⟩, by simp, fun x z hx hz hu =>
      hA x z (fun i => (hx i).2) hz hu⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith)

end ArithmeticResults.Curves2
