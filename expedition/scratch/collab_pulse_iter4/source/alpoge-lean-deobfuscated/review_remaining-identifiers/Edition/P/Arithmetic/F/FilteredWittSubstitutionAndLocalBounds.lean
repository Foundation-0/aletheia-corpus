/- Reading edition
Constructs a rescaled filtration for Witt coefficients, controls polynomial substitutions
by weighted indices and combines span estimates with a decomposition of local exponents.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions
import P.Arithmetic.W.WittInverseWeightClearingCondition
import P.Vojta.P.ProductBoundForGrowthIterates
import P.Arithmetic.P.PerturbedWittTranslationReduction
import P.Arithmetic.P.PerturbedWittJetEvaluationReduction
import P.Arithmetic.W.WeightedWittSubstitutionFiltration
import P.Arithmetic.S.ShiftedWittWeightsAndRowInterpolation
import P.Arithmetic.P.PerturbedWittEvaluationBounds
import P.Arithmetic.J.JacobianInverseBoundDuplicate
import P.Arithmetic.A.ActiveKeyBoundReduction
import P.Arithmetic.W.WittIndexBoundsAndThickeningVanishing
import P.Arithmetic.W.WittStageCoefficientBoundReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

private def weightFiltration (p : ℕ) (m c : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  evalSpace p K (m + 1) w (c * n / p ^ m)

private def coordinateWeight (p m Γ : ℕ) {κ : Type} (v : CoordIndex fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (Γ - 2 * v.1.2)

private theorem scaled_span_filtration (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {m c : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (weightFiltration p m c K w) ∧ (1 : S) ∈ weightFiltration p m c K w 0 ∧
      ∀ a b, weightFiltration p m c K w a * weightFiltration p m c K w b ≤ weightFiltration p m c K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := hAssume2 p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [weightFiltration] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [weightFiltration, Int.cast_add] at this ⊢
    convert this using 2
    ring

private def WittWeightAdmissible (p : ℕ) (m Γ c : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    weightFiltration p m c K w (Finsupp.weight (coordinateWeight p m Γ) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m Γ c : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem WittWeightAdmissible.mono (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)} (ha : WittWeightAdmissible p m Γ c K w γ a) :
    WittWeightAdmissible p m Γ c K w γ' a := by
  intro j hj I
  refine (scaled_span_filtration hAssume2 w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem admissible_zero2 (γ : ℤ) :
    WittWeightAdmissible p m Γ c K w γ (0 : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem admissible_map_C (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) {n : ℕ} {D : ℝ} (hD : D ≤ c * n)
    {s : WittVector p S} (hs : WittWeightBound p K (m + 1) w D s) :
    WittWeightAdmissible p m Γ c K w (-(n : ℤ)) (WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((hAssume2 p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hPowPos7 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_sub, Int.cast_ofNat]
    have e : D * p ^ (j + 1) / p ^ (m + 1) = D * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hPowPos7.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith [mul_le_mul_of_nonneg_right hD hpj, mul_nonneg (mul_nonneg hc hpj) hj0]
  · exact Submodule.zero_mem _

private theorem weighted_coeff_bound_one (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) :
    WittWeightAdmissible p m Γ c K w 0 (1 : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) := by
  have h := admissible_map_C (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) (κ := κ) (n := 0)
    (D := 0) hAssume2 (by simp) (s := ((1 : ℤ) : WittVector p S)) ((hAssume2 p K (m + 1) η S w).2.2.2.2.1 1)
  simpa using h

private theorem admissible_sum2 (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (hSub : WittFiltrationCriterion) {ι : Type} (s : Finset ι)
    (γ : ℤ) (f : ι → WittVector p (CoordPolynomial S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, WittWeightAdmissible p m Γ c K w γ (f i)) : WittWeightAdmissible p m Γ c K w γ (∑ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := scaled_span_filtration (p := p) (m := m) (c := c) (K := K) hAssume2 w
  obtain ⟨hAddRelation, -, -⟩ := hSub p m K S κ (weightFiltration p m c K w) (coordinateWeight p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using admissible_zero2 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hAddRelation _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

private theorem weighted_coeff_bound_prod (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (hSub : WittFiltrationCriterion) {ι : Type} (s : Finset ι)
    (γ : ι → ℤ) (f : ι → WittVector p (CoordPolynomial S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, WittWeightAdmissible p m Γ c K w (γ i) (f i)) :
    WittWeightAdmissible p m Γ c K w (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := scaled_span_filtration (p := p) (m := m) (c := c) (K := K) hAssume2 w
  obtain ⟨-, hPowEq28, -⟩ := hSub p m K S κ (weightFiltration p m c K w) (coordinateWeight p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using weighted_coeff_bound_one (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) hAssume2
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact hPowEq28 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem weighted_coeff_bound_pow (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (hSub : WittFiltrationCriterion) {γ : ℤ}
    {a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)} (ha : WittWeightAdmissible p m Γ c K w γ a) (e : ℕ) :
    WittWeightAdmissible p m Γ c K w (e * γ) (a ^ e) := by
  have h := weighted_coeff_bound_prod (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) hAssume2 hSub
    (Finset.range e) (fun _ => γ) (fun _ => a) (fun _ _ => ha)
  simpa using h

private theorem admissible_wittVariables (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (a : κ) :
    WittWeightAdmissible p m Γ c K w (Γ : ℤ) (wittVariables p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [wittVariables, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : CoordIndex fun _ : κ => m + 1,
        Finsupp.weight (coordinateWeight p m Γ) (Finsupp.single v 1) = coordinateWeight p m Γ v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [coordinateWeight, sub_self]
    simpa [weightFiltration] using (hAssume2 p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
private theorem weighted_coeff_bound_monomial (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (hSub : WittFiltrationCriterion) (d : κ →₀ ℕ) :
    WittWeightAdmissible p m Γ c K w (Γ * d.degree : ℤ)
      (∏ i ∈ d.support, wittVariables p (fun _ : κ => m + 1) S i ^ d i) := by
  have h := weighted_coeff_bound_prod (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) hAssume2 hSub d.support
    (fun i => (d i : ℤ) * Γ) _ fun i _ => weighted_coeff_bound_pow hAssume2 hSub (admissible_wittVariables hAssume2 i) (d i)
  convert h using 1
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end Graded

private theorem weighted_coeff_bound_shifted_eval (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (hSub : WittFiltrationCriterion) {p : ℕ}
    [Fact p.Prime] {m Γ c c' : ℕ} {K S ι η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (hΓ : 1 ≤ Γ) (hc : c' ≤ c) (x : CoordinateFamily p ι S)
    (g : ι → MvPolynomial ι (WittVector p S)) (hx : ∀ l, WittWeightBound p K (m + 1) w c' (x l))
    (hg : ∀ l, (g l).coeff 0 = 0 ∧ ∀ a, WittWeightBound p K (m + 1) w (c * a.degree : ℕ) ((g l).coeff a))
    (l : ι) :
    WittWeightAdmissible p m Γ c K w (-1) (WittVector.map C (x l) +
      eval₂Hom (WittVector.map C) (wittVariables p (fun _ : ι => m + 1) S) (g l)) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := scaled_span_filtration (p := p) (m := m) (c := c) (K := K) hAssume2 w
  obtain ⟨hAddRelation, hPowEq28, -⟩ := hSub p m K S ι (weightFiltration p m c K w) (coordinateWeight p m Γ) hmono h1 hmul
  have hxl : WittWeightAdmissible p m Γ c K w (-1) (WittVector.map (C : S →+* CoordPolynomial S fun _ : ι => m + 1) (x l)) := by
    simpa using admissible_map_C (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := 1)
      (D := c') hAssume2 (by simpa using (Nat.cast_le.2 hc : (c' : ℝ) ≤ c)) (hx l)
  refine (hAddRelation _ _ _ hxl ?_).1
  rw [coe_eval₂Hom, eval₂_eq]
  refine admissible_sum2 hAssume2 hSub _ _ _ fun a ha => ?_
  have ha0 : a ≠ 0 := fun h => (mem_support_iff.1 ha) (h ▸ (hg l).1)
  have hIndexWeightEq : 1 ≤ a.degree :=
    Nat.one_le_iff_ne_zero.2 fun h => ha0 ((Finsupp.degree_eq_zero_iff a).1 h)
  have hDegInstance := admissible_map_C (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := a.degree)
    (D := ((c * a.degree : ℕ) : ℝ)) hAssume2 (by push_cast; rfl) ((hg l).2 a)
  refine WittWeightAdmissible.mono hAssume2 ?_ (hPowEq28 _ _ _ _ hDegInstance (weighted_coeff_bound_monomial hAssume2 hSub a))
  have hOneLeDeg : (1 : ℤ) ≤ a.degree := by exact_mod_cast hIndexWeightEq
  have hOneLeGamma : (1 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  nlinarith

private theorem weight_le_mul_prime_power {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} {k : ℝ}
    (I : WittMultiIndex fun _ : ι => m + 1) (h : indexWeight p 1 I ≤ k) :
    (Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hPowPos7 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      indexWeight p 1 I * p ^ m := by
    simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h hPowPos7.le

private theorem negative_weight_lower_bound {p m : ℕ} {ι : Type} (I : WittMultiIndex fun _ : ι => m + 1) :
    -((2 * m + 1 : ℕ) : ℤ) * Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => (-1 : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem eval_coeff_mem_scaled_span (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (hSub : WittFiltrationCriterion) {p : ℕ}
    [Fact p.Prime] {m Γ c k : ℕ} {K S ι κ η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (y : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1))
    (hy : ∀ l, WittWeightAdmissible p m Γ c K w (-1) (y l)) (Q : WittCoordinatePolynomial K (m + 1) ι) (hQ : Q ∈ weightAtMost p _ K 1 k)
    (I : WittMultiIndex fun _ : κ => m + 1) :
    (ev K _ y Q).coeff I ∈ weightFiltration p m c K w
      (Finsupp.weight (coordinateWeight p m Γ) I + (2 * m + 1 : ℕ) * k * p ^ m) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := scaled_span_filtration (p := p) (m := m) (c := c) (K := K) hAssume2 w
  obtain ⟨-, -, hSubBound⟩ := hSub p m K S κ (weightFiltration p m c K w) (coordinateWeight p m Γ) hmono h1 hmul
  have hm := hSubBound ι (fun _ => -1) _ hy
  rw [Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (Q.coeff I') = Q.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ (hmono ?_ (hm I' I))
  have hIndexWeightEq : indexWeight p 1 I' ≤ k := hQ hI'
  have hw := weight_le_mul_prime_power I' hIndexWeightEq
  have hw' : Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I' ≤ k * p ^ m := by
    exact_mod_cast hw
  have hn := negative_weight_lower_bound (p := p) I'
  have : (0 : ℤ) ≤ ((2 * m + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  nlinarith

private theorem index_eq_coordinate_weight {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m ≤ Γ)
    (I : WittMultiIndex fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) = Finsupp.weight (coordinateWeight p m Γ) I := by
  simp only [index, coordinateWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem substitution_coefficient_bound : SubstitutedJetFiltrationReduction := by
  intro hAssume2 hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I' hΓ hk hQ hx hg hI
  classical
  have hCLePow : c ≤ (c + k + 2) ^ 4 :=
    le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
  have hBoundInst := weighted_coeff_bound_shifted_eval (Γ := Γ) (c := (c + k + 2) ^ 4) hAssume2 hSub (by omega) hCLePow x g hx
    (fun l => ⟨(hg l).1, (hg l).2.1⟩)
  have hmem := eval_coeff_mem_scaled_span hAssume2 hSub _ hBoundInst Q hQ I'
  unfold weightFiltration at hmem
  refine (hAssume2 p K (m + 1) η S w).1 ?_ hmem
  have hw : (Finsupp.weight (coordinateWeight p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℤ) * p ^ m := by
    rw [← index_eq_coordinate_weight (by omega)]
    have h : (index p m Γ I' : ℤ) ≤ ((θ + k + 1) * p ^ m : ℕ) := by exact_mod_cast hI
    push_cast at h ⊢
    nlinarith
  have hnum : θ + k + 1 + (2 * m + 1) * k ≤ (c + k + 2) ^ 2 := by nlinarith
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hWeightBound : (((Finsupp.weight (coordinateWeight p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ) ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) * p ^ m := by exact_mod_cast hw
  have hCastLeSq : ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) ≤ ((c + k + 2) ^ 2 : ℕ) := by
    exact_mod_cast hnum
  rw [div_le_iff₀ hp]
  have hC : (0 : ℝ) ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (((c + k + 2) ^ 4 : ℕ) : ℝ) *
        (((Finsupp.weight (coordinateWeight p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ)
      ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) * (((c + k + 2) ^ 2 : ℕ) * p ^ m) :=
        mul_le_mul_of_nonneg_left (hWeightBound.trans (mul_le_mul_of_nonneg_right hCastLeSq hp.le)) hC
    _ = (((c + k + 2) ^ 6 : ℕ) : ℝ) * p ^ m := by push_cast; ring

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2

theorem normal_component : TangentSubstitutionAssembly := fun span sub _ inverse =>
  tangent_substitution_filtration (filtered_witt_translation_reduction span inverse) (polynomial_substitution_bound span sub)
    (perturbed_witt_jet_reduction perturbed_equation_reduction shifted_coeff_filtered_span_bound
        perturbed_evaluation_reduction
      jacobian_inverse_bound_reduction span sub)
    (witt_substitution_bound_reduction span (substitution_coefficient_bound span sub)
        (linear_substitution_index_bound span sub)
      (specialization_bound_of_filtration span sub))
    eq_zero_of_lt_and_unit_jacobian

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private lemma span_mul_le_span_add (hS : PeriodRepresentation.weightedSpanLawsStatement) (a b : ℝ) :
    evalSpace p K n x a * evalSpace p K n x b ≤ evalSpace p K n x (a + b) :=
  Submodule.mul_le.mpr fun _ hy _ hz => (hS p K n η S x).2.2.1 a b _ _ hy hz

private lemma mul_mem_span_product (hS : PeriodRepresentation.weightedSpanLawsStatement) {T : Submodule K S} {y z : S} {a b d : ℝ}
    (hy : y ∈ T * evalSpace p K n x a) (hz : z ∈ evalSpace p K n x b) (hd : a + b ≤ d) :
    y * z ∈ T * evalSpace p K n x d := by
  have h := Submodule.mul_mem_mul hy hz
  rw [mul_assoc] at h
  exact mul_le_mul_right ((span_mul_le_span_add hS a b).trans ((hS p K n η S x).1 hd)) T h
end Lemmas

private lemma sum_powers_le_tenth_power {X a b : ℕ} (hX : 2 ≤ X) (ha : a ≤ 9) (hb : b ≤ 9) :
    X ^ a + X ^ b ≤ X ^ 10 := by
  have h0 : 0 < X := by omega
  have h1 := Nat.pow_le_pow_right h0 ha
  have h2 := Nat.pow_le_pow_right h0 hb
  have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
    rw [pow_succ X 9, mul_comm (X ^ 9) X]
    exact Nat.mul_le_mul_right _ hX
  omega

theorem combine_split_span_bounds : PeriodRepresentation.weightedSpanLawsStatement → RescalingTransitionMatrixBound → RescaledActiveCoeffBound →
    RescaledCoeffSpanDecomposition → RescaledChartFiltration := by
  intro hS hExistsM hBe hBeAux p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u y v w 𝔅 I hΓ hk
      hQ hShapeBound2 hδ
    ht hx hWitness hu hxs hBoundE2 hCells6 hI
  obtain ⟨u₁, hu₁, -⟩ := hu.2
  have hSetup : RescalingHypotheses p m Γ θ D k c ε N δ Q e x u' t u y v w :=
    ⟨hΓ, hk, hQ, hShapeBound2, hδ, ht, hx, hWitness, hu, hxs, hBoundE2⟩
  obtain ⟨M, hsum, hidx, hw, hMSpec⟩ := hExistsM p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w
      hSetup hu₁
  have hBeApplied := hBe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 hSetup hu₁ hCells6
  have hBaseApplied := hBeAux p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 hSetup hu₁ hBeApplied
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hNDeltaLe : N + δ ≤ k + 1 := by omega
  have hJoinShiftedUnit : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have hPowFiveAdd : ((c + k + 2) ^ 5 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    sum_powers_le_tenth_power (by omega) (by norm_num) (by norm_num)
  have hPowSixAdd : ((c + k + 2) ^ 6 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    sum_powers_le_tenth_power (by omega) (by norm_num) (by norm_num)
  have hPowFiveAddK : ((k + 2) ^ 5 : ℕ) + ((k + 2) ^ 5 : ℕ) ≤ ((k + 2) ^ 10 : ℕ) :=
    sum_powers_le_tenth_power (by omega) (by norm_num) (by norm_num)
  rw [hsum I hI, Finset.mul_sum]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hM : M J I = 0
  · simp [hM]
  have hJI := hidx J I hM
  by_cases hIndexJ : index p m Γ J < θ * p ^ m
  · apply Submodule.mem_sup_right
    have h1 := hBeApplied J hIndexJ
    have h2 := hw J I (N + δ) hNDeltaLe
    rw [mul_left_comm]
    exact mul_mem_span_product hS h1 h2 (by exact_mod_cast hPowFiveAdd)
  · push_neg at hIndexJ
    have h1 := hBaseApplied J (lt_of_le_of_lt hJI hI)
    have h2 := hMSpec J I (by omega)
    have h3 := hw J I δ (by omega)
    have hsplit : u.coeff 0 ^ ((N + δ) * p ^ m) *
        ((rescaledWittJet p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) =
        (u.coeff 0 ^ (N * p ^ m) * (rescaledWittJet p m Q x u₁ e δ
            ((θ + 1) * p ^ m + 1)).coeff J) *
          (u.coeff 0 ^ (δ * p ^ m) * M J I) := by
      rw [add_mul, pow_add]; ring
    rw [hsplit]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, add_mul]
    exact Submodule.add_mem_sup (mul_mem_span_product hS ha h2 (by exact_mod_cast hPowFiveAddK))
      (mul_mem_span_product hS hb h3 (by exact_mod_cast hPowSixAdd))

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

namespace LocalStageCoefficientBound

lemma not_dvd_of_nat_abs_lt {p : ℕ} {a : ℤ} (ha : a ≠ 0) (hlt : a.natAbs < p) : ¬ (p : ℤ) ∣ a := by
  intro h
  have h' : p ∣ a.natAbs := Int.natCast_dvd.mp h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h'
  omega

lemma exists_local_exponent_split (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (κ : RectangleRepresentation ι) (D W : ℕ)
    (P₀ : Prop)
    (hL : κ.IsAdmissible12 W) (hp : W < p) (h₀ : κ.kind ≠ 1 → P₀) :
    ∃ N δ : ℕ, N + δ = κ.sideLength2 D W ∧ AdmissibleRescalingExponents p D W κ.e (if κ.kind = 2 then 1 else 0) N ∧
      (δ = 1 ∧ (if κ.kind = 2 then 1 else 0) = 0 ∨ δ = 0 ∧ P₀) ∧
      N ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
  obtain ⟨hW, he, hi⟩ := hL
  have hk : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hk κ.kind with h | h | h
  · refine ⟨0, 0, ?_, Or.inl ⟨he h, by simp [h], rfl⟩,
        Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [RectangleRepresentation.sideLength2, h]
  · refine ⟨D + 2 * ∑ l, (κ.e l).natAbs, 1, ?_, Or.inr (Or.inl ⟨⟨κ.i₀, ?_⟩, by simp [h], rfl⟩),
      Or.inl ⟨rfl, by simp [h]⟩, by omega⟩
    · simp [RectangleRepresentation.sideLength2, h]
    · exact not_dvd_of_nat_abs_lt (hi h) (lt_of_le_of_lt (hW κ.i₀) hp)
  · refine ⟨W + ∑ l, (κ.e l).natAbs, 0, ?_, Or.inr (Or.inr ⟨by simp [h], rfl⟩),
      Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [RectangleRepresentation.sideLength2, h]

end LocalStageCoefficientBound

open LocalStageCoefficientBound in
theorem local_stage_coefficient_bound : LocalStageCoefficientBound := by
  intro hL hW hM hD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f I hC hΓ
      hk hCells6 hI
  obtain ⟨hxu, -, hFSpec⟩ := hC.admissibleScale_weightTarget.2 f
  obtain ⟨hy0, -, -, -⟩ := hFSpec j
  have hsize := hC.size
  have hDegLt := hC.degree_lt
  have hShapeCondition := hC.cut_parameter_bounds.2.2.2.1 f
  obtain ⟨N, δ, hExponentSplit, hExponentAux, hδ, hN⟩ := exists_local_exponent_split p (P.shape f) D W _ hShapeCondition
      (by have := hC.genusLt; omega) hy0
  have hsum : ∑ l, ((P.shape f).e l).natAbs ≤ (s + r) * W := by
    calc ∑ l, ((P.shape f).e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W :=
          Finset.sum_le_sum fun l _ => hShapeCondition.1 l
      _ = (s + r) * W := by simp
  have hMulLe : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hSumMulLeSq : (s + r) * (D + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hCubeExpand : (g + 1) ^ 3 = g * (g * g) + 3 * (g * g) + 3 * g + 1 := by ring
  have hgg : 2 * g ≤ g * (g * g) + 3 := by
    rcases Nat.lt_or_ge g 2 with h | h
    · interval_cases g <;> simp
    · nlinarith [Nat.mul_le_mul h h]
  rw [hCubeExpand] at hk
  have hQ : Q ∈ weightAtMost p _ K 1 k := by
    refine hD p m K _ Q k fun b hb => ?_
    calc ∑ l, slotDegree p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.modelData4.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have hShapeBound2 := hM p m K _ Q D _ k (P.shape f).e _ N (by omega) (hC.modelData4.2.2.2 _ _ N hExponentAux)
  have hu := (hC.units.2.1 (P.shape f).real).1
  have hinv : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 := by
    obtain ⟨a', ha', -⟩ := hu.2
    exact Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ ha')
  have hScaledEq : ∀ l a, z.u (P.shape f).real * P.chart2 z j f l a = z.x l *
      (z.u (P.shape f).real * z.y j f (some l, a) + ((P.shape f).e l : WittVector p S) * z.y j f
          (none, a)) := by
    intro l a
    simp only [Wiring.chart2]
    linear_combination (z.x l * ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) * hinv
  have hJoinShiftedUnit := hW p m Γ θ' D k g _ N δ K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q (P.shape f).e z.x
      (z.u' f) (z.t f)
    (z.u (P.shape f).real) (z.y j f) (P.chart2 z j f) w 𝔅 I hΓ
        (by simp only [Fintype.card_sum, Fintype.card_fin]; split_ifs <;> omega) hQ hShapeBound2 hδ
    (fun l => (hxu l).2) (fun l => (hxu l).1) hScaledEq hu (fun l => hC.units.1 l)
    (fun i => hC.elements.2.2 (some j) f (Sum.inl (Sum.inr i))) hCells6 hI
  rw [hExponentSplit] at hJoinShiftedUnit
  refine SetLike.le_def.mp (sup_le_sup_right (mul_le_mul_right ?_ _) _) hJoinShiftedUnit
  have hsub := (hL p K (m + 1) _ S (P.variableAssignment z (some j) f)).2.2.2.2.2.2.2 _
    (Sum.elim (Sum.elim (fun o : Option (Fin s ⊕ Fin r) => o.elim (z.u (P.shape f).real) (z.u' f))
        (z.t f))
      (z.y j f)) 1 ((k + 2) ^ 10 : ℕ) fun l => by
        rw [Nat.cast_one]; exact (hL p K (m + 1) _ S (P.variableAssignment z (some j) f)).2.2.2.1 (Sum.inl l)
  simpa using hsub

end ArithmeticCore.FixedDegree2

end
