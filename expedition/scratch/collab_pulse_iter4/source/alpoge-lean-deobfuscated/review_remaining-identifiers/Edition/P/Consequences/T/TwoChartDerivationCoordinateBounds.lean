/- Reading edition
Constructs bounded multiplication and derivation data at t and t⁻¹, then combines
coordinate estimates with growth inequalities to obtain bounds using three iterations.
-/

module
public import P.Consequences.L.LocalAuxiliaryFunctionBoundStatements
import P.Consequences.B.BoundedDifferentialBasisExpansionsPart2
import P.Consequences.N.NormalizedHeightsAndPrimeSupport
import P.Arithmetic.I.IntegralClosureAtInfinity

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds
open ArithmeticResults.Curves2.DifferentialBasisExpansions

section Instances
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

omit [NumberField F] in
private theorem IntegralBasisData.polynomial_coeff_eq_zero (𝓑 : IntegralBasisData F K) (p : Fin (𝓑.m + 1) → F[X])
    (hp : ∑ a, aeval 𝓑.t (p a) * 𝓑.ω a = 0) (a : Fin (𝓑.m + 1)) : p a = 0 := by
  have hgen : ∀ r : F[X], algebraMap F⟮𝓑.t⟯ K (aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) r) =
      aeval 𝓑.t r := by
    intro r
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hli := Fintype.linearIndependent_iff.mp 𝓑.ω.linearIndependent
    (fun a => aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (p a)) (by
      simp only [Algebra.smul_def, hgen]
      exact hp) a
  have h0 : aeval 𝓑.t (p a) = 0 := by rw [← hgen, hli, map_zero]
  by_contra hNonzero
  exact 𝓑.transcendental ⟨p a, hNonzero, h0⟩

omit [NumberField F] in
private theorem IntegralBasisData.inv_chart_polynomial_coeff_eq_zero (𝓑 : IntegralBasisData F K) (p : Fin (𝓑.m + 1) → F[X])
    (hp : ∑ a, aeval 𝓑.t⁻¹ (p a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) = 0) (a : Fin (𝓑.m + 1)) :
    p a = 0 := by
  have htNeZero13 : 𝓑.t ≠ 0 := ArithmeticCore.HankelDeterminantsAndCurves.IntegralClosureAtInfinity.ne_zero_of_transcendental 𝓑.transcendental
  let r : Fin (𝓑.m + 1) → F⟮𝓑.t⟯ := fun a =>
    aeval (ArithmeticCore.HankelDeterminantsAndCurves.IntegralClosureAtInfinity.inverseGenerator (k := F) 𝓑.t) (p a) /
      IntermediateField.AdjoinSimple.gen F 𝓑.t ^ 𝓑.d a
  have hr : ∀ a, algebraMap F⟮𝓑.t⟯ K (r a) = aeval 𝓑.t⁻¹ (p a) / 𝓑.t ^ 𝓑.d a := by
    intro a
    simp only [r, map_div₀, map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← ArithmeticCore.HankelDeterminantsAndCurves.IntegralClosureAtInfinity.coe_aeval_inverse_generator]
    rfl
  have hli := Fintype.linearIndependent_iff.mp 𝓑.ω.linearIndependent r (by
    simp only [Algebra.smul_def, hr]
    rw [← hp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]) a
  have h0 : aeval 𝓑.t⁻¹ (p a) = 0 := by
    have := hr a
    rw [hli, map_zero] at this
    exact (div_eq_zero_iff.mp this.symm).resolve_right (pow_ne_zero _ htNeZero13)
  by_contra hNonzero
  exact ArithmeticCore.HankelDeterminantsAndCurves.IntegralClosureAtInfinity.transcendental_inv 𝓑.transcendental ⟨p a, hNonzero, h0⟩

private def IntegralBasisData.reflectedTable (𝓑 : IntegralBasisData F K) (l l' a : Fin (𝓑.m + 1)) : F[X] :=
  reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a)

omit [NumberField F] in
private theorem IntegralBasisData.scaled_basis_mul_eq (𝓑 : IntegralBasisData F K) (l l' : Fin (𝓑.m + 1)) :
    𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.ω l' / 𝓑.t ^ 𝓑.d l') =
      ∑ a, aeval 𝓑.t⁻¹ (𝓑.reflectedTable l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have htNeZero13 : 𝓑.t ≠ 0 := ArithmeticCore.HankelDeterminantsAndCurves.IntegralClosureAtInfinity.ne_zero_of_transcendental 𝓑.transcendental
  have hReflectedTableMulEq : ∀ a, aeval 𝓑.t⁻¹ (𝓑.reflectedTable l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) =
      aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a / 𝓑.t ^ (𝓑.d l + 𝓑.d l') := by
    intro a
    by_cases hT : 𝓑.table l l' a = 0
    · simp [IntegralBasisData.reflectedTable, hT]
    have hle := 𝓑.tableIntegral l l' a hT
    have key := ArithmeticCore.HankelDeterminantsAndCurves.IntegralClosureAtInfinity.aeval_reflect_inv htNeZero13
      (N := 𝓑.d l + 𝓑.d l' - 𝓑.d a) (p := 𝓑.table l l' a) (by omega)
    have hPowSplit : 𝓑.t ^ (𝓑.d l + 𝓑.d l') = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
      rw [← pow_add]
      congr 1
      omega
    have hReflectedTableEvalEq : aeval 𝓑.t⁻¹ (𝓑.reflectedTable l l' a) =
        aeval 𝓑.t (𝓑.table l l' a) / 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) :=
      eq_div_of_mul_eq (pow_ne_zero _ htNeZero13) key
    rw [hReflectedTableEvalEq, hPowSplit]
    field_simp
  rw [Finset.sum_congr rfl fun a _ => hReflectedTableMulEq a, ← Finset.sum_div, ← 𝓑.mul_eq, pow_add]
  field_simp

private theorem IntegralBasisData.reflected_table_bound (𝓑 : IntegralBasisData F K) {n : ℕ} {h : ℝ} (l l' a : Fin (𝓑.m + 1))
    (hp : PolynomialBound2 n h (𝓑.table l l' a)) (hd : 𝓑.d l + 𝓑.d l' ≤ n) :
    PolynomialBound2 n h (𝓑.reflectedTable l l' a) := by
  refine ⟨natDegree_reflect_le.trans (max_le (by omega) hp.1), fun j => ?_⟩
  rw [IntegralBasisData.reflectedTable, coeff_reflect]
  exact hp.2 _

omit [NumberField F] in
private theorem IntegralBasisData.scaled_derivation_inv_parameter (𝓑 : IntegralBasisData F K) :
    ((𝓑.t ^ 2) • 𝓑.D) 𝓑.t⁻¹ = algebraMap F K (-1) := by
  have htNeZero13 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have h := 𝓑.D.leibniz_inv 𝓑.t
  rw [Derivation.smul_apply, h, 𝓑.hTrans4, smul_eq_mul]
  simp only [map_neg, map_one, smul_eq_mul, mul_one]
  field_simp

omit [NumberField F] in
private theorem IntegralBasisData.scaled_wronskian_eq (𝓑 : IntegralBasisData F K) (a b : 𝓑.Index2) :
    𝓑.t ^ 6 * 𝓑.wronskian2 a b = 𝓑.t ^ 2 * 𝓑.s a * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s b) -
      𝓑.t ^ 2 * 𝓑.s b * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s a) := by
  simp only [Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, Derivation.leibniz_pow,
    𝓑.hTrans4, IntegralBasisData.wronskian2]
  ring

private def IntegralBasisData.parameterChartData (𝓑 : IntegralBasisData F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : PolynomialBound2 n (c * A) q) (hTableBound3 : ∀ l l' a, PolynomialBound2 n (c * A) (𝓑.table l l' a))
    (hRowCond : ∀ i, 𝓑.BoundedBasisRepr n (c * A) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.derivativeGenerator i)) :
    DifferentialBasisData2 F K (𝓑.m + 1) n c A where
  x := 𝓑.t
  b l := 𝓑.ω l
  T := 𝓑.table
  δ := 𝓑.D
  ε := 1
  Q := q
  e i a := (hRowCond i).choose a ()
  indep := 𝓑.polynomial_coeff_eq_zero
  mul_eq := 𝓑.mul_eq
  derivOne := by rw [𝓑.hTrans4, map_one]
  ε_eq := Or.inl rfl
  frobeniusScale_ne_zero := hq
  evalExpand i := by
    have h := (hRowCond i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    exact h
  hTableBound2 := hTableBound3
  hQBound28 := hqs
  hEntryBound10 i a := (hRowCond i).choose_spec.1 a ()

private def IntegralBasisData.inverseChartData (𝓑 : IntegralBasisData F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : PolynomialBound2 n (c * A) q) (hTableBound3 : ∀ l l' a, PolynomialBound2 n (c * A) (𝓑.reflectedTable l l' a))
    (hRowCond : ∀ i, 𝓑.InverseGridExtension n (c * A) (fun _ : Unit => (1 : K))
      (aeval 𝓑.t⁻¹ q * 𝓑.inverseChartDerivativeGenerator i)) :
    DifferentialBasisData2 F K (𝓑.m + 1) n c A where
  x := 𝓑.t⁻¹
  b l := 𝓑.ω l / 𝓑.t ^ 𝓑.d l
  T := 𝓑.reflectedTable
  δ := (𝓑.t ^ 2) • 𝓑.D
  ε := -1
  Q := q
  e i a := (hRowCond i).choose a ()
  indep := 𝓑.inv_chart_polynomial_coeff_eq_zero
  mul_eq := 𝓑.scaled_basis_mul_eq
  derivOne := 𝓑.scaled_derivation_inv_parameter
  ε_eq := Or.inr rfl
  frobeniusScale_ne_zero := hq
  evalExpand i := by
    have h := (hRowCond i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    rw [← h]
    cases i <;> simp [IntegralBasisData.inverseChartDerivativeGenerator, Derivation.smul_apply, smul_eq_mul]
  hTableBound2 := hTableBound3
  hQBound28 := hqs
  hEntryBound10 i a := (hRowCond i).choose_spec.1 a ()

end Instances

private theorem coordinate_size_lt_second_iterate (G : ℕ → ℕ) (hG : Good G) {g M : ℕ} (hg : 1 ≤ g) (hM : M ≤ g) :
    expansionDegreeBound M (G g) (G g) + 1 ≤ G^[2] g := by
  have h2 : G^[2] g = G (G g) := rfl
  rw [h2, expansionDegreeBound]
  set B := G g with hB
  have hgB : (g + 2) ^ (g + 2) ≤ B := hG.2 g
  have hTwentySevenLeB : 27 ≤ B := by
    have h1 : 3 ^ 3 ≤ 3 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ (g + 2) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    have : (3 : ℕ) ^ 3 = 27 := by norm_num
    omega
  have hgLeB : g ≤ B := by
    have : g < (g + 2) ^ (g + 2) := by
      calc g < g + 2 := by omega
        _ = (g + 2) ^ 1 := (pow_one _).symm
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlt : (M + B + B + 2) ^ 20 < (3 * (B + 2)) ^ 20 :=
    Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h3 : (3 : ℕ) ^ 20 ≤ (B + 2) ^ 9 := by
    calc (3 : ℕ) ^ 20 ≤ 29 ^ 9 := by norm_num
      _ ≤ (B + 2) ^ 9 := Nat.pow_le_pow_left (by omega) _
  have h4 : (B + 2) ^ 29 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc (M + B + B + 2) ^ 20 + 1 ≤ (3 * (B + 2)) ^ 20 := hlt
    _ = 3 ^ 20 * (B + 2) ^ 20 := by rw [mul_pow]
    _ ≤ (B + 2) ^ 9 * (B + 2) ^ 20 := Nat.mul_le_mul_right _ h3
    _ = (B + 2) ^ 29 := by rw [← pow_add]
    _ ≤ (B + 2) ^ (B + 2) := h4
    _ ≤ G B := hG.2 B

private theorem height_factor_le_third_iterate (G : ℕ → ℕ) (hG : Good G) {g Z : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hDataZ : Z + 1 ≤ G^[2] g) :
    (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A) ≤ (G^[3] g : ℝ) * A := by
  have h3 : G^[3] g = G (G^[2] g) := Function.iterate_succ_apply' G 2 g
  set G2 := G^[2] g
  have hPowMulLeThirdIterate : (Z + 2) ^ (Z + 2) * (Z + 1) ≤ G^[3] g := by
    rw [h3]
    calc (Z + 2) ^ (Z + 2) * (Z + 1) ≤ (Z + 2) ^ (Z + 2) * (Z + 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (Z + 2) ^ (Z + 3) := by rw [← pow_succ]
      _ ≤ (G2 + 2) ^ (Z + 3) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G2 + 2) ^ (G2 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G G2 := hG.2 G2
  have hRealPowMulLeThirdIterate : (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1) ≤ (G^[3] g : ℝ) := by
    exact_mod_cast hPowMulLeThirdIterate
  have hpos : (0 : ℝ) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) := by positivity
  have hOneAddMulLe : 1 + (Z : ℝ) * A ≤ ((Z : ℝ) + 1) * A := by nlinarith
  calc (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A)
      ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (((Z : ℝ) + 1) * A) := mul_le_mul_of_nonneg_left hOneAddMulLe hpos
    _ = ((((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1)) * A := by ring
    _ ≤ (G^[3] g : ℝ) * A := mul_le_mul_of_nonneg_right hRealPowMulLeThirdIterate (by linarith)

private theorem BoundedBasisExpansion.exists_bounded_coeffs_repr {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {x : K} {M : ℕ} {b : Fin M → K} {n : ℕ} {h : ℝ} {f : K}
    (hf : BoundedBasisExpansion F x b n h (fun _ : Unit => (1 : K)) f) :
    ∃ p : Fin M → F[X], (∀ a, PolynomialBound2 n h (p a)) ∧ f = ∑ a, aeval x (p a) * b a := by
  obtain ⟨c, hc, rfl⟩ := hf
  exact ⟨fun a => c a (), fun a => hc a (), by simp⟩

public theorem two_chart_bounds_of_coordinate_bounds : ExpansionBoundsFromDenominators := by
  intro hGrowthProperties hBoundsAux hS G hG hCD F K _ _ _ _ 𝓑 P y g H hs a b
  have hH : 0 ≤ H := by
    refine le_trans ?_ hs.height_le
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg _
  have hA : (1 : ℝ) ≤ 1 + H := by linarith
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hs.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]; exact hs.degree.1
  have hg : 1 ≤ g := le_trans (Nat.le_add_left 1 _) hm
  have hPowLeG : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ hPowLeG
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hOneLeGReal : (1 : ℝ) ≤ (G g : ℝ) := by exact_mod_cast (by omega : 1 ≤ G g)
  obtain ⟨q, q', hq, hq', hqBound, hqPrimeBound, hqc, hRowCond, hExpansions⟩ := hCD F K 𝓑 P y g H hs
  have hsq : PolynomialBound2 (G g) (G g * (1 + H)) q := ⟨hqBound, fun j => (hqc j).1⟩
  have hqPrimePolyBound : PolynomialBound2 (G g) (G g * (1 + H)) q' := ⟨hqPrimeBound, fun j => (hqc j).2⟩
  have hHLeScaled : H ≤ (G g : ℝ) * (1 + H) := by nlinarith
  have hTableBound3 : ∀ l l' a, PolynomialBound2 (G g) (G g * (1 + H)) (𝓑.table l l' a) := by
    intro l l' a
    refine ⟨?_, fun j => (hs.table l l' a j).trans hHLeScaled⟩
    by_cases h0 : 𝓑.table l l' a = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · have := 𝓑.tableIntegral l l' a h0
      have := hs.hSuccDegreeLePow l; have := hs.hSuccDegreeLePow l'
      omega
  have hTableHeight2 : ∀ l l' a, PolynomialBound2 (G g) (G g * (1 + H)) (𝓑.reflectedTable l l' a) := by
    intro l l' a
    refine 𝓑.reflected_table_bound l l' a (hTableBound3 l l' a) ?_
    have := hs.hSuccDegreeLePow l; have := hs.hSuccDegreeLePow l'
    omega
  set 𝓒 := 𝓑.parameterChartData (G g) (G g) (1 + H) q hq hsq hTableBound3 (fun i => (hRowCond i).1) with hCDef5
  set boundedData := 𝓑.inverseChartData (G g) (G g) (1 + H) q' hq' hqPrimePolyBound hTableHeight2 (fun i => (hRowCond i).2)
    with hDataEq2
  set Z := expansionDegreeBound (𝓑.m + 1) (G g) (G g) with hDataZ
  have hSuccLeSecondIterate : Z + 1 ≤ G^[2] g := coordinate_size_lt_second_iterate G hG hg hm
  have hZLeThirdIterate : Z ≤ G^[3] g := by
    have := (hGrowthProperties G hG).2.2.2.1 2 3 g g (by norm_num) le_rfl
    omega
  have hC := height_factor_le_third_iterate G hG hA hSuccLeSecondIterate
  have hM : 0 < 𝓑.m + 1 := Nat.succ_pos _
  obtain ⟨fa, hfa3, hfa'⟩ := BoundedBasisExpansion.exists_bounded_coeffs_repr (hExpansions a).1
  obtain ⟨fb, hfb, hfbSpec⟩ := BoundedBasisExpansion.exists_bounded_coeffs_repr (hExpansions b).1
  obtain ⟨ga, hga, hgaSpec⟩ := BoundedBasisExpansion.exists_bounded_coeffs_repr (hExpansions a).2
  obtain ⟨gb, hgb, hgbSpec⟩ := BoundedBasisExpansion.exists_bounded_coeffs_repr (hExpansions b).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (𝓒.bounded_expansion_of_exists hS hA hM (𝓑.s a) fa hfa' hfa3 (hBoundsAux F K 𝓑 P y g H hs a b).1).mono hZLeThirdIterate hC
  · exact (boundedData.bounded_expansion_of_exists hS hA hM (𝓑.t ^ 2 * 𝓑.s a) ga hgaSpec hga
      (hBoundsAux F K 𝓑 P y g H hs a b).2.1).mono hZLeThirdIterate hC
  · exact (𝓒.bounded_wronskian_expansion_of_exists hS hA hM (𝓑.s a) (𝓑.s b) fa fb hfa' hfbSpec hfa3 hfb
      (hBoundsAux F K 𝓑 P y g H hs a b).2.2.1).mono hZLeThirdIterate hC
  · rw [𝓑.scaled_wronskian_eq a b]
    have h4 := (hBoundsAux F K 𝓑 P y g H hs a b).2.2.2
    rw [𝓑.scaled_wronskian_eq a b] at h4
    exact (boundedData.bounded_wronskian_expansion_of_exists hS hA hM (𝓑.t ^ 2 * 𝓑.s a) (𝓑.t ^ 2 * 𝓑.s b) ga gb hgaSpec hgbSpec hga hgb
      h4).mono hZLeThirdIterate hC

end ArithmeticResults.Curves2
