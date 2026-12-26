/- Reading edition
Places evaluated Witt monomials of small weighted index in the scaled
filtration. Integer bounds and a unit decomposition yield the beta estimate.
Bounds on adjugate entries and the determinant control the inverse.
-/

import P.Arithmetic.W.WittStageCoefficientBoundReductions
import P.Arithmetic.W.WittSpanBoundsAndChartTail
import P.Vojta.P.ProductBoundForGrowthIterates

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound weightedSpanLawsStatement)
open ArithmeticCore.FixedDegree2.WittSpanCalculus

namespace StageBetaBoundReduction

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem mul_mem_submodule_mul_filtration (hL : weightedSpanLawsStatement) (w : η → WittVector p S) (𝔅 : Submodule K S) {a b : ℝ}
    {y y' : S}
    (hy : y ∈ 𝔅 * evalSpace p K (m + 1) w a) (hy' : y' ∈ evalSpace p K (m + 1) w b) :
    y * y' ∈ 𝔅 * evalSpace p K (m + 1) w (a + b) := by
  have h := Submodule.mul_mem_mul hy hy'
  rw [mul_assoc] at h
  refine (Submodule.mul_le.2 fun c hc d hd => Submodule.mul_mem_mul hc ?_) h
  exact (Submodule.mul_le.2 fun c hc d hd => mul_mem_filtration hL w hc hd) hd

theorem ev_monomial_mem_filtration (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {α β : Type} {c : ℕ}
    (a : Matrix α β (WittVector p S)) (ha : ∀ i k, WittWeightBound p K (m + 1) w c (a i k))
    (b : WittMultiIndex fun _ : α × β => m + 1) :
    ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ evalSpace p K (m + 1) w
      ((c : ℝ) * (Finsupp.weight (fun v : CoordIndex (fun _ : α × β => m + 1) => p ^ v.1.2) b : ℕ) /
          p ^ m) := by
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := hL p K (m + 1) η S w
  have hMemSpan := SegmentBlockMatrixTransfer.finsupp_prod_pow_mem_filtration (evalSpace p K (m + 1) w) h1 hmul
    (fun v : CoordIndex (fun _ : α × β => m + 1) => (a v.1.1.1 v.1.1.2).coeff v.1.2)
    (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
  have hEvMonomial : ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) =
      b.prod fun v e => (a v.1.1.1 v.1.1.2).coeff v.1.2 ^ e := by
    simp [ev, aeval_monomial]
  rw [hEvMonomial]
  refine hmono (le_of_eq ?_) hMemSpan
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

omit [Fact p.Prime] in
theorem weight_eq_sum_fintype {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (b : WittMultiIndex fun _ : κ × μ => m + 1) (I : WittMultiIndex fun _ : μ => m + 1)
    (hcol : ∀ k, ∑ i, slotDegree p b (i, k) = slotDegree p I k) :
    Finsupp.weight (fun v : CoordIndex (fun _ : κ × μ => m + 1) => p ^ v.1.2) b =
      Finsupp.weight (fun v : CoordIndex (fun _ : μ => m + 1) => p ^ v.1.2) I := by
  rw [← SegmentBlockMatrixTransfer.weighted_sum_eq_indexWeight, ← SegmentBlockMatrixTransfer.weighted_sum_eq_indexWeight, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => hcol k

theorem monomial_mem_filtration_of_index_lt {Γ θ : ℕ} (hL : weightedSpanLawsStatement) (hΓ : 2 * m + 2 ≤ Γ)
    (w : η → WittVector p S)
    {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {c : ℕ}
    (a : Matrix κ μ (WittVector p S)) (ha : ∀ i k, WittWeightBound p K (m + 1) w c (a i k))
    (b : WittMultiIndex fun _ : κ × μ => m + 1)
    (I : WittMultiIndex fun _ : μ => m + 1) (hcol : ∀ k, ∑ i, slotDegree p b (i, k) = slotDegree p I k)
    (hI : index p m Γ I < θ * p ^ m) :
    ev K (fun _ : κ × μ => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ evalSpace p K (m + 1) w
        ((c * θ : ℕ) : ℝ) := by
  refine eval_space_monotone hL w ?_ (ev_monomial_mem_filtration hL w a ha b)
  have hW := SegmentBlockMatrixTransfer.witt_weight_le_index (p := p) (m := m) (Γ := Γ) (by omega) I
  rw [weight_eq_sum_fintype b I hcol]
  have hle : (Finsupp.weight (fun v : CoordIndex (fun _ : μ => m + 1) => p ^ v.1.2) I : ℝ) ≤
      θ * p ^ m := by
    exact_mod_cast (by omega : Finsupp.weight (fun v : CoordIndex (fun _ : μ => m + 1) => p ^ v.1.2) I ≤
                         θ * p ^ m)
  have hpos : (0 : ℝ) < p ^ m := by have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
                                    positivity
  rw [div_le_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
  push_cast
  linarith

theorem segmentPoint_coeff_mem_of_index_lt (hL : weightedSpanLawsStatement) (lin : LinearSubstitutionCoeffFormula) {Γ θ c : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    {ι μ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] (Q : WittCoordinatePolynomial K (m + 1) ι) (x : CoordinateFamily p ι S)
    (ν : Matrix ι μ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
    (hν : ∀ l i, WittWeightBound p K (m + 1) w c (ν l i)) (affine_height_le_projection_add_const : ActiveKeysBounded p m Γ θ x Q 𝔅)
    (I : WittMultiIndex fun _ : μ => m + 1)
    (hI : index p m Γ I < θ * p ^ m) :
    (segmentPoint p m x ν Q).coeff I ∈ 𝔅 * evalSpace p K (m + 1) w ((c * θ : ℕ) : ℝ) := by
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K ι μ (by omega)
  rw [(hM' S ν I).2 x Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨-, hcol, hidx⟩ := hM I' I b hb
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (affine_height_le_projection_add_const I' (by omega))
    (monomial_mem_filtration_of_index_lt hL hΓ w ν hν b I hcol hI))

theorem exists_decomp_mul_of_unit_identities {A : Type} [CommRing A] [Algebra K A] {E₁ E₂ EThree : Submodule K A}
    {U V U' V' X Y β C N : A}
    (hU : U * U' = 1) (hV : V * V' = 1) (hXY : X * Y = β * U * V)
    (hC : U * C ∈ Submodule.span K {X} * E₁ ⊔ EThree) (hN : V * N ∈ Submodule.span K {Y} * E₂) :
    ∃ e₁ ∈ E₁, ∃ e₂ ∈ E₂, ∃ b ∈ EThree, C * N = β * (e₁ * e₂) + b * (U' * N) := by
  obtain ⟨y, hy, b, hb, hyb⟩ := Submodule.mem_sup.1 hC
  obtain ⟨e₁, he₁, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨e₂, he₂, he⟩ := Submodule.mem_span_singleton_mul.1 hN
  refine ⟨e₁, he₁, e₂, he₂, b, hb, ?_⟩
  linear_combination (-U' * N) * hyb - C * N * hU - U' * X * e₁ * N * hV - U' * X * e₁ * V' * he +
    U' * V' * e₁ * e₂ * hXY + β * e₁ * e₂ * V * V' * hU + β * e₁ * e₂ * hV

theorem admissible_kind_bound {ι : Type} [Fintype ι] (κ : RectangleRepresentation ι) {D W : ℕ} (h : κ.IsAdmissible12 W) :
    κ.sideLength2 D W ≤ D + 1 + W + 3 * (Fintype.card ι * W) := by
  have hs : ∑ l, (κ.e l).natAbs ≤ Fintype.card ι * W := by
    calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : ι, W := Finset.sum_le_sum fun l _ => h.1 l
      _ = Fintype.card ι * W := by simp
  have hk : ∀ i : Fin 3, ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] i ≤
      D + 1 + W + 3 * ∑ l, (κ.e l).natAbs := by
    intro i
    fin_cases i <;> simp <;> omega
  unfold RectangleRepresentation.sideLength2
  exact (hk κ.kind).trans (by omega)

theorem three_mul_sq_le_four_mul_cube {a : ℕ} (h1 : 1 ≤ a) : 3 * (a * a) ≤ 4 * a ^ 3 := by
  have : a * a * 1 ≤ a * a * a := Nat.mul_le_mul_left _ h1
  calc 3 * (a * a) = 3 * (a * a * 1) := by ring
    _ ≤ 3 * (a * a * a) := Nat.mul_le_mul_left _ this
    _ ≤ 4 * a ^ 3 := by ring_nf; omega

theorem four_mul_cube_le_pow_five_le_pow_ten {a : ℕ} (h2 : 2 ≤ a) : 4 * a ^ 3 ≤ a ^ 5 ∧ a ^ 5 ≤ a ^ 10 := by
  refine ⟨?_, Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  have : 4 ≤ a ^ 2 := by nlinarith
  calc 4 * a ^ 3 ≤ a ^ 2 * a ^ 3 := Nat.mul_le_mul_right _ this
    _ = a ^ 5 := by ring

end StageBetaBoundReduction

open StageBetaBoundReduction in
theorem stage_beta_bound_reduction : StageBetaBoundReduction := by
  intro hL lin wittVariables hBlockSumDegreeLower hDomainAux hCReal hCD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f
      I hC hΓ hk hChain21 hB
    hI hRow4 hIdealMem
  obtain ⟨-, -, -, hCSpec, hσ, -⟩ := hC.cut_parameter_bounds
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨hxE, -, hE⟩ := hC.elements
  obtain ⟨-, hMemAll⟩ := hC.admissibleScale_weightTarget
  obtain ⟨-, -, hfEq⟩ := hMemAll f
  obtain ⟨-, hfDeg, hfr, hβ⟩ := hfEq j
  obtain ⟨⟨-, u', huu', hu'⟩, ⟨hvUnit, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have hsize := hC.size
  have hDegLt := hC.degree_lt
  have hT : 1 ≤ T := by omega
  have hThetaLeK : θ' ≤ k := by omega
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  have hinv : Ring.inverse (z.u (P.shape f).real) = u' := by
    calc Ring.inverse (z.u (P.shape f).real) =
          Ring.inverse (z.u (P.shape f).real) * (z.u (P.shape f).real * u') := by
          rw [huu', mul_one]
      _ = u' := by rw [← mul_assoc, mul_comm (Ring.inverse _), hu, one_mul]
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, WittWeightBound p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have hASpan : ∀ i k, WittWeightBound p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact weighted_span_bound_mono7 hL w (by exact_mod_cast Nat.add_le_add_left
                                                 (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (weighted_span_bound_mul3 hL w (hb (i, k)) (weighted_span_bound_pow3 hL w hv' (P.σ j k)))
  have hPowMulPowOne : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.auxiliary z j = P.chart2 z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [Wiring.auxiliary, Wiring.chart2, Matrix.mul_apply, ha]
    calc z.x l * P.eventual_base_mem z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.eventual_base_mem z j l k) := by
          linear_combination (-(z.x l * P.eventual_base_mem z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.eventual_base_mem z j l k * hPowMulPowOne (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have hy : ∀ q, WittWeightBound p K (m + 1) w g (z.y j f q) := fun q => hE (some j) f (Sum.inl (Sum.inr q))
  have hch : ∀ l i, WittWeightBound p K (m + 1) w (g + (g + g) : ℕ) (P.chart2 z j f l i) := fun l i => by
    unfold Wiring.chart2
    rw [hinv]
    refine weighted_span_bound_mul3 hL w (hxE l).1 (weighted_span_bound_add3 hL w ?_ ?_)
    · exact weighted_span_bound_mono7 hL w (by exact_mod_cast Nat.le_add_right g g) (hy _)
    · have h := weighted_span_bound_mul3 hL w (weighted_span_bound_mul3 hL w (weighted_span_bound_int_cast3 (K := K) hL w 0 ((P.shape f).e l))
          (hy (none, i))) hu'
      simpa using h
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K (Fin (s + r)) (Fin (s + r)) (by omega)
  rw [hcol, (hM' S a I).1 _ z.x (P.chart2 z j f) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hbMem => ?_
  obtain ⟨hHeightLe, hSqLeNum, hidx⟩ := hM I' I b hbMem
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hN := monomial_mem_filtration_of_index_lt hL hΓ w a hASpan b I hSqLeNum hI
  have hGGLe : (g + g * g) * (θ' + 1) ≤ (g + k + 2) ^ 3 := by
    calc (g + g * g) * (θ' + 1) ≤ ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by nlinarith) (by omega)
      _ = (g + k + 2) ^ 3 := by ring
  have hK := four_mul_cube_le_pow_five_le_pow_ten (a := g + k + 2) (by omega)
  have hright : ∀ d : ℕ, d ≤ (g + k + 2) ^ 5 →
      (segmentPoint p m z.x (P.chart2 z j f) Q).coeff I' ∈ 𝔅 * evalSpace p K (m + 1) w (d : ℝ) →
      (segmentPoint p m z.x (P.chart2 z j f) Q).coeff I' * ev K _ (fun q => a q.1 q.2) (monomial b 1) ∈
        Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
          evalSpace p K (m + 1) (P.variableAssignment z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
        𝔅 * evalSpace p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ) := by
    intro d hd hdLow
    refine Submodule.mem_sup_right ?_
    have h := mul_mem_submodule_mul_filtration hL w 𝔅 hdLow hN
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (eval_space_monotone hL w ?_ hd')) h
    exact_mod_cast (by omega : d + (g + g * g) * (θ' + 1) ≤ 2 * (g + k + 2) ^ 10)
  have hsr : s + r ≤ g + k + 2 := by omega
  have hGLe : g ≤ g + k + 2 := by omega
  by_cases hlo : index p m Γ I' < θ' * p ^ m
  · refine hright _ ?_ (segmentPoint_coeff_mem_of_index_lt hL lin hΓ Q z.x (P.chart2 z j f) w 𝔅 hch hChain21 I' hlo)
    calc (g + (g + g)) * θ' ≤ (3 * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * ((g + k + 2) * (g + k + 2)) := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := three_mul_sq_le_four_mul_cube (by omega)
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases hUc : ∃ i, T * p ^ m ≤ slotDegree p I' i
  · obtain ⟨i, hi⟩ := hUc
    have hQ : Q ∈ weightAtMost p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        hDomainAux p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, slotDegree p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hC.modelData4.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hBLarge : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hC.exists_bounded_coeffs_det_ne_zero
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := wittVariables p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + (g + g)) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.chart2 z j f) w 𝔅 I' i (by omega)
          (by have := hC.genusLt; omega) hBLarge hQ hC.coeffBound17 hch hChain21 hI'
      (by rwa [Nat.sub_add_cancel hT])
    refine hright _ ?_ h
    calc (g + (g + g)) * ((s + r) * (D + 1)) ≤ (3 * (g + k + 2)) * ((g + k + 2) * (g + k + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hsr (by omega))
      _ = 3 * (g + k + 2) ^ 3 := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := by omega
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases hSumLt14 : ∑ i : Fin (s + r) with j.val ≤ i.val,
      slotDegree p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m
  · exact hright _ le_rfl (hCD p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f hC hΓ hk hChain21
        hB I' hI' hSumLt14)
  simp only [not_exists, not_le] at hUc
  have hCoeffNe : (z.v (P.shape f).real).coeff 0 ≠ 0 :=
      (isUnit_coeff_zero_of_isBoundedUnit ⟨hvUnit, v', hvv', hv'⟩).ne_zero
  have hTwiceWeight : 2 * Finsupp.weight (fun q : CoordIndex (fun _ : Fin (s + r) × Fin (s + r) => m + 1) =>
      q.1.2 * p ^ q.1.2) b <
      p ^ m := by
    have : (θ' + 1) * p ^ m = θ' * p ^ m + p ^ m := by ring
    omega
  have hBlockSumDegree := hBlockSumDegreeLower p m (s + r) j T (P.y j) (P.G j) (Finset.univ.sup (P.σ j)) K S
      (fun q => a q.1 q.2) (z.b j f)
    (z.v (P.shape f).real) (P.σ j) b hCoeffNe
        (fun q => by rw [ha]; linear_combination z.b j f q * hPowMulPowOne (P.σ j q.2))
    (fun q hq => hfDeg q hq) (fun k => Finset.le_sup (Finset.mem_univ k)) hTwiceWeight
        (fun i => by rw [hHeightLe i]; exact (hUc i).le)
    (fun k => by rw [hSqLeNum k]; exact hRow4 k) (by simp only [hHeightLe]; exact not_lt.1 hSumLt14)
        (by simp only [hSqLeNum]; exact hIdealMem)
  have hcc := hCReal p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I' hC hΓ hk hChain21 hI'
  have hXY : (∏ l, (z.x l).coeff 0) ^ (D * p ^ m) *
      (∏ i : Fin (s + r) with (j : ℕ) ≤ i.val,
          (z.b j f (i, i)).coeff 0) ^ ((T - 2 * P.y j - 1) * p ^ m) =
      (z.β (some j) f).coeff 0 ^ p ^ m *
          (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).sideLength2 D W * p ^ m) *
        (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) := by
    have h0 := congrArg (fun x => WittVector.constantCoeff x ^ p ^ m) hβ
    simp only [map_mul, map_pow, map_prod, WittVector.constantCoeff_apply] at h0
    rw [pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← h0, mul_pow, mul_pow]
  have hCoeffPow : (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).sideLength2 D W * p ^ m) *
      u'.coeff 0 ^ ((P.shape f).sideLength2 D W * p ^ m) = 1 := by
    rw [← mul_pow, coeff_zero_mul_eq_one_of_mul_eq_one huu', one_pow]
  have hV1 : (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) * v'.coeff
      0 ^ (P.G j * p ^ m) = 1 := by
    rw [← mul_pow, coeff_zero_mul_eq_one_of_mul_eq_one hvv', one_pow]
  obtain ⟨e₁, he₁, e₂, he₂, b₁, hb₁, heq⟩ := exists_decomp_mul_of_unit_identities hCoeffPow hV1 hXY hcc hBlockSumDegree
  rw [heq]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
    have hOptionCondition : ∀ o : Option (Fin (s + r) × Fin (s + r)),
        WittWeightBound p K (m + 1) (P.variableAssignment z (some j) f) ((1 : ℕ) : ℝ)
            (o.elim (z.v (P.shape f).real) (z.b j f)) := by
      intro o
      rcases o with _ | q
      · simpa [Wiring.variableAssignment] using weighted_span_bound_generator (K := K) (n := m + 1) hL (P.variableAssignment z (some j) f)
            (Sum.inr none)
      · simpa [Wiring.variableAssignment] using weighted_span_bound_generator (K := K) (n := m + 1) hL (P.variableAssignment z (some j) f)
            (Sum.inr (some q))
    have hLApplied := evaluatedFiltration_le_of_bounded hL (P.variableAssignment z (some j) f) _ hOptionCondition _ he₂
    refine eval_space_monotone hL _ ?_ (mul_mem_filtration hL _ he₁ hLApplied)
    have hSigmaJ := (hσ j).1
    have hSRTLe : (s + r) * T ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul hsr (by omega)
    have hsq := Nat.le_mul_self (g + k + 2)
    have h3 := three_mul_sq_le_four_mul_cube (a := g + k + 2) (by omega)
    have hPowTenLe : (k + 2) ^ 10 ≤ (g + k + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
    exact_mod_cast (by omega : (k + 2) ^ 10 + 1 * (P.G j + (s + r) * T) ≤ 2 * (g + k + 2) ^ 10)
  · have hu0 : u'.coeff 0 ∈ evalSpace p K (m + 1) w (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
        hu' 0 (by omega)
    have hU'' := pow_mem_evaluated_filtration hL w hu0 ((P.shape f).sideLength2 D W * p ^ m)
    have h := mul_mem_submodule_mul_filtration hL w 𝔅 hb₁ (mul_mem_filtration hL w hU'' hN)
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (eval_space_monotone hL w ?_ hd')) h
    have hShapeCard := admissible_kind_bound (P.shape f) (D := D) (hCSpec f)
    simp only [Fintype.card_sum, Fintype.card_fin] at hShapeCard
    have hpg : (P.shape f).sideLength2 D W * g ≤ 4 * (g + k + 2) ^ 3 := by
      have : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
      have hsq := Nat.le_mul_self (g + k + 2)
      have hgg : g * g ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul hGLe hGLe
      have h1 : (P.shape f).sideLength2 D W ≤ 4 * ((g + k + 2) * (g + k + 2)) := by omega
      calc (P.shape f).sideLength2 D W * g ≤ 4 * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
            Nat.mul_le_mul h1 hGLe
        _ = 4 * (g + k + 2) ^ 3 := by ring
    have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : (((P.shape f).sideLength2 D W * p ^ m : ℕ) : ℝ) * (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) =
        (((P.shape f).sideLength2 D W * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    have hPowThreeLeFive : (g + k + 2) ^ 3 ≤ (g + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hTwiceFifthLeTenth : 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 10 := by
      have h2 : 2 ≤ (g + k + 2) ^ 5 := le_trans (by norm_num)
          (Nat.pow_le_pow_left (by omega : 2 ≤ g + k + 2) 5)
      calc 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 5 * (g + k + 2) ^ 5 := Nat.mul_le_mul_right _ h2
        _ = (g + k + 2) ^ 10 := by ring
    exact_mod_cast (by omega :
      (g + k + 2) ^ 10 + ((P.shape f).sideLength2 D W * g + (g + g * g) * (θ' + 1)) ≤ 2 * (g + k + 2) ^ 10)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem weightedSpanBound_mono4 (h : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement) {c c' : ℝ} (hc : c ≤ c')
    {a : WittVector p S}
    (ha : WittWeightBound p K n w c a) : WittWeightBound p K n w c' a := by
  intro j hj
  exact (h p K n η S w).1 (by gcongr) (ha j hj)

private theorem weightedSpanBound_intCast (h : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement) (c : ℕ) (k : ℤ) :
    WittWeightBound p K n w (c : ℝ) (k : WittVector p S) :=
  weightedSpanBound_mono4 h (Nat.cast_nonneg c) ((h p K n η S w).2.2.2.2.1 k)

private theorem weightedSpanBound_sum3 (h : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, WittWeightBound p K n w (c : ℝ) (f i)) : WittWeightBound p K n w (c : ℝ) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using weightedSpanBound_intCast (K := K) (w := w) h c 0
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h p K n η S w).2.2.2.2.2.1 c _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))).1

private theorem weightedSpanBound_prod (h : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, WittWeightBound p K n w (c : ℝ) (f i)) :
    WittWeightBound p K n w ((u.card * c : ℕ) : ℝ) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using weightedSpanBound_intCast (K := K) (w := w) h 0 1
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (u.card + 1) * c =
        c + u.card * c by ring]
    exact (h p K n η S w).2.2.2.2.2.2.1 c (u.card * c) _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))

private theorem witt_span_bound_det (h : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, WittWeightBound p K n w (c : ℝ) (A a b)) :
    WittWeightBound p K n w ((Fintype.card ι * c : ℕ) : ℝ) A.det := by
  rw [Matrix.det_apply]
  refine weightedSpanBound_sum3 h _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have := (h p K n η S w).2.2.2.2.2.2.1 0 (Finset.univ.card * c) _ _
    (weightedSpanBound_intCast h 0 (Equiv.Perm.sign σ : ℤ))
    (weightedSpanBound_prod h Finset.univ (fun i => A (σ i) i) c fun i _ => hA _ _)
  rw [Finset.card_univ, zero_add] at this
  exact this

private theorem witt_span_bound_adjugate_entry (h : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, WittWeightBound p K n w (c : ℝ) (A a b))
    (i l : ι) :
    WittWeightBound p K n w ((Fintype.card ι * c : ℕ) : ℝ) (A.adjugate i l) := by
  rw [Matrix.adjugate_apply]
  refine witt_span_bound_det h _ c fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using weightedSpanBound_intCast (K := K) (w := w) h c 1
    · simpa using weightedSpanBound_intCast (K := K) (w := w) h c 0
  · exact hA a b
end

theorem stage_inverse_reduction : StageInverseReduction := by
  intro h p _ m D W T θ B e t g K S η _ _ _ _ s r φ P ρ Q z w j hc
  obtain ⟨hx, -, hUnitSpec⟩ := hc.units
  obtain ⟨hElements, -, -⟩ := hc.elements
  set F : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S) :=
    (P.eventual_base_mem z j).submatrix finSumFinEquiv.symm id with hF
  obtain ⟨-, δ, hδ, hDeltaSpec⟩ := (hUnitSpec j).1
  choose x' hx' hFamilyAt using fun l => (hx l).2
  have hC : P.auxiliary z j = Matrix.diagonal z.x * F.submatrix finSumFinEquiv id := by
    ext l k
    simp [Wiring.auxiliary, F, Matrix.diagonal_mul]
  have hxx : Matrix.diagonal (fun l => x' l * z.x l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [mul_comm, hx' l]
  have hxx' : Matrix.diagonal (fun l => z.x l * x' l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [hx' l]
  have hFormBound : ∀ a b, WittWeightBound p K (m + 1) w (g : ℝ) (F a b) := by
    intro a b
    simp only [F, Matrix.submatrix_apply, id, Wiring.eventual_base_mem]
    split_ifs
    · exact (hElements _).2 _
    · simpa using weightedSpanBound_intCast (K := K) (w := w) (n := m + 1) h g 1
    · simpa using weightedSpanBound_intCast (K := K) (w := w) (n := m + 1) h g 0
  have hsr : s + r ≤ g := by have := hc.size; omega
  refine ⟨(δ • F.adjugate).submatrix id finSumFinEquiv * Matrix.diagonal x', ?_, ?_, ?_⟩
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal x'),
        Matrix.diagonal_mul_diagonal, hxx,
      Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
          mul_comm, hδ,
      one_smul, Matrix.submatrix_id_id]
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (F.submatrix _ _),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, mul_comm, hδ, one_smul, Matrix.submatrix_one_equiv,
          Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, hxx']
  · intro i l
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul]
    have hadj := witt_span_bound_adjugate_entry (n := m + 1) h F g hFormBound i (finSumFinEquiv l)
    rw [Fintype.card_fin] at hadj
    have := (h p K (m + 1) η S w).2.2.2.2.2.2.1 _ g _ _
      ((h p K (m + 1) η S w).2.2.2.2.2.2.1 g _ _ _ hDeltaSpec hadj) (hFamilyAt l)
    refine weightedSpanBound_mono4 h ?_ this
    have : (s + r) * g ≤ g * g := Nat.mul_le_mul_right g hsr
    exact_mod_cast (by nlinarith : g + (s + r) * g + g ≤ (g + 2) ^ 3)

end ArithmeticCore.FixedDegree2

end
