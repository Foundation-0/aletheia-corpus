/- Reading edition
For a discrete valuation with uniformizer ϖ, bounds polynomial evaluations at integral
points and factors nonzero values at simple roots as ϖⁿ times unit ratios, using
Hensel-style correction of polynomials.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace SmoothPointUnitFactorization
open Polynomial IntermediateField
open scoped NNReal

section Core
variable {F : Type*} [Field F] (v : Valuation F ℝ≥0) (y : F)
  {O : Type*} [CommRing O] [IsLocalRing O] (ι : O →+* F) (ϖ : O)

structure DiscreteValuationData : Prop where
  le : ∀ c, v (ι c) ≤ 1
  unit : ∀ c, v (ι c) = 1 → IsUnit c
  pos : 0 < v (ι ϖ)
  lt : v (ι ϖ) < 1
  dvd : ∀ c, v (ι c) < 1 → ∃ d, c = ϖ * d

variable {v ι ϖ}

theorem DiscreteValuationData.norm_eval_le (h : DiscreteValuationData v ι ϖ) (hy : v y ≤ 1) (P : O[X]) : v (P.eval₂ ι y) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine Valuation.map_sum_le v fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (h.le _) (pow_le_one₀ zero_le hy)

theorem DiscreteValuationData.hLiftCongr (h : DiscreteValuationData v ι ϖ) {P Q : O[X]}
    (hPQ : P.map (IsLocalRing.residue O) = Q.map (IsLocalRing.residue O)) : ∃ D, P = Q + C ϖ * D := by
  have hmem : P - Q ∈ RingHom.ker (mapRingHom (IsLocalRing.residue O)) := by
    rw [RingHom.mem_ker, map_sub, coe_mapRingHom, hPQ, sub_self]
  rw [ker_mapRingHom, IsLocalRing.ker_residue] at hmem
  have hle : (IsLocalRing.maximalIdeal O).map (C : O →+* O[X]) ≤ Ideal.span {C ϖ} := by
    rw [Ideal.map_le_iff_le_comap]
    intro c hc
    have hc1 : v (ι c) < 1 :=
      lt_of_le_of_ne (h.le c) fun h1 => (IsLocalRing.mem_maximalIdeal _).mp hc (h.unit c h1)
    obtain ⟨d, rfl⟩ := h.dvd c hc1
    rw [Ideal.mem_comap, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨D, hD⟩ := Ideal.mem_span_singleton'.mp (hle hmem)
  exact ⟨D, by rw [mul_comm] at hD; rw [hD]; ring⟩

theorem DiscreteValuationData.exists_eval_mul_eq_uniformizer_mul (h : DiscreteValuationData v ι ϖ) (hy : v y ≤ 1) {f : O[X]} (hf : f.eval₂ ι y = 0)
    (hf' : v ((derivative f).eval₂ ι y) = 1) {a : O[X]} (ha : v (a.eval₂ ι y) < 1) :
    ∃ a₁ b₁ : O[X], v (b₁.eval₂ ι y) = 1 ∧ a.eval₂ ι y * b₁.eval₂ ι y = ι ϖ * a₁.eval₂ ι y := by
  classical
  have hsurj : Function.Surjective (Polynomial.map (IsLocalRing.residue O)) :=
    Polynomial.map_surjective _ IsLocalRing.residue_surjective
  set ρ := IsLocalRing.residue O
  have V := h.norm_eval_le y hy
  obtain ⟨g, hg⟩ := hsurj (EuclideanDomain.gcd (a.map ρ) (f.map ρ))
  obtain ⟨s, hs⟩ := hsurj (EuclideanDomain.gcdA (a.map ρ) (f.map ρ))
  obtain ⟨t, ht⟩ := hsurj (EuclideanDomain.gcdB (a.map ρ) (f.map ρ))
  obtain ⟨c', hc'⟩ := EuclideanDomain.gcd_dvd_left (a.map ρ) (f.map ρ)
  obtain ⟨q', hq'⟩ := EuclideanDomain.gcd_dvd_right (a.map ρ) (f.map ρ)
  obtain ⟨c, hc⟩ := hsurj c'
  obtain ⟨q, hq⟩ := hsurj q'
  obtain ⟨D₁, hD1⟩ := h.hLiftCongr (P := g) (Q := a * s + f * t) (by
    rw [hg, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hs, ht]
    exact EuclideanDomain.gcd_eq_gcd_ab _ _)
  obtain ⟨D₂, hD2⟩ := h.hLiftCongr (P := f) (Q := g * q) (by rw [Polynomial.map_mul, hg, hq]; exact hq')
  obtain ⟨D₃, hD3⟩ := h.hLiftCongr (P := a) (Q := g * c) (by rw [Polynomial.map_mul, hg, hc]; exact hc')
  have e₁ : g.eval₂ ι y = a.eval₂ ι y * s.eval₂ ι y + ι ϖ * D₁.eval₂ ι y := by
    rw [hD1]; simp [eval₂_add, eval₂_mul, hf]
  have e₂ : (derivative f).eval₂ ι y = (derivative g).eval₂ ι y * q.eval₂ ι y +
      g.eval₂ ι y * (derivative q).eval₂ ι y + ι ϖ * (derivative D₂).eval₂ ι y := by
    rw [hD2]; simp [derivative_mul, eval₂_add, eval₂_mul]
  have e₃ : g.eval₂ ι y * q.eval₂ ι y + ι ϖ * D₂.eval₂ ι y = 0 := by
    have := hf; rw [hD2] at this; simpa [eval₂_add, eval₂_mul] using this
  have e₄ : a.eval₂ ι y = g.eval₂ ι y * c.eval₂ ι y + ι ϖ * D₃.eval₂ ι y := by
    conv_lhs => rw [hD3]
    simp [eval₂_add, eval₂_mul]
  have hgLtOne : v (g.eval₂ ι y) < 1 := by
    rw [e₁]
    refine Valuation.map_add_lt v ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (V s)).trans_lt ha
    · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (V _)).trans_lt h.lt
  have hqEqOne : v (q.eval₂ ι y) = 1 := by
    refine le_antisymm (V q) (not_lt.mp fun hlt => ?_)
    have : v ((derivative f).eval₂ ι y) < 1 := by
      rw [e₂]
      refine Valuation.map_add_lt v (Valuation.map_add_lt v ?_ ?_) ?_
      · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (V _)).trans_lt hlt
      · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (V _)).trans_lt hgLtOne
      · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (V _)).trans_lt h.lt
    exact this.ne hf'
  refine ⟨D₃ * q - c * D₂, q, hqEqOne, ?_⟩
  simp only [eval₂_sub, eval₂_mul]
  linear_combination q.eval₂ ι y * e₄ + c.eval₂ ι y * e₃

theorem DiscreteValuationData.exists_uniformizer_pow_mul_unit_relation (h : DiscreteValuationData v ι ϖ) (hy : v y ≤ 1) {f : O[X]} (hf : f.eval₂ ι y = 0)
    (hf' : v ((derivative f).eval₂ ι y) = 1) (a : O[X]) (ha : a.eval₂ ι y ≠ 0) :
    ∃ (n : ℕ) (α β : O[X]), v (α.eval₂ ι y) = 1 ∧ v (β.eval₂ ι y) = 1 ∧
      a.eval₂ ι y * β.eval₂ ι y = ι ϖ ^ n * α.eval₂ ι y := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ((Valuation.pos_iff v).mpr ha) h.lt
  induction N generalizing a with
  | zero => exact absurd (h.norm_eval_le y hy a) (not_le.mpr (by simpa using hN))
  | succ N ih =>
    rcases (h.norm_eval_le y hy a).lt_or_eq with hlt | heq
    · obtain ⟨a₁, b₁, hb₁, e⟩ := h.exists_eval_mul_eq_uniformizer_mul y hy hf hf' hlt
      have h1 : v (a.eval₂ ι y) = v (ι ϖ) * v (a₁.eval₂ ι y) := by
        have := congrArg v e; rwa [map_mul, map_mul, hb₁, mul_one] at this
      have ha₁ : v (ι ϖ) ^ N < v (a₁.eval₂ ι y) := by
        rw [h1, pow_succ'] at hN
        exact lt_of_mul_lt_mul_left hN zero_le
      have haNe : a₁.eval₂ ι y ≠ 0 := by
        intro h0; rw [h0, map_zero] at ha₁; exact not_lt.mpr zero_le ha₁
      obtain ⟨n, α, β, hα, hβ, e'⟩ := ih a₁ haNe ha₁
      refine ⟨n + 1, α, b₁ * β, hα, by rw [eval₂_mul, map_mul, hb₁, hβ, one_mul], ?_⟩
      rw [eval₂_mul, pow_succ]
      linear_combination β.eval₂ ι y * e + ι ϖ * e'
    · exact ⟨0, a, 1, heq, by simp, by simp⟩

end Core

section Field
variable {F : Type*} [Field F] (v : Valuation F ℝ≥0) (y : F)

theorem le_one_of_monic_integral {E : Type*} [Field E] [Algebra E F] {μ : E[X]} (hm : μ.Monic) (hμ : aeval y μ = 0)
    (hc : ∀ i, v (algebraMap E F (μ.coeff i)) ≤ 1) : v y ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  have h := hμ
  rw [hm.as_sum, map_add, map_sum, map_pow, aeval_X, add_eq_zero_iff_eq_neg] at h
  have hlt' : v (∑ i ∈ Finset.range μ.natDegree, aeval y (C (μ.coeff i) * X ^ i)) < v y ^ μ.natDegree := by
    refine Valuation.map_sum_lt v (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hlt))) fun i hi => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow]
    calc _ ≤ v y ^ i := mul_le_of_le_one_left zero_le (hc i)
      _ < v y ^ μ.natDegree := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have := congrArg v h
  rw [Valuation.map_neg, map_pow] at this
  exact hlt'.ne' this

theorem exists_unit_factorization2 {E : Type*} [Field E] [Algebra E F] {f : E[X]} (hf : aeval y f = 0)
    (hf' : v (aeval y (derivative f)) = 1) (hfc : ∀ i, v (algebraMap E F (f.coeff i)) ≤ 1) (hy : v y ≤ 1)
    {K₀ : Subfield E} (hfK : ∀ i, f.coeff i ∈ K₀) {ϖ : E} (hϖ : ϖ ∈ K₀) (h0 : 0 < v (algebraMap E F ϖ))
    (h1 : v (algebraMap E F ϖ) < 1)
    (hdisc : ∀ x ∈ K₀, x ≠ 0 → ∃ n : ℤ, v (algebraMap E F x) = v (algebraMap E F ϖ) ^ n)
    {c : E[X]} (hCoeffMem46 : ∀ i, c.coeff i ∈ K₀) (hc : aeval y c ≠ 0) :
    ∃ (m n : ℕ) (α β : E[X]), (∀ i, v (algebraMap E F (α.coeff i)) ≤ 1 ∧ v (algebraMap E F (β.coeff i)) ≤ 1) ∧
      v (aeval y α) = 1 ∧ v (aeval y β) = 1 ∧
      algebraMap E F ϖ ^ m * aeval y c * aeval y β = algebraMap E F ϖ ^ n * aeval y α := by
  classical
  set r := v (algebraMap E F ϖ) with hr
  let w : Valuation K₀ ℝ≥0 := v.comap ((algebraMap E F).comp K₀.subtype)
  let O := w.valuationSubring
  let k : O →+* E := K₀.subtype.comp O.subtype
  let ι : O →+* F := (algebraMap E F).comp k
  have hw : ∀ c : O, v (ι c) = w c := fun c => rfl
  have hEvalMap : ∀ P : O[X], P.eval₂ ι y = aeval y (P.map k) := fun P => by rw [aeval_def, eval₂_map]
  have hlift : ∀ c : E[X], (∀ i, c.coeff i ∈ K₀ ∧ v (algebraMap E F (c.coeff i)) ≤ 1) →
      ∃ P : O[X], P.map k = c := fun c h =>
    (mem_lifts c).mp ((lifts_iff_coeff_lifts c).mpr fun i =>
      ⟨⟨⟨c.coeff i, (h i).1⟩, (Valuation.mem_valuationSubring_iff _ _).mpr (h i).2⟩, rfl⟩)
  have hK0 : (⟨ϖ, hϖ⟩ : K₀) ≠ 0 := fun h => by
    rw [Subtype.ext_iff] at h
    simp only [ZeroMemClass.coe_zero] at h
    rw [hr, h, map_zero, map_zero] at h0
    exact lt_irrefl _ h0
  let varpi : O := ⟨⟨ϖ, hϖ⟩, (Valuation.mem_valuationSubring_iff _ _).mpr h1.le⟩
  have hD : DiscreteValuationData v ι varpi :=
    { le := fun c => (Valuation.mem_valuationSubring_iff _ _).mp c.2
      unit := fun c hc => by
        have hc0 : (c : K₀) ≠ 0 := fun h => by
          rw [hw, h, map_zero] at hc; exact zero_ne_one hc
        refine isUnit_iff_exists_inv.mpr ⟨⟨(c : K₀)⁻¹, (Valuation.mem_valuationSubring_iff _ _).mpr
          (by rw [map_inv₀, ← hw, hc, inv_one])⟩, ?_⟩
        exact Subtype.ext (mul_inv_cancel₀ hc0)
      pos := h0
      lt := h1
      dvd := fun c hc => by
        by_cases hc0 : (c : K₀) = 0
        · exact ⟨0, by rw [mul_zero]; exact Subtype.ext hc0⟩
        obtain ⟨n, hn⟩ := hdisc ((c : K₀) : E) (c : K₀).2 (fun h => hc0 (Subtype.ext h))
        have hvc : v (ι c) = r ^ n := hn
        have hn1 : 1 ≤ n := by
          by_contra hlt
          have : r ^ (0 : ℤ) ≤ r ^ n := zpow_le_zpow_right_of_le_one₀ h0 h1.le (by omega)
          rw [zpow_zero, ← hvc] at this
          exact absurd hc (not_lt.mpr this)
        have hle : v (ι c) ≤ r := by
          rw [hvc]; simpa using zpow_le_zpow_right_of_le_one₀ h0 h1.le hn1
        refine ⟨⟨(c : K₀) / ⟨ϖ, hϖ⟩, (Valuation.mem_valuationSubring_iff _ _).mpr ?_⟩, ?_⟩
        · rw [map_div₀]; exact div_le_one_of_le₀ hle zero_le
        · apply Subtype.ext
          show (c : K₀) = ⟨ϖ, hϖ⟩ * ((c : K₀) / ⟨ϖ, hϖ⟩)
          rw [mul_div_assoc']; exact (mul_div_cancel_left₀ _ hK0).symm }
  obtain ⟨f₀, hf₀⟩ := hlift f fun i => ⟨hfK i, hfc i⟩
  have hfEval : f₀.eval₂ ι y = 0 := by rw [hEvalMap, hf₀]; exact hf
  have hDerivVal : v ((derivative f₀).eval₂ ι y) = 1 := by rw [hEvalMap, ← derivative_map, hf₀]; exact hf'
  have hm : ∃ m : ℕ, ∀ i, v (algebraMap E F (ϖ ^ m * c.coeff i)) ≤ 1 := by
    have hEventually : ∀ᶠ m in Filter.atTop, ∀ i ∈ Finset.range (c.natDegree + 1),
        r ^ m * v (algebraMap E F (c.coeff i)) < 1 := by
      refine (Filter.eventually_all_finset _).mpr fun i _ => ?_
      have ht := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1).mul_const (v (algebraMap E F (c.coeff i)))
      rw [zero_mul] at ht
      exact ht.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨m, hm⟩ := hEventually.exists
    refine ⟨m, fun i => ?_⟩
    simp only [map_mul, map_pow]
    by_cases hi : i ≤ c.natDegree
    · exact (hm i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).le
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]; simp
  obtain ⟨m, hm⟩ := hm
  obtain ⟨P, hPc⟩ := hlift (C (ϖ ^ m) * c) fun i => by
    rw [coeff_C_mul]; exact ⟨mul_mem (pow_mem hϖ _) (hCoeffMem46 i), hm i⟩
  have hP0 : P.eval₂ ι y ≠ 0 := by
    rw [hEvalMap, hPc, map_mul, aeval_C, map_pow]
    exact mul_ne_zero (pow_ne_zero _ fun h => by rw [hr, h, map_zero] at h0; exact lt_irrefl _ h0) hc
  obtain ⟨n, α, β, hα, hβ, e⟩ := hD.exists_uniformizer_pow_mul_unit_relation y hy hfEval hDerivVal P hP0
  refine ⟨m, n, α.map k, β.map k, fun i => ?_, by rw [← hEvalMap]; exact hα, by rw [← hEvalMap]; exact hβ, ?_⟩
  · rw [coeff_map, coeff_map]; exact ⟨hD.le _, hD.le _⟩
  · have e' : aeval y (C (ϖ ^ m) * c) * aeval y (β.map k) = algebraMap E F ϖ ^ n * aeval y (α.map k) := by
      rw [← hPc, ← hEvalMap, ← hEvalMap, ← hEvalMap]; exact e
    rw [map_mul, aeval_C, map_pow] at e'
    exact e'

end Field

end SmoothPointUnitFactorization

open SmoothPointUnitFactorization Polynomial IntermediateField

public theorem smooth_point_factorization_proof : simpleRootExtensionStatement := by
  intro E F _ _ _ _ _ _ s v y hP het
  classical
  obtain ⟨hint, htop, hEtAux, hEtLast⟩ := het
  have hrep : ∀ x : F, ∃ c : E[X], aeval y c = x := by
    intro x
    have hx : x ∈ (E⟮y⟯).toSubalgebra := by simp [htop]
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    exact (AlgHom.mem_range _).mp hx
  have hy : v y ≤ 1 := le_one_of_monic_integral v y (minpoly.monic hint) (minpoly.aeval E y) hEtAux
  have hconst : ∀ c, v (algebraMap AlgebraicNumbers3 F c) = s.v c := fun c => by
    rw [IsScalarTower.algebraMap_apply AlgebraicNumbers3 E F]; exact hP.const c
  have hFinSubfield : ∀ coeffSet5 : Finset E, ∃ (K₀ : Subfield E) (π : AlgebraicNumbers3), (coeffSet5 : Set E) ⊆ K₀ ∧
      (∀ i, (minpoly E y).coeff i ∈ K₀) ∧ algebraMap AlgebraicNumbers3 E π ∈ K₀ ∧
      0 < v (algebraMap E F (algebraMap AlgebraicNumbers3 E π)) ∧ v (algebraMap E F (algebraMap AlgebraicNumbers3 E π)) < 1 ∧
      v (algebraMap E F (algebraMap AlgebraicNumbers3 E π)) = s.v π ∧
      ∀ x ∈ K₀, x ≠ 0 → ∃ n : ℤ, v (algebraMap E F x) = v (algebraMap E F (algebraMap AlgebraicNumbers3 E π)) ^ n := by
    intro coeffSet5
    obtain ⟨K₀, π, h1, h2, h3, h4, h5⟩ := hP.level (coeffSet5 ∪ (minpoly E y).coeffs)
    have hConstVal : v (algebraMap E F (algebraMap AlgebraicNumbers3 E π)) = s.v π := hP.const π
    refine ⟨K₀, π, fun x hx => h1 (by simp [hx]), fun i => ?_, h2, ?_, by rw [hConstVal]; exact h4, hConstVal,
      fun x hx hx0 => by rw [hConstVal]; exact h5 x hx hx0⟩
    · by_cases hi : (minpoly E y).coeff i = 0
      · rw [hi]; exact zero_mem _
      · exact h1 (by simp [coeff_mem_coeffs hi])
    · rw [hConstVal]; exact (Valuation.pos_iff _).mpr h3
  refine ⟨⟨hconst, fun S => ?_⟩, fun x hx => ?_⟩
  · choose polyRep2 hcx using hrep
    obtain ⟨K₀, π, hSK, hμK, hPiProp2, h0, h1, hConstVal, hdisc⟩ := hFinSubfield (S.biUnion fun x => (polyRep2 x).coeffs)
    let j : K₀ →+* F := (algebraMap E F).comp K₀.subtype
    let T : Subring E[X] := (mapRingHom K₀.subtype).range
    have hT : ∀ c ∈ T, ∀ i, c.coeff i ∈ K₀ := by
      rintro _ ⟨q, rfl⟩ i; rw [coe_mapRingHom, coeff_map]; exact (q.coeff i).2
    have hValPow : ∀ c ∈ T, aeval y c ≠ 0 →
        ∃ n : ℤ, v (aeval y c) = v (algebraMap E F (algebraMap AlgebraicNumbers3 E π)) ^ n := by
      intro c hc hc0
      obtain ⟨m, n, α, β, -, hα, hβ, e⟩ := exists_unit_factorization2 v y (minpoly.aeval E y) hEtLast hEtAux hy hμK hPiProp2
        h0 h1 hdisc (hT c hc) hc0
      refine ⟨(n : ℤ) - m, ?_⟩
      have := congrArg v e
      simp only [map_mul, map_pow, hα, hβ, mul_one] at this
      rw [zpow_sub₀ h0.ne', zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ h0.ne'), mul_comm]
      exact this
    let Q : F → Prop := fun x => ∃ a ∈ T, ∃ b ∈ T, aeval y b ≠ 0 ∧ x * aeval y b = aeval y a
    have hQ : ∀ x ∈ Subfield.closure (insert y (Set.range j)), Q x := by
      intro x hx
      induction hx using Subfield.closure_induction with
      | mem x hx =>
        rcases hx with rfl | ⟨e, rfl⟩
        · exact ⟨X, ⟨X, by simp⟩, 1, one_mem _, by simp, by simp⟩
        · exact ⟨C (e : E), ⟨C e, by simp⟩, 1, one_mem _, by simp, by simp [j]⟩
      | one => exact ⟨1, one_mem _, 1, one_mem _, by simp, by simp⟩
      | add x x' _ _ hx hx' =>
        obtain ⟨a, ha, b, hb, hDenNeZero, e⟩ := hx
        obtain ⟨a', ha', b', hb', hDenNeZero8, e'⟩ := hx'
        refine ⟨a * b' + a' * b, add_mem (mul_mem ha hb') (mul_mem ha' hb), b * b', mul_mem hb hb',
          by simp [hDenNeZero, hDenNeZero8], ?_⟩
        simp only [map_add, map_mul]
        linear_combination aeval y b' * e + aeval y b * e'
      | neg x _ hx =>
        obtain ⟨a, ha, b, hb, hDenNeZero, e⟩ := hx
        exact ⟨-a, neg_mem ha, b, hb, hDenNeZero, by rw [map_neg, ← e]; ring⟩
      | inv x _ hx =>
        obtain ⟨a, ha, b, hb, hDenNeZero, e⟩ := hx
        by_cases hx0 : x = 0
        · exact ⟨0, zero_mem _, 1, one_mem _, by simp, by simp [hx0]⟩
        · refine ⟨b, hb, a, ha, by rw [← e]; exact mul_ne_zero hx0 hDenNeZero, ?_⟩
          rw [← e, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
      | mul x x' _ _ hx hx' =>
        obtain ⟨a, ha, b, hb, hDenNeZero, e⟩ := hx
        obtain ⟨a', ha', b', hb', hDenNeZero8, e'⟩ := hx'
        refine ⟨a * a', mul_mem ha ha', b * b', mul_mem hb hb', by simp [hDenNeZero, hDenNeZero8], ?_⟩
        simp only [map_mul]
        linear_combination x' * aeval y b' * e + aeval y a * e'
    refine ⟨Subfield.closure (insert y (Set.range j)), π, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      show x ∈ Subfield.closure (insert y (Set.range j))
      rw [← hcx x, aeval_eq_sum_range]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      have hi' : (polyRep2 x).coeff i ∈ K₀ := by
        by_cases hi : (polyRep2 x).coeff i = 0
        · rw [hi]; exact zero_mem _
        · exact hSK (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x, hx, coeff_mem_coeffs hi⟩))
      exact mul_mem (Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨⟨(polyRep2 x).coeff i, hi'⟩, rfl⟩))
        (pow_mem (Subfield.subset_closure (Set.mem_insert _ _)) _)
    · rw [IsScalarTower.algebraMap_apply AlgebraicNumbers3 E F]
      exact Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨⟨_, hPiProp2⟩, rfl⟩)
    · intro h; simp [h] at h0
    · rw [← hConstVal]; exact h1
    · intro x hx hx0
      obtain ⟨a, ha, b, hb, hDenNeZero, e⟩ := hQ x hx
      have ha0 : aeval y a ≠ 0 := by rw [← e]; exact mul_ne_zero hx0 hDenNeZero
      obtain ⟨na, hna⟩ := hValPow a ha ha0
      obtain ⟨nb, hnb⟩ := hValPow b hb hDenNeZero
      refine ⟨na - nb, ?_⟩
      rw [← hConstVal, zpow_sub₀ h0.ne', ← hna, ← hnb, eq_div_iff ((Valuation.ne_zero_iff v).mpr hDenNeZero), ← map_mul, e]
  · obtain ⟨c, rfl⟩ := hrep x
    obtain ⟨K₀, π, hSK, hμK, hPiProp2, h0, h1, -, hdisc⟩ := hFinSubfield c.coeffs
    by_cases hc0 : aeval y c = 0
    · refine ⟨0, 1, fun i => ⟨by simp, ?_⟩, by simp, by simp [hc0]⟩
      rw [coeff_one]; split_ifs <;> simp
    have hCoeffMem46 : ∀ i, c.coeff i ∈ K₀ := fun i => by
      by_cases hi : c.coeff i = 0
      · rw [hi]; exact zero_mem _
      · exact hSK (Finset.mem_coe.mpr (coeff_mem_coeffs hi))
    obtain ⟨m, n, α, β, hαβ, hα, hβ, e⟩ := exists_unit_factorization2 v y (minpoly.aeval E y) hEtLast hEtAux hy hμK hPiProp2
      h0 h1 hdisc hCoeffMem46 hc0
    have hmn : m ≤ n := by
      have := congrArg v e
      simp only [map_mul, map_pow, hα, hβ, mul_one] at this
      have h2 : v (algebraMap E F (algebraMap AlgebraicNumbers3 E π)) ^ n ≤ v (algebraMap E F (algebraMap AlgebraicNumbers3 E π)) ^ m := by
        rw [← this]; exact mul_le_of_le_one_right zero_le hx
      exact (pow_le_pow_iff_right_of_lt_one₀ h0 h1).mp h2
    refine ⟨C (algebraMap AlgebraicNumbers3 E π ^ (n - m)) * α, β, fun i => ⟨?_, (hαβ i).2⟩, hβ, ?_⟩
    · rw [coeff_C_mul, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_one' (pow_le_one₀ zero_le h1.le) (hαβ i).1
    · have hPiNe : algebraMap E F (algebraMap AlgebraicNumbers3 E π) ≠ 0 := fun h => by
        rw [h, map_zero] at h0; exact lt_irrefl _ h0
      apply mul_left_cancel₀ (pow_ne_zero m hPiNe)
      rw [map_mul, aeval_C, map_pow, ← mul_assoc, e, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]

end ArithmeticCore.AbelianHeights2.Dual
