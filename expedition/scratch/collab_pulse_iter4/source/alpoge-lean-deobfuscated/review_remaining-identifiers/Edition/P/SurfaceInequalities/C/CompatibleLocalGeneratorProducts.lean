/- Reading edition
Shows integer power products of compatible local generators remain compatible with
additive divisors, identifies leading terms with dimensions of comparisons, and constructs
compatible local generators from the stated inputs.
-/

import P.SurfaceInequalities.R.RayNormReciprocityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace LocalDivisorComparison

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : NodalConfiguration L} [IsCurveFunctionField Ω F] {t : Ω}
  (k : GaloisBasis) (l : ProjectiveLineToolkit) (ht : FunctionFieldBase L t) (X : Frame Ω F) {b : NormalizedPlace L t} {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b.1 M)
include k l ht X hM

theorem prod_zpow_compatible_divisor_sum {J : Type} (A : Finset J) (G : J → S.ComponentPlace → F) (m : J → ℤ) (hG : ∀ j, CompatibleLocalGenerators M (G j)) :
    CompatibleLocalGenerators M (∏ j ∈ A, G j ^ m j) ∧ negativeWeightDivisor M (∏ j ∈ A, G j ^ m j) = ∑ j ∈ A, m j • negativeWeightDivisor M (G j) := by
  obtain ⟨m1, hMul⟩ := l.mul L Ω F t ht X b S M hM
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨h1, h2, -⟩ := m1 1 one_ne_zero
    refine ⟨h1, h2.trans ?_⟩
    ext x
    simp [principal_divisor_apply2 k.saturated_of_lift_base.finiteSupport2 one_ne_zero, x.order_one13 k.saturated_of_lift_base.existence3]
  | insert j A hj ih =>
    obtain ⟨p1, p2, -⟩ := (hMul _ (hG j)).1 (m j)
    obtain ⟨hDefinable, hFormula, -⟩ := (hMul _ p1).2.1 _ ih.1
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact ⟨hDefinable, by rw [hFormula, p2, ih.2]⟩

theorem lead_eq_dim_compare (hF : StructuralData) (hG : BranchGeneratorProperties) {ι : Type} [Fintype ι] {s : ι → F} {Φ : Finset F} (hs : ContainsSectionRatios Φ s)
    (hΦ : ValuationCoordinateIntegral M Φ) (x : Place5 Ω F) : lead b.1 x (branchGenerator2 M s (M.sp x)) = size2 (localizationAt s x b.1) := by
  obtain ⟨g1, g2, -, -, hgProp⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have h1 := (l.one L Ω F t ht X b S M hM _ g1).1 x _ (M.over_sp x)
  rw [g2, ((hF L Ω F t ht ι s hs.1).1 x).1, neg_inj] at h1
  rw [hgProp, lead, h1]

end LocalDivisorComparison

theorem local_generator_construction : LocalComparisonStep := by
  intro k l hF hG hN hR L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  obtain ⟨X⟩ := k.nonempty_frame3 (Ω := Ω) (F := F)
  have hC := k.saturated_of_lift_base
  suffices h : ∀ b : NormalizedPlace L t, 0 ≤ E ∧ _ from ⟨(h (k.nonempty_scaled_point ht).some).1, fun b => (h b).2⟩
  intro b
  obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
  obtain ⟨g1, g2, -, hgBound, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have g' := fun j => hG L Ω F t ht X b S M hM (κ j) (s' j) Φ (hs' j) hΦ
  obtain ⟨p1, p2⟩ := LocalDivisorComparison.prod_zpow_compatible_divisor_sum k l ht X hM Finset.univ (fun j => branchGenerator2 M (s' j)) m fun j => (g' j).1
  simp only [fun j => (g' j).2.1] at p2
  have hG' : ∀ β, (∏ j, branchGenerator2 M (s' j) ^ m j) β = ∏ j, branchGenerator2 M (s' j) β ^ m j := fun β => by simp
  generalize (∏ j, branchGenerator2 M (s' j) ^ m j) = G' at p1 p2 hG'
  rw [← p2] at hE
  have hz : sectionDivisor Ω s σ = principalDivisor Ω σ + negativeWeightDivisor M (branchGenerator2 M s) := by rw [g2, sectionDivisor]
  have hc0 : b.1 (c b) ≠ 0 := (map_ne_zero _).2 (hc b).1
  have hmem : (c b)⁻¹ • φ ∈ integralSections M G' := fun β => by
    refine (((l.rings L Ω F t ht X b S M hM).2 β).2.2.1 _).2 fun V hV hO => ?_
    choose a ha using fun j => ((g' j).2.2.1 β).1
    have := (hc b).2 V hV a fun j => by
      rw [ha]
      exact ⟨(g' j).1.ne β, fun e => hO _ (((g' j).2.2.1 β).2 e)⟩
    simpa only [ha, hG'] using this
  obtain ⟨-, -, hOneSpec, hKMulCoLe, hFirstCubic, -⟩ := l.one L Ω F t ht X b S M hM _ p1
  obtain ⟨n1, hnSpec⟩ := (hKMulCoLe _).1 hmem
  rw [hFirstCubic, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hc0), mul_one] at hnSpec
  refine ⟨fun x => ?_, ?_⟩
  · have := (hC.spaceMono Ω F _ _).1 ((Submodule.smul_mem_iff _ (inv_ne_zero (hc b).1)).1 n1) x
    rw [x.upperTail_iff_of_ne_zero hφ] at this
    rw [hE, Finsupp.add_apply, principal_divisor_apply2 hC.finiteSupport2 hφ, Finsupp.zero_apply]
    omega
  have e := hR L Ω F t ht X b S M hM G' _ φ σ p1 g1 hφ hσ.1 (hE ▸ hz ▸ hd)
  unfold modelIntersectionValue at e
  rw [← hE, ← hz] at e
  have e1 : E.sum (fun x j => (j : ℝ) * (size2 (b.1 (x.val (σ / x.uniformizer5 ^ x.order3 σ))) - size2 (localizationAt s x b.1))) =
      E.sum fun x j => j * size2 (b.1 (x.val (σ / branchGenerator2 M s (M.sp x)))) := Finset.sum_congr rfl fun x hx => by
    have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx)
    rw [hz, ← ModelIntersectionSymmetry.ord_div_eq_section_divisor k l ht X hM g1 hσ.1 (M.over_sp x)] at h0
    simp only
    rw [← lead_of_order_zero _ h0, (lead_is_multiplicative hC b.1 x).isBetweenAt_of_affine hσ.1 (g1.ne _), LocalDivisorComparison.lead_eq_dim_compare k l ht X hM hF hG hs hΦ, lead]
  have e2 : (sectionDivisor Ω s σ).sum (fun x j => (j : ℝ) * (size2 (b.1 (x.val (φ / x.uniformizer5 ^ x.order3 φ))) -
      ∑ j, m j * size2 (localizationAt (s' j) x b.1))) = (sectionDivisor Ω s σ).sum fun x j => j * size2 (b.1 (x.val (φ / G' (M.sp x)))) :=
    Finset.sum_congr rfl fun x hx => by
      have h0 := (hd x).resolve_right (Finsupp.mem_support_iff.1 hx)
      rw [hE, ← ModelIntersectionSymmetry.ord_div_eq_section_divisor k l ht X hM p1 hφ (M.over_sp x)] at h0
      have hA := lead_is_multiplicative hC b.1 x
      simp only
      rw [← lead_of_order_zero _ h0, hA.isBetweenAt_of_affine hφ (p1.ne _), hG', hA.prod13 _ _ fun j _ => zpow_ne_zero _ ((g' j).1.ne _),
        Finset.sum_congr rfl fun j _ => (hA.zpow2 ((g' j).1.ne _) (m j)).trans
          (by rw [LocalDivisorComparison.lead_eq_dim_compare k l ht X hM hF hG (hs' j) hΦ]), lead]
  have hr' : ∀ i, M.v i σ / componentGeneratorSize M (branchGenerator2 M s) i = r := fun i => by
    rw [hr i, ← (hgBound i).2, mul_div_cancel_right₀ _ ((l.one L Ω F t ht X b S M hM _ g1).2.2.1 i)]
  have hSigmaEq : sectionGauge s 1 b.1 σ = r := by
    have := S.pos
    rw [(hN L Ω F t ht X b S M hM ι s Φ hs hΦ 1 σ (by simpa using hσ.2.1)).1]
    simp [normalizedSectionSize, hr', Finset.sup_const Finset.univ_nonempty]
  have hSumCoeff : (∑ j, m j * (poleDivisor Ω (s' j)).indexWeight : ℤ) = ∑ i, componentDegree M G' i := by
    rw [← (l.deg L Ω F t ht X b S M hM _ p1).1, p2]
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simp [Divisor2.indexWeight]
    | insert j A hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Divisor2.degree_add3, Divisor2.degree_zsmul, ih]
  have hTermLe : size2 (b.1 (c b)) * (poleDivisor Ω s).indexWeight ≤ ∑ i, size2 (M.v i φ / componentGeneratorSize M G' i) * componentDegree M (branchGenerator2 M s) i := by
    rw [← g2, (l.deg L Ω F t ht X b S M hM _ g1).1, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (neg_log_le_of_le
      (pos_iff_ne_zero.2 (div_ne_zero ((map_ne_zero _).2 hφ) (hOneSpec i))) (le_trans ?_ hnSpec)) (by exact_mod_cast (hgBound i).1)
    exact Finset.le_sup (f := fun i => M.v i φ / componentGeneratorSize M G' i) (Finset.mem_univ i)
  simp only [hr', ← Finset.mul_sum] at e
  rw [e1, e2, hSigmaEq, hSumCoeff, Int.cast_sum]
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
