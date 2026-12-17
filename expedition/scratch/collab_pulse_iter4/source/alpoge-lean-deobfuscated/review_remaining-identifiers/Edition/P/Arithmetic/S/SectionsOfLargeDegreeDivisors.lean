/- Reading edition
Shows that for divisors of degree at least 2g, lowering by one point loses a section whose
pole order is exact, producing quotients separating two places and infinitely many places.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace LargeDegreeSections

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem degree_single_one5 (Q : Place5 k F) : Divisor2.indexWeight (Finsupp.single Q 1 : Divisor2 k F) = 1 := by
  unfold Divisor2.indexWeight
  exact Finsupp.sum_single_index rfl

private theorem sub_single_le (E : Divisor2 k F) (Q : Place5 k F) :
    E - Finsupp.single Q 1 ≤ E := by
  intro P
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  split_ifs <;> omega

private theorem sub_single_apply_self (E : Divisor2 k F) (Q : Place5 k F) :
    (E - Finsupp.single Q 1 : Divisor2 k F) Q = E Q - 1 := by
  simp

private theorem sub_single_apply_ne (E : Divisor2 k F) {P Q : Place5 k F} (h : P ≠ Q) :
    (E - Finsupp.single Q 1 : Divisor2 k F) P = E P := by
  simp [Ne.symm h]

variable [IsCurveFunctionField k F]

private theorem exists_section_not_mem_sub_single (hN : rrDimDropPoint) (hI : memRRSpaceIff) (E : Divisor2 k F) (Q : Place5 k F)
    (h : 2 * (genus2 k F : ℤ) ≤ E.indexWeight) : ∃ f ∈ riemannRochSpace2 k E, f ∉ riemannRochSpace2 k (E - Finsupp.single Q 1) := by
  by_contra hc
  push Not at hc
  have hDimEq : riemannRochSpace2 k E = riemannRochSpace2 k (E - Finsupp.single Q 1) :=
    le_antisymm (fun f hf => hc f hf) (riemann_roch_space_mono hI (sub_single_le E Q))
  have := hN k F E Q h
  rw [← hDimEq] at this
  omega

private theorem order_eq_neg_of_section_drop (hI : memRRSpaceIff) {E : Divisor2 k F} {Q : Place5 k F} {f : F}
    (hf : f ∈ riemannRochSpace2 k E) (hn : f ∉ riemannRochSpace2 k (E - Finsupp.single Q 1)) :
    f ≠ 0 ∧ Q.order3 f = -(E Q) := by
  rw [hI k F] at hf hn
  push Not at hn
  obtain ⟨P, hP⟩ := hn
  have hPQ : P = Q := by
    by_contra hNonzero
    apply hP
    rw [sub_single_apply_ne E hNonzero]
    exact hf P
  subst hPQ
  have hfNe26 : f ≠ 0 := fun h0 => hP (Or.inl h0)
  refine ⟨hfNe26, ?_⟩
  have h1 := (P.upperTail_iff_of_ne_zero hfNe26).mp (hf P)
  have h2 : ¬ (-((E - Finsupp.single P 1 : Divisor2 k F) P) ≤ P.order3 f) := fun h => hP (Or.inr h)
  rw [sub_single_apply_self] at h2
  omega

private theorem exists_quotient_separating_places (hN : rrDimDropPoint) (hI : memRRSpaceIff) (hM : OrderMul) (E : Divisor2 k F)
    (hE : 2 * (genus2 k F : ℤ) + 1 ≤ E.indexWeight) {Q₁ Q₂ : Place5 k F} (hNonzero : Q₁ ≠ Q₂) :
    ∃ q ∈ riemannRochSpace2 k E, ∃ q' ∈ riemannRochSpace2 k E, q ≠ 0 ∧ q' ≠ 0 ∧
      1 ≤ Q₁.order3 (q / q') ∧ Q₂.order3 (q / q') ≤ -1 := by
  have hd : ∀ Q : Place5 k F, 2 * (genus2 k F : ℤ) ≤ (E - Finsupp.single Q 1).indexWeight := by
    intro Q
    rw [Divisor2.degree_sub, degree_single_one5]
    omega
  obtain ⟨q, hq, hqSpec⟩ := exists_section_not_mem_sub_single hN hI (E - Finsupp.single Q₁ 1) Q₂ (hd Q₁)
  obtain ⟨q', hq', hqn'⟩ := exists_section_not_mem_sub_single hN hI (E - Finsupp.single Q₂ 1) Q₁ (hd Q₂)
  obtain ⟨hOrderEq19, hOrderNegQ⟩ := order_eq_neg_of_section_drop hI hq hqSpec
  obtain ⟨hOrderEq20, hOrderNegOther⟩ := order_eq_neg_of_section_drop hI hq' hqn'
  rw [sub_single_apply_ne E (Ne.symm hNonzero)] at hOrderNegQ
  rw [sub_single_apply_ne E hNonzero] at hOrderNegOther
  have hQOneOrder := (Q₁.upperTail_iff_of_ne_zero hOrderEq19).mp (((hI k F _ q).mp hq) Q₁)
  have hQTwoOrder := (Q₂.upperTail_iff_of_ne_zero hOrderEq20).mp (((hI k F _ q').mp hq') Q₂)
  rw [sub_single_apply_self] at hQOneOrder hQTwoOrder
  refine ⟨q, riemann_roch_space_mono hI (sub_single_le E Q₁) hq, q', riemann_roch_space_mono hI (sub_single_le E Q₂) hq',
    hOrderEq19, hOrderEq20, ?_, ?_⟩
  · rw [Q₁.order_div9 hM hOrderEq19 hOrderEq20]
    omega
  · rw [Q₂.order_div9 hM hOrderEq19 hOrderEq20]
    omega

private theorem infinite_places (hFiniteGenus : poleDegreeEqFinrank) (hDataZ : orderFiniteSupport) (hM : OrderMul) (hA : upperTailAdd)
    (hC : orderConstZero) : Infinite (Place5 k F) := by
  obtain ⟨x, hx, -⟩ := (IsCurveFunctionField.exists_transcendental5 (k := k) (F := F))
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h =>
    hx (h ▸ isAlgebraic_algebraMap c)
  have : IsAlgClosed k := IsCurveFunctionField.isAlgClosed2 (F := F)
  have hExistsDivisor : ∀ c : k, ∃ P : Place5 k F, P.OrderAtLeast3 1 (x - algebraMap k F c) := by
    intro c
    have hNonzero : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hxc c)
    have hy0 : (x - algebraMap k F c)⁻¹ ≠ 0 := inv_ne_zero hNonzero
    have hyc : ∀ d : k, (x - algebraMap k F c)⁻¹ ≠ algebraMap k F d := by
      intro d hd
      apply hxc (d⁻¹ + c)
      have : x - algebraMap k F c = (algebraMap k F d)⁻¹ := by rw [← hd, inv_inv]
      rw [map_add, map_inv₀, ← this]
      ring
    obtain ⟨hfin, hDegree45⟩ := hFiniteGenus k F _ hyc
    have hpos : 0 < Module.finrank (IntermediateField.adjoin k {(x - algebraMap k F c)⁻¹}) F :=
      Module.finrank_pos
    have hsum : 0 < (principalDivisor k (x - algebraMap k F c)⁻¹).poleDegree := by
      rw [hDegree45]
      exact_mod_cast hpos
    by_contra hAll12
    push Not at hAll12
    have hz : (principalDivisor k (x - algebraMap k F c)⁻¹).poleDegree = 0 := by
      unfold Divisor2.poleDegree Finsupp.sum
      apply Finset.sum_eq_zero
      intro P _
      have hP := hAll12 P
      rw [principal_divisor_apply2 hDataZ hy0 P, P.valuation_order_inv hM hNonzero]
      rw [P.upperTail_iff_of_ne_zero hNonzero, not_le] at hP
      dsimp only
      omega
    omega
  choose g hg using hExistsDivisor
  refine Infinite.of_injective g fun c c' h => ?_
  have h1 := hg c
  have h2 := hg c'
  rw [h] at h1
  have h3 := (g c').bounded_sub8 hM hA h1 h2
  have h4 : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
    rw [map_sub]
    ring
  rw [h4] at h3
  exact (sub_eq_zero.mp ((g c').eq_zero_of_const_upperTail_one hC h3)).symm

end LargeDegreeSections

open LargeDegreeSections in
theorem large_degree_sections_consequence : GenusComparisonStep := by
  intro _ hBaseProp _ hN hSub hSR hDegProp hH hFiniteGenus hI hDataZ hM hA hC _ k F _ _ _ _ Φ n hn
  set L := IntermediateField.adjoin k
    {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'}
  have hDegree45 : 2 * (genus2 k F : ℤ) + 1 ≤ (n • Φ.K + 0).indexWeight := by
    rw [add_zero, Divisor2.degree_zsmul, hBaseProp k F Φ]
    rcases hn with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ <;> omega
  have : Infinite (Place5 k F) := infinite_places hFiniteGenus hDataZ hM hA hC
  have hsep : ∀ Q₁ Q₂ : Place5 k F, Q₁ ≠ Q₂ →
      ∃ f ∈ L, f ≠ 0 ∧ 1 ≤ Q₁.order3 f ∧ Q₂.order3 f ≤ -1 := by
    intro Q₁ Q₂ hNonzero
    obtain ⟨q, hq, q', hq', hOrderEq19, hOrderEq20, h1, h2⟩ := exists_quotient_separating_places hN hI hM _ hDegree45 hNonzero
    exact ⟨q / q', IntermediateField.subset_adjoin _ _ ⟨q, hq, q', hq', hOrderEq20, rfl⟩,
      div_ne_zero hOrderEq19 hOrderEq20, h1, h2⟩
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Place5 k F))
  obtain ⟨Q₁, hQ₁⟩ := Infinite.exists_notMem_finset ({Q₀} : Finset (Place5 k F))
  have hbot : L ≠ ⊥ := by
    intro hb
    obtain ⟨f, hMem191, hfNe26, h1, -⟩ := hsep Q₁ Q₀ (by simpa using hQ₁)
    rw [hb, IntermediateField.mem_bot] at hMem191
    obtain ⟨c, rfl⟩ := hMem191
    have hc : c ≠ 0 := by
      rintro rfl
      exact hfNe26 (map_zero _)
    rw [hC k F Q₁ c hc] at h1
    omega
  by_contra htop
  obtain ⟨hSubAlg, hfin⟩ := hSub k F L hbot
  have := hSubAlg
  have := hfin
  obtain ⟨S, hS, -⟩ := hH k L F
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset S
  obtain ⟨T, hT, hsum⟩ := hSR k L F (Q.le_ack_five_factorial_add L)
  have hQMem : Q ∈ T := (hT Q).1 rfl
  have hQDegOne : Q.ramificationIndex L = 1 := hS Q hQ
  have hrank : 2 ≤ Module.finrank L F := by
    have h1 : 0 < Module.finrank L F := Module.finrank_pos
    have h2 : Module.finrank L F ≠ 1 := fun h =>
      htop (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
    omega
  obtain ⟨Q₂, hOtherMem, hNonzero⟩ : ∃ Q₂ ∈ T, Q₂ ≠ Q := by
    by_contra h
    push Not at h
    have hTSingleton : T = {Q} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hQMem, h⟩
    rw [hTSingleton, Finset.sum_singleton, hQDegOne] at hsum
    omega
  obtain ⟨f, hMem191, hfNe26, h1, h2⟩ := hsep Q Q₂ hNonzero.symm
  have hNeZero : (⟨f, hMem191⟩ : L) ≠ 0 := fun h => hfNe26 (congrArg Subtype.val h)
  have r1 := hDegProp k L F Q ⟨f, hMem191⟩ hNeZero
  have r2 := hDegProp k L F Q₂ ⟨f, hMem191⟩ hNeZero
  rw [(hT Q₂).2 hOtherMem] at r2
  have hMapEq : algebraMap L F ⟨f, hMem191⟩ = f := rfl
  rw [hMapEq] at r1 r2
  rw [hQDegOne] at r1
  push_cast at r1
  have hr0 : (0 : ℤ) ≤ (Q₂.ramificationIndex L : ℤ) := Int.natCast_nonneg _
  nlinarith

end ArithmeticCore.ValuedFunctionFields
