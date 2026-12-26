/- Reading edition
Proves fiber counting bounds for maps where every point shares its image with another, and
combines genus identities on the cover to establish the admissible zeta property under a
stated hypothesis.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.GenusCountClosure
open coordinateData.V
open scoped Classical

theorem finsum_mem_eq_sum_to_finset {α : Type} {s : Set α} (hs : s.Finite) (g : α → ℤ) :
    ∑ᶠ V ∈ s, g V = ∑ V ∈ hs.toFinset, g V :=
  finsum_mem_eq_finite_toFinset_sum g hs

theorem two_le_card_fiber {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) {y : β} (hy : y ∈ N.image φ) :
    2 ≤ (N.filter fun a => φ a = y).card := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨b', hb', ne, e⟩ := h2 b hb
  have : ({b, b'} : Finset α) ⊆ N.filter (fun a => φ a = φ b) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.2 ⟨hb, rfl⟩
    · exact Finset.mem_filter.2 ⟨hb', e⟩
  have := Finset.card_le_card this
  rwa [Finset.card_pair ne.symm] at this

theorem two_mul_card_image_le {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) :
    2 * (N.image φ).card ≤ N.card := by
  rw [Finset.card_eq_sum_card_image φ N, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun y hy => two_le_card_fiber N φ h2 hy

theorem two_mul_card_image_add_one_le {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) {firstElem secondElem thirdElem : α} (m1 : firstElem ∈ N) (hSecondMem8 : secondElem ∈ N)
    (hThirdMem2 : thirdElem ∈ N) (hFirstNeSecond : firstElem ≠ secondElem) (hThirdNeFirst : thirdElem ≠ firstElem) (n32 : thirdElem ≠ secondElem)
    (e2 : φ firstElem = φ secondElem) (hEqThird3 : φ firstElem = φ thirdElem) : 2 * (N.image φ).card + 1 ≤ N.card := by
  have key : ∑ _y ∈ N.image φ, 2 < ∑ y ∈ N.image φ, (N.filter fun a => φ a = y).card := by
    refine Finset.sum_lt_sum (fun y hy => two_le_card_fiber N φ h2 hy) ⟨φ firstElem, Finset.mem_image_of_mem φ m1, ?_⟩
    have : ({firstElem, secondElem, thirdElem} : Finset α) ⊆ N.filter (fun a => φ a = φ firstElem) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨m1, rfl⟩
      · exact Finset.mem_filter.2 ⟨hSecondMem8, e2.symm⟩
      · exact Finset.mem_filter.2 ⟨hThirdMem2, hEqThird3.symm⟩
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨firstElem, secondElem, thirdElem, hFirstNeSecond, hThirdNeFirst.symm, n32.symm, rfl⟩] at this
    omega
  rw [Finset.sum_const, smul_eq_mul] at key
  rw [Finset.card_eq_sum_card_image φ N]
  omega

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
  {W : ValuationSubring K} {f : L} (h : HypGenusBound) (hW : ∀ q : ℚ, (q : K) ∈ W) {m : ℕ}
  {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q)

include h hW ν in
theorem triv : ∃ c : Preliminaries5 W f, c.D = 0 ∧ ∀ V, c.E V = 0 := by
  obtain ⟨c, -⟩ := (h.sections K L W hW f ν.tr).2.1
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-1)
  exact ⟨c', by rw [hD]; simp, fun V => by rw [hE]; simp⟩

include h hW ν in
theorem exists_neg_specialization (c : Preliminaries5 W f) : ∃ c' : Preliminaries5 W f, c'.D = -c.D ∧ ∀ V, c'.E V = -c.E V := by
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-2)
  exact ⟨c', by rw [hD]; abel, fun V => by rw [hE]; abel⟩

include h hW ν in
theorem sum_genus_sub_one_add_card_le (N' : Finset (GoodReductionData L W)) (hN' : ∀ b ∈ N', b.1 ∈ residualTranscendenceLocus W f) :
    ∑ᶠ V ∈ residualTranscendenceLocus W f, (V.g - 1) + N'.card ≤ ((genus2 K L : ℤ) - 1) + (N'.image fun b => b.localizedCoordinateSubring f).card := by
  obtain ⟨c, hD, hE⟩ := triv h hW ν
  have := h.sublatticeTriv K L W hW f ν.tr c N' hN'
  simp only [hD, hE, map_zero, zero_add, finsum_zero] at this
  linarith

include h hW ν in
theorem genus_formula_and_double_card : 2 * ∑ᶠ V ∈ residualTranscendenceLocus W f, (V.g - 1) + ν.N.card = 2 * (genus2 K L : ℤ) - 2 ∧
    ν.N.card = 2 * (ν.N.image fun b => b.localizedCoordinateSubring f).card := by
  have hfin := (h.closure K L W hW f ν.tr).1
  have h1 := sum_genus_sub_one_add_card_le h hW ν ν.N ν.on
  have h2 := two_mul_card_image_le ν.N (fun b => b.localizedCoordinateSubring f) ν.pair
  have h3 := ν.count
  have e : ∑ᶠ V ∈ residualTranscendenceLocus W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ residualTranscendenceLocus W f, (V.g - 1) := by
    rw [finsum_mem_eq_sum_to_finset hfin, finsum_mem_eq_sum_to_finset hfin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h3
  constructor <;> omega

include h hW ν in
theorem mem_points_of_same_image {b b' : GoodReductionData L W} (hb : b.1 ∈ residualTranscendenceLocus W f) (hb' : b'.1 ∈ residualTranscendenceLocus W f) (hl : b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f)
    (hNonzero : b ≠ b') : b ∈ ν.N := by
  have hc := genus_formula_and_double_card h hW ν
  by_contra hGenusCount
  by_cases hCompareLeft : b' ∈ ν.N
  · have := sum_genus_sub_one_add_card_le h hW ν (insert b ν.N) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · exact ν.on x hx)
    rw [Finset.card_insert_of_notMem hGenusCount, Finset.image_insert,
      Finset.insert_eq_of_mem (Finset.mem_image.2 ⟨b', hCompareLeft, hl.symm⟩)] at this
    push_cast at this
    omega
  · have := sum_genus_sub_one_add_card_le h hW ν (insert b (insert b' ν.N)) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb'
      · exact ν.on x hx)
    have c1 : (insert b (insert b' ν.N)).card = ν.N.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hNonzero, hGenusCount]), Finset.card_insert_of_notMem hCompareLeft]
    have c2 : ((insert b (insert b' ν.N)).image fun b => b.localizedCoordinateSubring f).card ≤
        (ν.N.image fun b => b.localizedCoordinateSubring f).card + 1 := by
      rw [Finset.image_insert, Finset.image_insert, hl, Finset.insert_idem]
      exact Finset.card_insert_le _ _
    rw [c1] at this
    push_cast at this
    omega

end GenusCountClosure

theorem admissible_zeta_of_hypothesis (h : HypGenusBound) : ReductionGenusAndBranchIdentities := by
  unfold ReductionGenusAndBranchIdentities ForallNodalReduction ForallRationalValuation ForallCurveFields
  intro K L _ _ _ _ _ _ W hW f m Q ν
  have hc := GenusCountClosure.genus_formula_and_double_card h hW ν
  have hfin := (h.closure K L W hW f ν.tr).1
  refine ⟨?_, fun b b' hb hb' hl hNonzero => ?_, fun c => ?_, ?_⟩
  · have e : ∑ᶠ V ∈ residualTranscendenceLocus W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ residualTranscendenceLocus W f, (V.g - 1) := by
      rw [GenusCountClosure.finsum_mem_eq_sum_to_finset hfin, GenusCountClosure.finsum_mem_eq_sum_to_finset hfin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    omega
  · have hGenusCount := GenusCountClosure.mem_points_of_same_image h hW ν hb hb' hl hNonzero
    refine ⟨hGenusCount, fun b'' hb2 hbProp => ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    have hCompareLeft := GenusCountClosure.mem_points_of_same_image h hW ν hb' hb hl.symm (Ne.symm hNonzero)
    have hCompareRight := GenusCountClosure.mem_points_of_same_image h hW ν hb2 hb hbProp.symm hcon.1
    have := GenusCountClosure.two_mul_card_image_add_one_le ν.N (fun b => b.localizedCoordinateSubring f) ν.pair hGenusCount hCompareLeft hCompareRight hNonzero hcon.1 hcon.2 hl hbProp
    omega
  · obtain ⟨c', hD', hcProp⟩ := GenusCountClosure.exists_neg_specialization h hW ν c
    have g1 := h.sublatticeTriv K L W hW f ν.tr c ν.N ν.on
    have g2 := h.sublatticeTriv K L W hW f ν.tr c' ν.N ν.on
    simp only [hD', hcProp, map_neg] at g2
    simp only [GenusCountClosure.finsum_mem_eq_sum_to_finset hfin] at g1 g2 hc ⊢
    rw [Finset.sum_neg_distrib] at g2
    omega
  · have hloc : ∀ U, LiesOver3 W U → localizedCoordinateSubring W f⁻¹ U = localizedCoordinateSubring W f U := fun U hU =>
      (h.valuationBounds K L W hW f ν.tr U hU).2.1
    have hcs : residualTranscendenceLocus W f⁻¹ = residualTranscendenceLocus W f := (h.closure K L W hW f ν.tr).2.2.1
    have hbl : ∀ b : GoodReductionData L W, b.localizedCoordinateSubring f⁻¹ = b.localizedCoordinateSubring f := fun b => hloc _ ((h.basic K L W hW).2.2.2.1 b).1
    refine ⟨⟨ν.N, ν.points9, fun c => ν.tr (IsAlgebraic.inv_iff.1 c), ?_, ?_, ?_, ν.off, ν.inj, ?_, ?_⟩,
      rfl, rfl⟩
    · intro b hb
      rw [hcs]
      exact ν.on b hb
    · intro j
      rw [hcs]
      exact ν.memCover j
    · intro b hb
      obtain ⟨b', h1, h2, h3⟩ := ν.pair b hb
      exact ⟨b', h1, h2, by rw [hbl, hbl, h3]⟩
    · intro j
      rw [hbl, hloc _ ((h.basic K L W hW).2.2.2.2 (Q j)).1]
      exact ν.centre j
    · rw [hcs]
      exact ν.count

end ArithmeticCore.Pipeline
