/- Reading edition
Defines the divisor n times the pole part of y, computes its degree and section space, and
approximates prescribed residues by functions with poles bounded by such multiples.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

section LocalReduction

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

def poleMultipleDivisor (n : ℕ) (y : K) : Divisor2 L K :=
  Divisor2.ofFunctionOrZero fun P : Place5 L K => -((n : ℤ) * min 0 (P.order3 y))

theorem poleMultipleDivisor_apply (hC : FunctionFieldInputs) {y : K} (hy : y ≠ 0) (n : ℕ) (P : Place5 L K) :
    poleMultipleDivisor n y P = -((n : ℤ) * min 0 (P.order3 y)) := by
  unfold poleMultipleDivisor
  refine Divisor2.assemble_apply _ ((hC.finiteSupport2 L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem mem_poleMultipleSpace_iff2 (hC : FunctionFieldInputs) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ riemannRochSpace2 L (poleMultipleDivisor n y) ↔ ∀ P : Place5 L K, P.OrderAtLeast3 ((n : ℤ) * min 0 (P.order3 y)) q := by
  rw [hC.spaceMono L K]
  simp only [poleMultipleDivisor_apply hC hy, neg_neg]

theorem divisor_support_subset (hC : FunctionFieldInputs) {y : K} (hy : y ≠ 0) :
    (principalDivisor L y).support ⊆ (hC.finiteSupport2 L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, principal_divisor_apply2 hC.finiteSupport2 hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem degree_poleMultipleDivisor (hC : FunctionFieldInputs) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (poleMultipleDivisor n y : Divisor2 L K).indexWeight = n * (principalDivisor L y).poleDegree := by
  have hE : (poleMultipleDivisor n y : Divisor2 L K).support ⊆ (hC.finiteSupport2 L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, poleMultipleDivisor_apply hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold Divisor2.indexWeight Divisor2.poleDegree
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (divisor_support_subset hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [poleMultipleDivisor_apply hC hy, principal_divisor_apply2 hC.finiteSupport2 hy]
  rcases le_total (P.order3 y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem exists_pole_of_nonconstant2 (hC : FunctionFieldInputs) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : Place5 L K, Q.order3 y < 0 ∧ 1 ≤ (principalDivisor L y).poleDegree := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := exists_pole_of_nonconstant hC hy
  have hQ' : Q.order3 y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold Divisor2.poleDegree
  rw [Finsupp.sum_of_support_subset _ (divisor_support_subset hC hy0) _ (fun _ _ => by simp)]
  have hQMem : Q ∈ (hC.finiteSupport2 L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(principalDivisor L y Q)) := by
        rw [principal_divisor_apply2 hC.finiteSupport2 hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(principalDivisor L y P))) (fun P _ => le_max_left _ _) hQMem

theorem exists_approx_in_pole_space2 (hC : FunctionFieldInputs) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (Place5 L K)) (hT : ∀ P ∈ T, P.OrderAtLeast3 0 y) (h : Place5 L K → K) (hh : ∀ P : Place5 L K, P.OrderAtLeast3 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.OrderAtLeast3 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : Place5 L K, P.OrderAtLeast3 ((n : ℤ) * min 0 (P.order3 y)) f := by
  obtain ⟨Q, hQ, -⟩ := exists_pole_of_nonconstant2 hC hy
  have hQNotMem : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.weightEnergy L K T Q h (fun _ => 1) hQNotMem
  refine ⟨f, (-(Q.order3 f)).toNat, hf1, fun n hn P => ?_⟩
  have hMinNonpos : (n : ℤ) * min 0 (P.order3 y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.order3 y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.order3 y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.order3 f)).toNat ≤ n := hn
      omega
  · by_cases hPMem16 : P ∈ T
    · have h1 : P.OrderAtLeast3 1 (f - h P) := hf1 P hPMem16
      have h2 : P.OrderAtLeast3 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.dualSpan L K P 0 _ _ (P.bounded_mono232 (by norm_num) h1) (hh P)
      exact P.bounded_mono232 hMinNonpos h2
    · exact P.bounded_mono232 hMinNonpos (hf2 P hPMem16 hPQ)

theorem val_add19 (hC : FunctionFieldInputs) (P : Place5 L K) {a a' : K} (ha : P.OrderAtLeast3 0 a) (ha' : P.OrderAtLeast3 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul ha ha'

theorem val_smul5 (hC : FunctionFieldInputs) (P : Place5 L K) {a : K} (ha : P.OrderAtLeast3 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (P.ordGe_zero_algebraMap hC.valZero c) ha,
    P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]

end LocalReduction

theorem genus_bound_differential_reduction_holds : GenusBoundAndLiftingReduction := by
  intro hC hIdealMem hLAuxiliary hRK hCMul hDE hConstBound hGEstimate
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f B π hf hB
  haveI := S.pos
  have hK : V.GaloisBasis b := hRK L Ω F b S V hb hV
  have hCK : V.IsGoodCoordinate b f := hCMul L Ω F b S V hb hV f hf
  have hgf : ∀ i, IsGaussValuation2 b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have hvf : ∀ i, V.v i f = 1 := fun i => ((hIdealMem L Ω F b hb (V.v i) f).2 (hgf i)).1
  have hnc : ∀ i (l : L), V.red i f ≠ algebraMap L (S.K i) l := fun i => ((hK.taylorGaussNorm i f).1 (hgf i)).2
  have hfNeZero : f ≠ 0 := by
    intro h
    exact hCK.mem_or_inv_mem3 0 (by simp [h])
  have hfi : EnumeratesGaussValuations b V.v f⁻¹ := by
    intro w
    constructor
    · intro hw
      have h := ((hIdealMem L Ω F b hb w f⁻¹).2 hw).2.1
      rw [inv_inv] at h
      exact (hf w).1 h
    · rintro ⟨i, rfl⟩
      exact ((hIdealMem L Ω F b hb (V.v i) f).2 (hgf i)).2.1
  have hInvBounded : V.IsGoodCoordinate b f⁻¹ := hCMul L Ω F b S V hb hV f⁻¹ hfi
  have hValInvOne : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, hvf i, inv_one]
  have hPairTail : ∀ β ∈ B, β.2.OrderAtLeast3 0 (V.red β.1 f) ∧ (π β).2.OrderAtLeast3 0 (V.red (π β).1 f) ∧ π β ∉ B :=
    fun β hβ => ⟨(hB β hβ).1.1, (hB β hβ).1.2.1, (hB β hβ).2⟩
  obtain ⟨n₀, hn₀⟩ := hGEstimate L S (fun i => V.red i f) B π hnc hPairTail
  have hRedMem : ∀ (n : ℕ) (a : F), a ∈ riemannRochSpace2 Ω (poleMultipleDivisor n f) → (∀ i, V.v i a ≤ 1) →
      a ∈ V.A Ω f ∧ ∀ β : S.ComponentPlace, β.2.OrderAtLeast3 ((n : ℤ) * min 0 (β.2.order3 (V.red β.1 f))) (V.red β.1 a) := by
    intro n a ha hva
    have ha' := (mem_poleMultipleSpace_iff2 hC hfNeZero n a).1 ha
    have hA : a ∈ V.A Ω f := by
      refine ⟨fun x hx => ?_, hva⟩
      rcases hx with h | h
      · exact absurd h hfNeZero
      · have h' := ha' x
        rwa [min_eq_left h, mul_zero] at h'
    refine ⟨hA, fun β => ?_⟩
    have hMinNonpos : (n : ℤ) * min 0 (β.2.order3 (V.red β.1 f)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
    by_cases hr : V.IsRegular3 f β
    · exact β.2.bounded_mono232 hMinNonpos (hCK.reg a hA β hr)
    · have hr' := not_or.1 hr
      have hRedNe : V.red β.1 f ≠ 0 := hr'.1
      have hneg : β.2.order3 (V.red β.1 f) < 0 := by
        have h := hr'.2
        omega
      have hmem : a * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
        refine ⟨fun x hx => ?_, fun i => ?_⟩
        · rcases eq_or_ne a 0 with h0 | h0
          · left
            simp [h0]
          · right
            have hxf : x.order3 f ≤ 0 := by
              rcases hx with h | h
              · exact absurd (inv_eq_zero.1 h) hfNeZero
              · rw [x.valuation_order_inv hC.existence3 hfNeZero] at h
                omega
            have hxa := ha' x
            rw [min_eq_right hxf] at hxa
            rcases hxa with h | h
            · exact absurd h h0
            · rw [hC.existence3 Ω F x a _ h0 (pow_ne_zero _ (inv_ne_zero hfNeZero)),
                x.order_pow18 hC.existence3 (inv_ne_zero hfNeZero), x.valuation_order_inv hC.existence3 hfNeZero]
              linarith
        · rw [map_mul, map_pow, hValInvOne i, one_pow, mul_one]
          exact hva i
      have hWeightedSimplex : V.IsRegular3 f⁻¹ β := by
        unfold ReductionData5.IsRegular3
        rw [hK.inv β.1 f (hvf β.1)]
        right
        rw [β.2.valuation_order_inv hC.existence3 hRedNe]
        omega
      have h1 := hInvBounded.reg _ hmem β hWeightedSimplex
      unfold ReductionData5.IsRegular3 at h1
      rw [hV.addLe β.1 a _ (hva β.1) (by rw [map_pow, hValInvOne, one_pow]),
        hK.pow β.1 _ n (le_of_eq (hValInvOne β.1)), hK.inv β.1 f (hvf β.1)] at h1
      rcases eq_or_ne (V.red β.1 a) 0 with h0 | h0
      · exact Or.inl h0
      · right
        rcases h1 with h | h
        · exact absurd h (mul_ne_zero h0 (pow_ne_zero _ (inv_ne_zero hRedNe)))
        · rw [hC.existence3 L (S.K β.1) β.2 _ _ h0 (pow_ne_zero _ (inv_ne_zero hRedNe)),
            β.2.order_pow18 hC.existence3 (inv_ne_zero hRedNe), β.2.valuation_order_inv hC.existence3 hRedNe] at h
          rw [min_eq_right hneg.le]
          linarith
  have hd := hDE L Ω F b S V hb hV f hf
  have hSpaceProp : ∀ n : ℕ, HasOrthogonalBasis b (supValuation3 V.v) (riemannRochSpace2 Ω (poleMultipleDivisor n f)) := fun n =>
    hLAuxiliary L Ω F b hb f S.ι V.v (hC.poleDegree Ω F f hCK.mem_or_inv_mem3).1 hf _ (hC.finiteDim Ω F _)
  obtain ⟨_, _, hGenusBound⟩ := exists_pole_of_nonconstant2 hC hCK.mem_or_inv_mem3
  have hW : ∀ n : ℕ, 2 * genus2 Ω F ≤ n →
      (finrank Ω (riemannRochSpace2 Ω (poleMultipleDivisor n f)) : ℤ) = n * (principalDivisor Ω f).poleDegree + 1 - genus2 Ω F := by
    intro n hn
    have hg' : (2 * genus2 Ω F : ℤ) ≤ n := by exact_mod_cast hn
    have hNNonneg : (0 : ℤ) ≤ n := by positivity
    rw [hC.weightData Ω F _ (by rw [degree_poleMultipleDivisor hC hfNeZero]; nlinarith), degree_poleMultipleDivisor hC hfNeZero]
  have hFiniteSub : ∀ n : ℕ, n₀ ≤ n → ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.ComponentPlace, β.2.OrderAtLeast3 (n * min 0 (β.2.order3 (V.red β.1 f))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, genus2 L (S.K i) : ℤ) = n * ∑ i, (principalDivisor L (V.red i f)).poleDegree + S.n ∧
      finrank Ω (riemannRochSpace2 Ω (poleMultipleDivisor n f)) ≤ finrank L U ∧
      (finrank L U ≤ finrank Ω (riemannRochSpace2 Ω (poleMultipleDivisor n f)) → ∀ y ∈ U, ∃ a ∈ riemannRochSpace2 Ω (poleMultipleDivisor n f),
        ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i) := by
    intro n hn
    obtain ⟨U, hUf, hUOpen3, hUMem12⟩ := hn₀ n hn
    have hRedMemU : ∀ a ∈ riemannRochSpace2 Ω (poleMultipleDivisor n f), (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U := by
      intro a ha hva
      obtain ⟨hA, hAAux⟩ := hRedMem n a ha hva
      exact (hUOpen3 _).2 ⟨hAAux, fun β hβ => (hB β hβ).1.2.2 a hA⟩
    exact ⟨U, hUf, hUOpen3, hUMem12, hConstBound L Ω F b S V hb hV _ U (hSpaceProp n) hUf hRedMemU⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨U, -, -, hUMem12, hle, -⟩ := hFiniteSub (n₀ + 2 * genus2 Ω F) (Nat.le_add_right _ _)
    have h1 := hW (n₀ + 2 * genus2 Ω F) (Nat.le_add_left _ _)
    have h2 : (finrank Ω (riemannRochSpace2 Ω (poleMultipleDivisor (n₀ + 2 * genus2 Ω F) f)) : ℤ) ≤ finrank L U := by
      exact_mod_cast hle
    rw [hd] at h1
    have h3 : ((∑ i, genus2 L (S.K i) + B.card + 1 : ℕ) : ℤ) ≤ ((genus2 Ω F + S.n : ℕ) : ℤ) := by
      push_cast at hUMem12 h1 ⊢
      linarith
    exact_mod_cast h3
  · intro hUSub q hqComp hqBounded
    have hFinitePlaces : ∀ i, {P : Place5 L (S.K i) | P.order3 (V.red i f) ≠ 0}.Finite := fun i =>
      hC.finiteSupport2 L (S.K i) _ (fun h => hnc i 0 (by simp [h]))
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ i, ∑ P ∈ (hFinitePlaces i).toFinset, (-(P.order3 (q i))).toNat := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = n₀ + 2 * genus2 Ω F + N := ⟨_, rfl⟩
    obtain ⟨U, -, hUOpen3, hUMem12, -, hFinDim⟩ := hFiniteSub n (by omega)
    have hqMemU : q ∈ U := by
      refine (hUOpen3 q).2 ⟨fun β => ?_, hqBounded⟩
      have hMinNonpos : (n : ℤ) * min 0 (β.2.order3 (V.red β.1 f)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
      by_cases hr : V.IsRegular3 f β
      · exact β.2.bounded_mono232 hMinNonpos (hqComp β hr)
      · have hr' := not_or.1 hr
        have hneg : β.2.order3 (V.red β.1 f) < 0 := by
          have h := hr'.2
          omega
        rcases eq_or_ne (q β.1) 0 with h0 | h0
        · exact Or.inl h0
        · right
          have hBetaMem : β.2 ∈ (hFinitePlaces β.1).toFinset := by
            rw [Set.Finite.mem_toFinset]
            exact ne_of_lt hneg
          have hle : (-(β.2.order3 (q β.1))).toNat ≤ N := by
            rw [hN]
            exact le_trans (Finset.single_le_sum (f := fun P => (-(P.order3 (q β.1))).toNat)
              (fun _ _ => Nat.zero_le _) hBetaMem)
              (Finset.single_le_sum (f := fun i => ∑ P ∈ (hFinitePlaces i).toFinset, (-(P.order3 (q i))).toNat)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ β.1))
          have h1 : min 0 (β.2.order3 (V.red β.1 f)) ≤ -1 := min_le_of_right_le (by omega)
          have h2 : (n : ℤ) * min 0 (β.2.order3 (V.red β.1 f)) ≤ (n : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : N ≤ n := by omega
          omega
    have hle : finrank L U ≤ finrank Ω (riemannRochSpace2 Ω (poleMultipleDivisor n f)) := by
      have h1 := hW n (by omega)
      rw [hd] at h1
      have hGenusLe : ((genus2 Ω F + S.n : ℕ) : ℤ) ≤ ((∑ i, genus2 L (S.K i) + B.card + 1 : ℕ) : ℤ) := by
        exact_mod_cast hUSub
      have h4 : (finrank L U : ℤ) ≤ finrank Ω (riemannRochSpace2 Ω (poleMultipleDivisor n f)) := by
        push_cast at hGenusLe hUMem12 h1
        linarith
      exact_mod_cast h4
    obtain ⟨a, ha, hRedSpec⟩ := hFinDim hle q hqMemU
    exact ⟨a, (hRedMem n a ha fun i => (hRedSpec i).1).1, fun i => (hRedSpec i).2⟩

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
