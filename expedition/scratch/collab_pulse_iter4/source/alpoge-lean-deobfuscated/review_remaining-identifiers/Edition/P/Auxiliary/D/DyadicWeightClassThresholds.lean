/- Reading edition
Defines dyadic weight classes via thresholds 2^κ·a+1, shows every bounded weight lies in
some class, counts class members, and bounds the cost of class-membership indicators.
-/

module
public import P.Auxiliary.C.CircuitIndicatorsForBinaryEncodings

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.PairCode
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

def dyadicThreshold (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def InThresholdInterval (a κ n : ℕ) : Prop := dyadicThreshold a κ ≤ n ∧ n < dyadicThreshold a (κ + 1)

variable {a j k n κ w : ℕ}

lemma InThresholdInterval.le (h : InThresholdInterval a κ n) : n ≤ 2 ^ κ * a := by
  exact Nat.lt_succ_iff.mp h.2

lemma exists_weightClass (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), InThresholdInterval a κ n := by
  have hex : ∃ κ, n < dyadicThreshold a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_min' hex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec hex⟩
  show dyadicThreshold a (Nat.find hex) ≤ n
  rcases hκ : Nat.find hex with _ | m
  · exact Nat.zero_le _
  · exact Nat.le_of_not_lt (Nat.find_min hex (show m < Nat.find hex by omega))

lemma upper_bound (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : dyadicThreshold a κ < 2 ^ (j + k + 1 + 1) := by
  cases κ with
  | zero => show 0 < _; positivity
  | succ m =>
    have h1 : 2 ^ m * a ≤ 2 ^ (j + k) := by
      rw [pow_add]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) ha
    have h2 : 2 ^ (j + k + 1 + 1) = 4 * 2 ^ (j + k) := by ring
    have h3 : 0 < 2 ^ (j + k) := by positivity
    simp only [dyadicThreshold]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma wt_eq_sum_fiber_weights (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, Finset.card_filter, Fintype.sum_prod_type]

lemma weightClass_count_bound {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (indicator2 (InThresholdInterval a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  have hw : ∀ P : G × Q → Prop, wt (fun p : G × Q => (indicator2 (P p) : F)) = #{p | P p} := by
    intro P; simp only [wt, indicator_eq_one_iff]
  rw [hw]
  cases κ with
  | zero =>
    have h1 := Finset.card_le_univ ({p | InThresholdInterval a 0 (wt fun i => S (p.1, p.2, i))} : Finset (G × Q))
    rw [Fintype.card_prod] at h1
    simp only [pow_zero, one_mul]; omega
  | succ m =>
    set T := ({p | InThresholdInterval a (m + 1) (wt fun i => S (p.1, p.2, i))} : Finset (G × Q))
    have key : #T * (2 ^ m * a) ≤ a * N := calc
      #T * (2 ^ m * a) = ∑ p ∈ T, 2 ^ m * a := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ T, wt fun i => S (p.1, p.2, i) := Finset.sum_le_sum fun p hp => by
            have := (Finset.mem_filter.mp hp).2.1; simp only [dyadicThreshold] at this; omega
      _ ≤ wt S := by
        rw [wt_eq_sum_fiber_weights S]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      _ ≤ a * N := h
    have h2 : #T * 2 ^ m ≤ N := by
      have : a * (#T * 2 ^ m) ≤ a * N := by rw [show a * (#T * 2 ^ m) = #T * (2 ^ m * a) by ring]; exact key
      exact Nat.le_of_mul_le_mul_left this a0
    calc 2 ^ (m + 1) * #T = 2 * (#T * 2 ^ m) := by ring
      _ ≤ 2 * N := by omega

lemma auxSpace_threshold_indicator {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, DependsOnOneCoord (act · i)) (ho : DependsOnOneCoord o)
    (hIndexJ : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    hasSizeBound (20 * (card J + 1) * (w + 1)) fun x => indicator2 (o x = indicator2 (wt (act x) < n)) := by
  classical
  let B := Fin (card J + 1) × Fin (w + 1)
  have : Nonempty (ι ⊕ B) := ⟨.inr (0, 0)⟩
  have hct : ∀ (x : ι → F) (t : ℕ), prefixCount (act x · = 1) t < 2 ^ (w + 1) := fun x t => by
    have : prefixCount (act x · = 1) t ≤ card J := by unfold prefixCount; exact Finset.card_le_univ _
    omega
  have hActOneCardLt : ∀ x : ι → F, #{j | act x j = 1} < 2 ^ (w + 1) := fun x =>
    (Finset.card_le_univ _).trans_lt hIndexJ
  have h1 := prefix_count_circuit (ι := ι ⊕ B) (act := fun y => act fun i => y (.inl i))
    (r := fun y t k => y (.inr (t, k)))
    (fun j => by obtain ⟨i, φ, e⟩ := ha j; exact ⟨.inl i, φ, fun y => e _⟩)
    (fun t k => ⟨.inr (t, k), id, fun _ => rfl⟩)
  have h2 := Carry2.binary_lt_with_carry (w + 1) (ι := ι ⊕ B) (a := fun y k => y (.inr (Fin.last _, k)))
    (b := fun _ => binaryDecode (w + 1) n) (ci := fun _ => 0) (co := fun y => o fun i => y (.inl i))
    (fun k => ⟨.inr (Fin.last _, k), id, fun _ => rfl⟩)
    (fun k => ⟨.inr (0, 0), fun _ => binaryDecode (w + 1) n k, fun _ => rfl⟩)
    ⟨.inr (0, 0), fun _ => 0, fun _ => rfl⟩
    (by obtain ⟨i, φ, e⟩ := ho; exact ⟨.inl i, φ, fun y => e _⟩)
  refine of_size_le (elim_unique_witness (indicator_and h1 h2) (fun x p => binaryDecode (w + 1) (prefixCount (act x · = 1) p.1) p.2) fun x b => ?_) ?_
  · have hBinaryEncodeInverse : ∀ t : ℕ, binaryEncode (binaryDecode (w + 1) (prefixCount (act x · = 1) t)) = prefixCount (act x · = 1) t :=
      fun t => binaryEncode_binaryDecode (hct x t)
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨hb, ho'⟩
      have hb' : b = fun p => binaryDecode (w + 1) (prefixCount (act x · = 1) p.1) p.2 := by
        funext ⟨t, k⟩
        exact congrFun (eq_binaryDecode_of_encode_eq (hb t)) k
      refine ⟨hb', ?_⟩
      subst hb'
      rw [eq_indicator_iff_one_iff, ho']
      simp [prefixCount_card, binaryEncode_binaryDecode hn, wt]
      convert Iff.rfl using 2
      rw [binaryEncode_binaryDecode]
      · congr
      · exact (Finset.card_le_univ _).trans_lt hIndexJ
    · rintro ⟨rfl, hq⟩
      refine ⟨fun t => hBinaryEncodeInverse t, ?_⟩
      rw [eq_indicator_iff_one_iff] at hq
      rw [hq]; simp [prefixCount_card, binaryEncode_binaryDecode hn, wt]
      convert Iff.rfl using 2
      rw [binaryEncode_binaryDecode]
      · congr
      · exact (Finset.card_le_univ _).trans_lt hIndexJ
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (card J), Nat.zero_le w]

lemma auxSpace_weightClass_indicator {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, DependsOnOneCoord (act · i)) (ho : DependsOnOneCoord o)
    (hIndexJ : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    hasSizeBound (50 * (card J + 1) * (j + k + 2)) fun x => indicator2 (o x = indicator2 (InThresholdInterval a κ (wt (act x)))) := by
  classical
  have : Nonempty (ι ⊕ Bool) := ⟨.inr false⟩
  have hJ' : card J < 2 ^ (j + k + 1 + 1) := by
    have : 2 ^ j * a ≤ 2 ^ (j + k) := by rw [pow_add]; exact Nat.mul_le_mul_left _ hk
    have h2 : 2 ^ (j + k + 1 + 1) = 4 * 2 ^ (j + k) := by ring
    have h3 : 0 < 2 ^ (j + k) := by positivity
    omega
  have ha' : ∀ i, DependsOnOneCoord fun y : ι ⊕ Bool → F => act (fun l => y (.inl l)) i := fun i => by
    obtain ⟨l, φ, e⟩ := ha i; exact ⟨.inl l, φ, fun y => e _⟩
  have h1 := auxSpace_threshold_indicator (o := fun y => y (.inr false)) (n := dyadicThreshold a κ) ha' ⟨.inr false, id, fun _ => rfl⟩ hJ'
    (upper_bound (by omega) hk)
  have h2 := auxSpace_threshold_indicator (o := fun y => y (.inr true)) (n := dyadicThreshold a (κ + 1)) ha' ⟨.inr true, id, fun _ => rfl⟩ hJ'
    (upper_bound (by omega) hk)
  have h3 := atom_relation (f := fun y : ι ⊕ Bool → F => o fun i => y (.inl i)) (g := fun y => y (.inr false))
    (k := fun y => y (.inr true)) (by obtain ⟨l, φ, e⟩ := ho; exact ⟨.inl l, φ, fun y => e _⟩)
    ⟨.inr false, id, fun _ => rfl⟩ ⟨.inr true, id, fun _ => rfl⟩ (fun o p q => (o = 1 ↔ p ≠ 1 ∧ q = 1))
  refine of_size_le (elim_unique_witness (indicator_and (indicator_and h1 h2) h3)
    (fun x b => if b then indicator2 (wt (act x) < dyadicThreshold a (κ + 1)) else indicator2 (wt (act x) < dyadicThreshold a κ)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨hf, ht⟩, hc⟩
      refine ⟨funext fun b' => ?_, ?_⟩
      · cases b' <;> simp [hf, ht]
      · rw [eq_indicator_iff_one_iff, hc, hf, ht]
        simp only [ne_eq, indicator_eq_one_iff, InThresholdInterval, not_lt]
    · rintro ⟨rfl, hq⟩
      rw [eq_indicator_iff_one_iff] at hq
      simp only [Bool.false_eq_true, ↓reduceIte, true_and, hq, ne_eq, indicator_eq_one_iff, InThresholdInterval, not_lt]
  · simp only [Fintype.card_bool]
    nlinarith [Nat.zero_le (card J), Nat.zero_le (j + k)]

end

end
end AuxiliaryTheory.SignedSumProduct.PairCode
