/- Reading edition
Encodes selected source ranks and target slots, then uses tagged matching to evaluate a
combined tensor contraction as a product of conditional sums.
-/

module
public import P.Auxiliary.F.FrameReductionComposition
public import P.Auxiliary.P.PermutationCyclesAndTaggedPairings

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace ValuationTheory
variable [Val] {J J' CodeBit P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

def slotNumber (j : J') : ℕ := Fintype.equivFin J' j

lemma slotNumber_lt_card (j : J') : slotNumber j < card J' := by
  exact (Fintype.equivFin J' j).2
lemma eq_of_slotNumber_eq {i j : J'} (h : slotNumber i = slotNumber j) : i = j := by
  exact (Fintype.equivFin J').injective (Fin.ext h)
lemma exists_slotNumber_eq {n : ℕ} (h : n < card J') : ∃ j : J', slotNumber j = n := by
  exact ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [slotNumber]⟩

def sourceRankCode (cd : ℕ → CodeBit → F) (S : J → Prop) (j : J) : Bool ⊕ CodeBit → F :=
  Sum.elim (fun b => cond b (indicator2 (S j)) 0) (cd (growthRate S j))
def targetRankCode (cd : ℕ → CodeBit → F) (S : J → Prop) (j : J') : Bool ⊕ CodeBit → F :=
  Sum.elim (fun b => cond b (indicator2 (slotNumber j < predCount S)) 1) (cd (slotNumber j))
def IsIntervalEncoding (cd : ℕ → CodeBit → F) (c : J → Bool ⊕ CodeBit → F) (c' : J' → Bool ⊕ CodeBit → F) : Prop :=
  c = sourceRankCode cd (fun j => c j (.inl true) = 1) ∧ c' = targetRankCode cd fun j => c j (.inl true) = 1
def RankMatching (c : J → Bool ⊕ CodeBit → F) (c' : J' → Bool ⊕ CodeBit → F) (v : J → Y) (v' : J' → Y) : Prop :=
  TaggedPairing (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → CodeBit → F} {S : J → Prop}

lemma valid_codes_and_selection_iff (c : J → Bool ⊕ CodeBit → F) (c' : J' → Bool ⊕ CodeBit → F) :
    IsIntervalEncoding cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = sourceRankCode cd S ∧ c' = targetRankCode cd S := by
  have key : ∀ c : J → Bool ⊕ CodeBit → F, (∀ j, c j (.inl true) = 1 ↔ S j) → (fun j => c j (.inl true) = 1) = S :=
    fun c h => funext fun j => propext (h j)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [key c h3] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    have h3 : ∀ j, sourceRankCode cd S j (.inl true) = 1 ↔ S j := fun j => by simp [sourceRankCode, indicator_eq_one_eq_prop]
    exact ⟨⟨by rw [key _ h3], by rw [key _ h3]⟩, h3⟩

lemma rankMatching_iff (hS : predCount S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : RankMatching (sourceRankCode cd S) (targetRankCode cd S) v v' ↔ ∀ j j', S j → growthRate S j = slotNumber j' → v j = v' j' := by
  have act : ∀ q : Prop, (indicator2 q : F) = 1 → q := fun q h => by rwa [indicator_eq_one_eq_prop] at h
  have hN : ∀ j, S j → growthRate S j < card J' := fun j hj => (rank_lt_card hj).trans_le hS
  constructor
  · intro H j j' hj e
    obtain ⟨i, -, ht, hr, hIProp, -⟩ := H (.inl j) (show (indicator2 (S j) : F) = 1 from bool_indicator_of_true hj)
    rcases i with i | i
    · exact (hr rfl).elim
    · have ht' : cd (growthRate S j) = cd (slotNumber i) := ht
      obtain rfl : i = j' := eq_of_slotNumber_eq ((hcd _ (hN j hj) _ (slotNumber_lt_card i) ht').symm.trans e)
      exact hIProp
  · intro H i hi
    rcases i with j | j'
    · have hj : S j := act (S j) hi
      obtain ⟨j', hj'⟩ := exists_slotNumber_eq (hN j hj)
      refine ⟨.inr j', show (indicator2 (slotNumber j' < predCount S) : F) = 1 from bool_indicator_of_true (hj' ▸ rank_lt_card hj),
        show cd (growthRate S j) = cd (slotNumber j') by rw [hj'], show (0 : F) ≠ 1 from zero_ne_one, H j j' hj hj'.symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (growthRate S j) = cd (growthRate S k) := ht
        exact .inl (congrArg _ (rank_injective hk' hj (hcd _ (hN j hj) _ (hN k hk') ht').symm))
      · have ht' : cd (growthRate S j) = cd (slotNumber k) := ht
        exact .inr (congrArg _ (eq_of_slotNumber_eq ((hcd _ (hN j hj) _ (slotNumber_lt_card k) ht').symm.trans hj'.symm)))
    · obtain ⟨j, hj, e⟩ := exists_rank_eq (act (slotNumber j' < predCount S) hi)
      refine ⟨.inl j, show (indicator2 (S j) : F) = 1 from bool_indicator_of_true hj,
        show cd (slotNumber j') = cd (growthRate S j) by rw [e], show (1 : F) ≠ 0 from one_ne_zero, (H j j' hj e).symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (slotNumber j') = cd (growthRate S k) := ht
        exact .inr (congrArg _ (rank_injective hk' hj ((hcd _ (slotNumber_lt_card j') _ (hN k hk') ht').symm.trans e.symm)))
      · have ht' : cd (slotNumber j') = cd (slotNumber k) := ht
        exact .inl (congrArg _ (eq_of_slotNumber_eq (hcd _ (slotNumber_lt_card j') _ (slotNumber_lt_card k) ht').symm))

lemma sum_rank_matched_product [Fintype Y] [Zero Y] (hS : predCount S ≤ card J') (p : J → Y) (V : Y → LaurentPoly) :
    ∑ y : J' → Y, indicator2 (∀ j j', S j → growthRate S j = slotNumber j' → p j = y j') *
      ∏ j', (if slotNumber j' < predCount S then V (y j') else indicator2 (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have hQ : ∀ y : J' → Y, (∀ j j', S j → growthRate S j = slotNumber j' → p j = y j') ↔
      ∀ j', ∀ j, selectByRank S (slotNumber j') = some j → p j = y j' := fun y => by
    simp only [select_by_rank_eq_some_iff]
    exact ⟨fun h j' j hj => h j j' hj.1 hj.2, fun h j j' hj e => h j' j ⟨hj, e⟩⟩
  have e1 : ∀ y : J' → Y, indicator2 (∀ j j', S j → growthRate S j = slotNumber j' → p j = y j') *
      ∏ j', (if slotNumber j' < predCount S then V (y j') else indicator2 (y j' = 0)) =
      ∏ j', (indicator2 (∀ j, selectByRank S (slotNumber j') = some j → p j = y j') *
        (if slotNumber j' < predCount S then V (y j') else indicator2 (y j' = 0))) := fun y => by
    rw [bool_indicator_congr (hQ y), ← prod_boolIndicator (fun j' => ∀ j, selectByRank S (slotNumber j') = some j → p j = y j'),
      ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun y _ => e1 y, sum_prod_pi (X := fun _ : J' => Y) (fun j' y => indicator2 (∀ j, selectByRank S (slotNumber j') = some j → p j = y) *
    (if slotNumber j' < predCount S then V y else indicator2 (y = 0)))]
  rw [← prod_option_elim_of_unique_fibers (fun j' : J' => selectByRank S (slotNumber j')) (fun j => if S j then V (p j) else 1) ?_]
  · refine Finset.prod_congr rfl fun j' _ => ?_
    rcases hn : selectByRank S (slotNumber j') with _ | j
    · have hc : ¬ slotNumber j' < predCount S := not_lt.2 (select_by_rank_eq_none_iff.1 hn)
      simp [hc, indicator_eq_one_eq_self]
    · obtain ⟨hj, e⟩ := select_by_rank_eq_some_iff.1 hn
      have hc : slotNumber j' < predCount S := e ▸ rank_lt_card hj
      have hi : ∀ y, (∀ j₀, some j = some j₀ → p j₀ = y) ↔ p j = y := fun y => by simp
      simp only [hc, ↓reduceIte, hi, sum_indicator_eq_mul, Option.elim, hj]
  · intro j hj
    have hS' : S j := by by_contra h; exact hj (by simp [h])
    obtain ⟨j', hj'⟩ := exists_slotNumber_eq ((rank_lt_card hS').trans_le hS)
    refine ⟨j', select_by_rank_eq_some_iff.2 ⟨hS', hj'.symm⟩, fun i hi => eq_of_slotNumber_eq ((select_by_rank_eq_some_iff.1 hi).2.symm.trans hj'.symm)⟩

def unselectedFactor (expression : (P ⊕ W₀ → F) → LaurentPoly) (a : F) (p : P → F) (w : W₀ → F) : LaurentPoly :=
  if a = 1 then indicator2 (w = 0) else expression (Sum.elim p w)
def selectedFactor (expression : (P ⊕ W₀ → F) → LaurentPoly) (a : F) (p : P → F) (w : W₀ → F) : LaurentPoly :=
  if a = 1 then expression (Sum.elim p w) else indicator2 (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype CodeBit]

lemma sum_unselectedFactor_mul (expression : (P ⊕ W₀ → F) → LaurentPoly) {E : (W₀ → F) → LaurentPoly} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, unselectedFactor expression (indicator2 s) p w * E w = if s then 1 else ∑ w, expression (Sum.elim p w) * E w := by
  by_cases hs : s
  · simp [unselectedFactor, hs, sum_indicator_eq_mul_right, h]
  · simp [unselectedFactor, hs]
lemma sum_selectedFactor_mul (expression : (P ⊕ W₀ → F) → LaurentPoly) {E : (W₀ → F) → LaurentPoly} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, selectedFactor expression (indicator2 s) p w * E w = if s then ∑ w, expression (Sum.elim p w) * E w else indicator2 (p = 0) := by
  by_cases hs : s
  · simp [selectedFactor, hs]
  · rw [bool_indicator_of_false hs]
    simp only [selectedFactor, hs, zero_ne_one, ↓reduceIte, ← indicator_mul, mul_assoc]
    rw [← Finset.mul_sum, sum_indicator_eq_mul_right, h, mul_one]

def combinedTensor (cd : ℕ → CodeBit → F) (R₀ : (P ⊕ W₀ → F) → LaurentPoly) (R₁ : (P ⊕ W₁ → F) → LaurentPoly) (S : J → Prop) (p : J → P → F)
    (c : J → Bool ⊕ CodeBit → F) (c' : J' → Bool ⊕ CodeBit → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) : LaurentPoly :=
  indicator2 (IsIntervalEncoding cd c c') * ((∏ j, indicator2 (c j (.inl true) = 1 ↔ S j) * unselectedFactor R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', selectedFactor R₁ (c' j' (.inl true)) (y j') (w' j'))

theorem sum_combinedTensor_eq_product (hS : predCount S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → LaurentPoly) (R₁ : (P ⊕ W₁ → F) → LaurentPoly) {E₀ : (W₀ → F) → LaurentPoly} {E₁ : (W₁ → F) → LaurentPoly} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {portValue : (P → F) → Y} (hp : portValue.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ CodeBit → F, ∑ y, ∑ w, ∑ w', combinedTensor cd R₀ R₁ S p c c' y w w' *
      (indicator2 (RankMatching c c' (fun j => portValue (p j)) fun j => portValue (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  classical
  have hEvalEq : ∀ (c : J → Bool ⊕ CodeBit → F) (c' : J' → Bool ⊕ CodeBit → F) (y : J' → P → F) (w : J → W₀ → F)
      (w' : J' → W₁ → F), combinedTensor cd R₀ R₁ S p c c' y w w' = indicator2 (c = sourceRankCode cd S) * indicator2 (c' = targetRankCode cd S) *
      ((∏ j, unselectedFactor R₀ (c j (.inl true)) (p j) (w j)) * ∏ j', selectedFactor R₁ (c' j' (.inl true)) (y j') (w' j')) := by
    intro c c' y w w'
    have key : indicator2 (IsIntervalEncoding cd c c') * indicator2 (∀ j, c j (.inl true) = 1 ↔ S j) = (indicator2 (c = sourceRankCode cd S) * indicator2 (c' = targetRankCode cd S) : LaurentPoly) := by
      rw [indicator_mul, bool_indicator_congr (valid_codes_and_selection_iff c c'), ← indicator_mul]
    rw [combinedTensor, Finset.prod_mul_distrib, prod_boolIndicator, ← key]
    ring
  rw [Finset.sum_eq_single (sourceRankCode cd S) (fun c _ hc => by simp [hEvalEq, hc]) (by simp),
    Finset.sum_eq_single (targetRankCode cd S) (fun c _ hc => by simp [hEvalEq, hc]) (by simp)]
  simp only [hEvalEq, bool_indicator_congr (rankMatching_iff hS hcd _ _), hp.eq_iff, boolIndicator_true, one_mul]
  simp only [sourceRankCode, targetRankCode, Sum.elim_inl, Bool.cond_true]
  calc _ = ∑ y : J' → P → F, indicator2 (∀ j j', S j → growthRate S j = slotNumber j' → p j = y j') *
          ((∏ j, ∑ x, unselectedFactor R₀ (indicator2 (S j)) (p j) x * E₀ x) *
            ∏ j', ∑ x, selectedFactor R₁ (indicator2 (slotNumber j' < predCount S)) (y j') x * E₁ x) := Finset.sum_congr rfl fun y _ => by
        rw [← sum_prod_pi (X := fun _ : J => W₀ → F) (fun j x => unselectedFactor R₀ (indicator2 (S j)) (p j) x * E₀ x),
          ← sum_prod_pi (X := fun _ : J' => W₁ → F) (fun j' x => selectedFactor R₁ (indicator2 (slotNumber j' < predCount S)) (y j') x * E₁ x),
          Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        simp only [Finset.prod_mul_distrib]
        ring
    _ = (∑ y : J' → P → F, indicator2 (∀ j j', S j → growthRate S j = slotNumber j' → p j = y j') *
          ∏ j', (if slotNumber j' < predCount S then ∑ w, R₁ (Sum.elim (y j') w) * E₁ w else indicator2 (y j' = 0))) *
        ∏ j, (if S j then 1 else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [sum_unselectedFactor_mul R₀ h₀, sum_selectedFactor_mul R₁ h₁]
      ring
    _ = _ := by
      have hs := sum_rank_matched_product (J' := J') hS p (fun x => ∑ w, R₁ (Sum.elim x w) * E₁ w)
      rw [hs, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp

end ValuationTheory
end
end AuxiliaryTheory.SignedSumProduct
