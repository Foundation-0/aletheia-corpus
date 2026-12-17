/- Reading edition
Proves size bounds for indicator gadgets expressing conjunctions, weight thresholds,
fiber-count growth failures and binary-code relations, using offset fiber indexing to
reduce per-level counting conditions to finitely many slots.
-/

module
public import P.Auxiliary.R.RankMatchingTensorContraction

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
open DecodeBudget
variable [Val] {ι J J' R CodeBit P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma auxiliary_forall {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, hasSizeBound (s j) fun x => indicator2 (p j x)) :
    hasSizeBound (∑ j, s j) fun x => indicator2 (∀ j, p j x) := by
  exact (hasSizeBound.prod_sum_size h).mono le_rfl fun x => prod_boolIndicator _

lemma shifted_auxiliary_prod {s : J → ℕ} {Θ : J → (BinaryVector T → ι → F) → LaurentPoly} (h : ∀ j, hasTranslationInvariantSize (s j) (Θ j)) :
    hasTranslationInvariantSize (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, hasTranslationInvariantSize (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact translated_mono_congr (local_rules.loc (representable_one (s := 0))) (by simp) fun x => by simp
    | insert a S ha ih =>
      exact translated_mono_congr (local_rules.mul (h a) ih) (by rw [Finset.sum_insert ha]) fun x => Finset.prod_insert ha
  exact key univ

lemma auxiliary_exists_one_iff [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, DependsOnOneCoord (a · j)) (ho : DependsOnOneCoord o) :
    hasSizeBound (5 * card J + 1) fun x => indicator2 (o x = 1 ↔ ∃ j, a x j = 1) := by
  have H := Carry2.binary_lt_with_carry (card J) (a := fun _ _ => 0) (b := fun x i => a x ((Fintype.equivFin J).symm i))
    (ci := fun _ => 0) (co := o) (fun _ => Comp.DependsOnOneCoord.const 0) (fun i => ha _) (Comp.DependsOnOneCoord.const 0) ho
  refine congr_fun2 H fun x => bool_indicator_congr (iff_congr Iff.rfl ?_)
  have z : ∀ {n} (b : Fin n → F), binaryEncode b = 0 ↔ b = fun _ => 0 := fun b => by
    rw [← binaryEncode_injective.eq_iff, show binaryEncode (fun _ : Fin _ => (0 : F)) = 0 by simp [binaryEncode_eq_sum]]
  rw [show binaryEncode (fun _ : Fin (card J) => (0 : F)) = 0 from (z _).2 rfl]
  simp only [zero_ne_one, and_false, or_false, Nat.pos_iff_ne_zero, ne_eq, z, funext_iff, not_forall]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨Fintype.equivFin J i, by simp [hi]⟩
  · rintro ⟨j, hj⟩; exact ⟨_, (zmod2_eq_zero_or_one _).resolve_left hj⟩

lemma auxiliary_weight_threshold_iff [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, DependsOnOneCoord (a · j)) (ho : DependsOnOneCoord o)
    (hIndexJ : card J < 2 ^ w) : hasSizeBound (1006 * (card J + w + 1)) fun x => indicator2 (o x = 1 ↔ σ < wt (a x)) := by
  have hm : min σ (card J) < 2 ^ w := lt_of_le_of_lt (min_le_right _ _) hIndexJ
  have hW := weight_count_circuit (ι := ι ⊕ Fin w) (J := J) (w := w) (a := fun y j => a (fun i => y (.inl i)) j)
    (o := fun y i => y (.inr i)) (fun j => (ha j).reindex2 _) (fun i => Comp.DependsOnOneCoord.coord3 _)
  have hC := Carry2.binary_lt_with_carry w (ι := ι ⊕ Fin w) (a := fun _ => binaryDecode w (min σ (card J))) (b := fun y i => y (.inr i))
    (ci := fun _ => 0) (co := fun y => o fun i => y (.inl i)) (fun _ => Comp.DependsOnOneCoord.const _)
    (fun _ => Comp.DependsOnOneCoord.coord3 _) (Comp.DependsOnOneCoord.const 0) (ho.reindex2 _)
  have H := elim_unique_witness (q := fun x => o x = 1 ↔ σ < wt (a x)) (indicator_and hW hC) (fun x => binaryDecode w (wt (a x)))
    fun x b => by
      have hJx : wt (a x) ≤ card J := Finset.card_le_univ _
      have hw : wt (a x) < 2 ^ w := lt_of_le_of_lt hJx hIndexJ
      show (binaryEncode b = wt (a x) ∧ (o x = 1 ↔ binaryEncode (binaryDecode w (min σ (card J))) < binaryEncode b ∨
        binaryEncode (binaryDecode w (min σ (card J))) = binaryEncode b ∧ (0 : F) = 1)) ↔ _
      simp only [binaryEncode_binaryDecode hm, zero_ne_one, and_false, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨eq_binaryDecode_of_encode_eq h1, h2.trans ?_⟩
        rw [h1]; omega
      · rintro ⟨rfl, h2⟩
        refine ⟨binaryEncode_binaryDecode hw, h2.trans ?_⟩
        rw [binaryEncode_binaryDecode hw]; omega
  exact of_size_le H (by simp only [Fintype.card_fin]; omega)

def offsetFiberIndex (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev StepFiber (component2 : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // component2 r = some j}

variable {component2 : R → Option (ℕ × Bool)}
lemma fiber_count_eq_weight (κ : R → F) (j) : left_independent_input_proof component2 κ j = wt fun r : StepFiber component2 j => κ r := by
  simp only [left_independent_input_proof, wt, ← Fintype.card_subtype]
  exact (Fintype.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun r => component2 r = some j) (fun r => κ r = 1))).symm
lemma sum_offset_fiber_card_le : ∑ j : Fin k × Bool, card (StepFiber component2 (offsetFiberIndex i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨i, r, hr⟩ ⟨i', r', hr'⟩ (h : r = r')
  subst h
  have e : offsetFiberIndex i₀ i = offsetFiberIndex i₀ i' := Option.some_injective _ (hr.symm.trans hr')
  simp only [offsetFiberIndex, Prod.mk.injEq, add_right_inj] at e
  have hi : i = i' := Prod.ext (Fin.ext e.1) e.2
  subst hi; rfl
lemma fiber_zero_or_offset_index (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, left_independent_input_proof component2 κ j = 0) ∨ ∃ i : Fin k × Bool, offsetFiberIndex i₀ i = j := by
  by_cases h : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · exact Or.inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (show i₀ + (j.1 - i₀) = j.1 by omega) rfl⟩
  · left; intro κ
    simp only [left_independent_input_proof, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro r - ⟨hr, -⟩
    exact h (hl r j hr)
lemma not_growth_iff_exists_heavy_fiber (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ Good σ component2 κ ↔ ∃ i : Fin k × Bool, σ < left_independent_input_proof component2 κ (offsetFiberIndex i₀ i) := by
  simp only [Good, not_forall, not_le]
  constructor
  · rintro ⟨j, hj⟩
    rcases fiber_zero_or_offset_index hl j with h | ⟨i, rfl⟩
    · rw [h κ] at hj; exact absurd hj (Nat.not_lt_zero _)
    · exact ⟨i, hj⟩
  · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
lemma fiber_sum_bound_iff_offset (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, left_independent_input_proof component2 (κ q) (offsetFiberIndex i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  rcases fiber_zero_or_offset_index hl j with h0 | ⟨i, rfl⟩
  · simp [h0]
  · exact h i

lemma count_growth_failures_le {σ₁ N : ℕ} (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ σ) : predCount (fun q => ¬ Good σ₁ component2 (κ q)) ≤ N := by
  have h1 : (σ₁ + 1) * predCount (fun q => ¬ Good σ₁ component2 (κ q)) ≤
      ∑ q, ∑ i : Fin k × Bool, left_independent_input_proof component2 (κ q) (offsetFiberIndex i₀ i) := by
    unfold predCount
    rw [mul_comm, ← smul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ (fun q => ∑ i : Fin k × Bool, left_independent_input_proof component2 (κ q) (offsetFiberIndex i₀ i)) _
      fun q hq => ?_) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    have hq' : ¬ Good σ₁ component2 (κ q) := by simpa using hq
    obtain ⟨i, hi⟩ := (not_growth_iff_exists_heavy_fiber hl _).1 hq'
    exact le_trans hi (Finset.single_le_sum (f := fun i => left_independent_input_proof component2 (κ q) (offsetFiberIndex i₀ i))
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  have h2 : ∑ q, ∑ i : Fin k × Bool, left_independent_input_proof component2 (κ q) (offsetFiberIndex i₀ i) ≤ 2 * k * σ := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ i : Fin k × Bool, σ := Finset.sum_le_sum fun i _ => hκ _
      _ = 2 * k * σ := by simp [mul_comm]
  by_contra H
  push Not at H
  nlinarith

lemma auxiliary_growth_failure_iff [Nonempty ι] (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, DependsOnOneCoord (κ · r)) (ho : DependsOnOneCoord o) :
    hasSizeBound (3000 * (card R + (k + 1) * (w + 1))) fun x => indicator2 (o x = 1 ↔ ¬ Good σ component2 (κ x)) := by
  have H1 := auxiliary_forall (ι := ι ⊕ (Fin k × Bool)) fun i : Fin k × Bool =>
    auxiliary_weight_threshold_iff (σ := σ) (J := StepFiber component2 (offsetFiberIndex i₀ i)) (w := w) (a := fun y r => κ (fun j => y (.inl j)) r.1)
      (o := fun y => y (.inr i)) (fun r => (hκ r.1).reindex2 _) (Comp.DependsOnOneCoord.coord3 _)
      (lt_of_le_of_lt (Fintype.card_subtype_le _) hR)
  have H2 := auxiliary_exists_one_iff (ι := ι ⊕ (Fin k × Bool)) (a := fun y i => y (.inr i)) (o := fun y => o fun j => y (.inl j))
    (fun i => Comp.DependsOnOneCoord.coord3 _) (ho.reindex2 _)
  have H := elim_unique_witness (q := fun x => o x = 1 ↔ ¬ Good σ component2 (κ x)) (indicator_and H1 H2)
    (fun x i => indicator2 (σ < left_independent_input_proof component2 (κ x) (offsetFiberIndex i₀ i))) fun x b => by
      show ((∀ i, b i = 1 ↔ σ < wt fun r : StepFiber component2 (offsetFiberIndex i₀ i) => κ x r) ∧ (o x = 1 ↔ ∃ i, b i = 1)) ↔ _
      simp only [← fiber_count_eq_weight, not_growth_iff_exists_heavy_fiber hl, funext_iff, eq_indicator_iff_one_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1).symm⟩
  refine of_size_le H ?_
  have hs := sum_offset_fiber_card_le (component2 := component2) (k := k) (i₀ := i₀)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  nlinarith

lemma shifted_auxiliary_fiber_sum_bound {Q : Type} [Fintype Q] (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, DependsOnOneCoord (κ · q r)) :
    hasTranslationInvariantSize (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : BinaryVector T → ι → F =>
      indicator2 (∀ j, ∑ q : BinaryVector T × Q, left_independent_input_proof component2 (κ (x q.1) q.2) j ≤ σ) := by
  have hb : ∀ i : Fin k × Bool, hasTranslationInvariantSize (10 ^ 5 * (card (Q × StepFiber component2 (offsetFiberIndex i₀ i)) + (T + 1) ^ 2))
      fun x : BinaryVector T → ι → F => indicator2 (∑ g, wt (fun p : Q × StepFiber component2 (offsetFiberIndex i₀ i) => κ (x g) p.1 p.2.1) ≤ σ) :=
    fun i => by
      have hc : card (Q × StepFiber component2 (offsetFiberIndex i₀ i)) ≤ 2 ^ T := by
        rw [Fintype.card_prod]
        exact le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)) hQ
      exact weight_sum_le_local (ι := ι) (T := T) (J := Q × StepFiber component2 (offsetFiberIndex i₀ i)) (a := fun x p => κ x p.1 p.2.1)
        (fun p => hκ _ _) σ hc
  have weight_prod_eq_sum_weights : ∀ {A B : Type} [Fintype A] [Fintype B] (f : A → B → F),
      wt (fun p : A × B => f p.1 p.2) = ∑ a, wt (f a) := by
    intro A B _ _ f
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  refine translated_mono_congr (shifted_auxiliary_prod hb) ?_ fun x => ?_
  · have hs := sum_offset_fiber_card_le (component2 := component2) (k := k) (i₀ := i₀)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    nlinarith
  · rw [prod_boolIndicator]
    refine bool_indicator_congr ((fiber_sum_bound_iff_offset hl (fun q : BinaryVector T × Q => κ (x q.1) q.2)).trans (forall_congr' fun i => ?_))
    rw [Fintype.sum_prod_type]
    simp only [fiber_count_eq_weight]
    exact iff_of_eq (congrArg (· ≤ σ) (Finset.sum_congr rfl fun g _ =>
      (weight_prod_eq_sum_weights fun (q : Q) (r : StepFiber component2 (offsetFiberIndex i₀ i)) => κ (x g) q r).symm))

def centeredMatrixOfCode (e : CodeBit ≃ Fin w) (n : ℕ) (t : CodeBit) : F := binaryDecode w n (e t)
lemma eq_binary_code_iff_encode_eq (e : CodeBit ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : CodeBit → F) :
    t = centeredMatrixOfCode e n ↔ binaryEncode (fun i => t (e.symm i)) = n := by
  constructor
  · rintro rfl
    simp only [centeredMatrixOfCode, Equiv.apply_symm_apply]
    exact binaryEncode_binaryDecode h
  · intro ht
    funext t'
    simpa [centeredMatrixOfCode] using congrFun (eq_binaryDecode_of_encode_eq ht) (e t')
lemma centered_matrix_of_code_inj_on (e : CodeBit ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, centeredMatrixOfCode e a = centeredMatrixOfCode e b → a = b := by
  intro a ha b hb hab
  have h1 := (eq_binary_code_iff_encode_eq e (lt_of_lt_of_le ha h) (centeredMatrixOfCode e a)).1 rfl
  have h2 := (eq_binary_code_iff_encode_eq e (lt_of_lt_of_le hb h) (centeredMatrixOfCode e a)).1 hab
  exact h1.symm.trans h2

lemma auxiliary_binary_code_relation [Nonempty ι] [Fintype CodeBit] (e : CodeBit ≃ Fin w) (hIndexJ : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ CodeBit → F} {c' : (ι → F) → J' → Bool ⊕ CodeBit → F} (hc : ∀ j t, DependsOnOneCoord (c · j t))
    (hc' : ∀ j t, DependsOnOneCoord (c' · j t)) :
    hasSizeBound (10 * (card J + card J' + 1) * (w + 1)) fun x => indicator2 (IsIntervalEncoding (centeredMatrixOfCode e) (c x) (c' x)) := by
  have hCardEq : card CodeBit = w := by simpa using Fintype.card_congr e
  have Hc := prefix_count_circuit (ι := ι ⊕ Fin (card J + 1) × Fin w) (J := J) (w := w)
    (act := fun y j => c (fun i => y (.inl i)) j (.inl true)) (r := fun y t k => y (.inr (t, k)))
    (fun j => (hc j _).reindex2 _) (fun t k => Comp.DependsOnOneCoord.coord3 _)
  have Hn : ∀ j : J, hasSizeBound (1 + card CodeBit) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      indicator2 (c (fun i => y (.inl i)) j (.inl false) = 0 ∧
        ∀ t, c (fun i => y (.inl i)) j (.inr t) = y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) :=
    fun j => indicator_and (atom_relation (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c (fun i => y (.inl i)) j (.inl false)) ((hc j _).reindex2 _)
        (Comp.DependsOnOneCoord.const 0) (Comp.DependsOnOneCoord.const 0) fun a _ _ => a = 0)
      (congr_fun2 (circuit_indicator_eq (K := CodeBit) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c (fun i => y (.inl i)) j (.inr t))
        (g := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) (fun t => (hc j _).reindex2 _)
        (fun t => Comp.DependsOnOneCoord.coord3 _)) fun y => bool_indicator_congr funext_iff.symm)
  have hJBound : ∀ j' : J', hasSizeBound (1 + (card CodeBit + (5 * w + 1))) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      indicator2 (c' (fun i => y (.inl i)) j' (.inl false) = 1 ∧
        (∀ t, c' (fun i => y (.inl i)) j' (.inr t) = binaryDecode w (slotNumber j') (e t)) ∧
        (c' (fun i => y (.inl i)) j' (.inl true) = 1 ↔
          binaryEncode (binaryDecode w (slotNumber j')) < binaryEncode (fun i => y (.inr (Fin.last _, i))) ∨
          binaryEncode (binaryDecode w (slotNumber j')) = binaryEncode (fun i => y (.inr (Fin.last _, i))) ∧ (0 : F) = 1)) :=
    fun j' => indicator_and (atom_relation (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl false)) ((hc' j' _).reindex2 _)
        (Comp.DependsOnOneCoord.const 0) (Comp.DependsOnOneCoord.const 0) fun a _ _ => a = 1)
      (indicator_and (congr_fun2 (circuit_indicator_eq (K := CodeBit) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c' (fun i => y (.inl i)) j' (.inr t))
          (g := fun _ t => binaryDecode w (slotNumber j') (e t)) (fun t => (hc' j' _).reindex2 _) (fun t => Comp.DependsOnOneCoord.const _))
          fun y => bool_indicator_congr funext_iff.symm)
        (Carry2.binary_lt_with_carry w (a := fun _ => binaryDecode w (slotNumber j')) (b := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) i => y (.inr (Fin.last _, i)))
          (ci := fun _ => 0) (co := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl true)) (fun _ => Comp.DependsOnOneCoord.const _)
          (fun _ => Comp.DependsOnOneCoord.coord3 _) (Comp.DependsOnOneCoord.const 0) ((hc' j' _).reindex2 _)))
  have H := circuit_substitute_encoded (G := Fin (card J + 1)) (w := w)
    (v := fun x g => prefixCount (fun j => c x j (.inl true) = 1) g)
    (fun x g => lt_of_le_of_lt (Finset.card_le_univ _) hIndexJ)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        ∀ t, c x j (.inr t) = binaryDecode w (n (Fin.castSucc (Fintype.equivFin J j))) (e t)) ∧
      ∀ j', c' x j' (.inl false) = 1 ∧ (∀ t, c' x j' (.inr t) = binaryDecode w (slotNumber j') (e t)) ∧
        (c' x j' (.inl true) = 1 ↔ slotNumber j' < n (Fin.last _)))
    Hc (congr_fun2 (indicator_and (indicator_forall Hn) (indicator_forall hJBound)) fun y => bool_indicator_congr ?_)
  · refine of_size_le (congr_fun2 H fun x => bool_indicator_congr ?_) ?_
    · have hrk : ∀ j, growthRate (fun j => c x j (.inl true) = 1) j =
          prefixCount (fun j => c x j (.inl true) = 1) (Fintype.equivFin J j) := fun j => rfl
      have hCountEq : prefixCount (fun j => c x j (.inl true) = 1) (card J) = predCount fun j => c x j (.inl true) = 1 := by
        rw [prefixCount_card]; unfold predCount; convert rfl
      simp only [IsIntervalEncoding, sourceRankCode, targetRankCode, funext_iff, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr,
        Bool.cond_true, Bool.cond_false, centeredMatrixOfCode, indicator_eq_one_self, Fin.val_castSucc, Fin.val_last, hCountEq, eq_indicator_iff_one_iff, hrk,
        forall_and, and_true]
      tauto
    · simp only [Fintype.card_fin, hCardEq]
      nlinarith
  · have hb : ∀ g i, y (.inr (g, i)) = binaryDecode w (binaryEncode fun i => y (.inr (g, i))) i := fun g i => congrFun (eq_binaryDecode_of_encode_eq (a := fun i => y (.inr (g, i))) rfl) i
    have hLtPow : ∀ j' : J', slotNumber j' < 2 ^ w := fun j' => lt_of_lt_of_le (slotNumber_lt_card j') hJ'
    simp only [binaryEncode_binaryDecode (hLtPow _), zero_ne_one, and_false, or_false]
    simp only [← hb]

variable [Fintype P] [Fintype W₀] {expression : (P ⊕ W₀ → F) → LaurentPoly} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma auxiliary_eval_with_fixed_inputs [Nonempty ι] (h : hasPlainSizeBound s expression) (ha : DependsOnOneCoord a) (hp : ∀ i, DependsOnOneCoord (p · i)) (hy : ∀ i, DependsOnOneCoord (y · i)) :
    hasSizeBound (10 * card W₀ + 10 * s) fun x => unselectedFactor expression (a x) (p x) (y x) := by
  have hl : ∀ i, DependsOnOneCoord fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact congr_fun2 (circuit_ite ha (circuit_indicator_eq hy fun _ => Comp.DependsOnOneCoord.const 0) ((hasSizeBound.lift h).comp hl)) fun x => rfl
lemma auxiliary_eval_with_parameters [Nonempty ι] (h : hasPlainSizeBound s expression) (ha : DependsOnOneCoord a) (hp : ∀ i, DependsOnOneCoord (p · i)) (hy : ∀ i, DependsOnOneCoord (y · i)) :
    hasSizeBound (10 * s + 10 * (card P + card W₀)) fun x => selectedFactor expression (a x) (p x) (y x) := by
  have hl : ∀ i, DependsOnOneCoord fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact congr_fun2 (circuit_ite ha ((hasSizeBound.lift h).comp hl)
    (indicator_and (circuit_indicator_eq hp fun _ => Comp.DependsOnOneCoord.const 0) (circuit_indicator_eq hy fun _ => Comp.DependsOnOneCoord.const 0))) fun x => rfl

end ValuationTheory
end
end AuxiliaryTheory.SignedSumProduct
