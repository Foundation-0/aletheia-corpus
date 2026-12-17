/- Reading edition
Bounds circuit sizes for indicators built from single-coordinate inputs, covering binary
encodings of digit vectors, padding, sums of encodings, table lookups, counting
conditions, conditionals and bounded formulas over a two-element field.
-/

module

public import P.Auxiliary.C.CountingCircuitsAndNameIdentification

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
variable [Val]
variable {ι κ : Type} {s s' : ℕ}


lemma circuit_comp_coords {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, DependsOnOneCoord (g · k))
    (Φ : (K → F) → LaurentPoly) (hΦ : ∀ x, IsSign (Φ x) := by solve_witt_identities) :
    hasSizeBound (8 * 2 ^ card K) fun x => Φ (g x) := by
  exact (representable_sign_table K Φ hΦ).comp hg
lemma circuit_indicator_eq {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, DependsOnOneCoord (f · k))
    (hg : ∀ k, DependsOnOneCoord (g · k)) :
    hasSizeBound (card K) fun x => indicator2 (f x = g x) := by
  exact (indicator_forall fun k => atom_relation (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp)
    fun x => bool_indicator_congr funext_iff.symm
lemma binaryEncode_succ {n} (c : Fin (n + 1) → F) : binaryEncode c = (c 0).val + 2 * binaryEncode fun i => c i.succ := by
  simp only [binaryEncode_eq_sum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
lemma eq_binaryDecode_of_encode_eq {n k} {a : Fin n → F} (h : binaryEncode a = k) : a = binaryDecode n k := by
  subst h; exact binaryEncode_injective (binaryEncode_binaryDecode (binaryEncode_lt_two_pow a)).symm

lemma circuit_sum_encodings [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, DependsOnOneCoord (a · j i)) (ho : ∀ i, DependsOnOneCoord (o · i)) :
    hasSizeBound (300 * (card J + 1) * (w + 1)) fun x => indicator2 (binaryEncode (o x) = ∑ j, binaryEncode (a x j)) := by
  suffices H : ∀ (S : Finset J) {ι : Type} [Nonempty ι] {a : (ι → F) → J → Fin w → F}
      {o : (ι → F) → Fin w → F}, (∀ j i, DependsOnOneCoord (a · j i)) → (∀ i, DependsOnOneCoord (o · i)) →
      hasSizeBound (300 * (#S + 1) * (w + 1)) fun x => indicator2 (binaryEncode (o x) = ∑ j ∈ S, binaryEncode (a x j)) by
    simpa using H univ ha ho
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine (binary_add_circuit w (a := o) (b := o) (c := o) (ci := fun _ => 0) ho ho ho (DependsOnOneCoord.const _)).mono
      (by simp; omega) fun x => bool_indicator_congr ?_
    simp
  | @insert j S hj ih =>
    intro ι _ a o ha ho
    refine of_size_le (elim_unique_witness (B := Fin w) (indicator_and (ih (a := fun y => a fun i => y (.inl i))
      (o := fun y i => y (.inr i)) (fun j i => (ha j i).reindex2 _) fun i => DependsOnOneCoord.coord3 _)
      (binary_add_circuit w (a := fun y => a (fun i => y (.inl i)) j) (b := fun y i => y (.inr i))
        (c := fun y => o fun i => y (.inl i)) (ci := fun _ => 0) (fun i => (ha j i).reindex2 _)
        (fun i => DependsOnOneCoord.coord3 _) (fun i => (ho i).reindex2 _) (DependsOnOneCoord.const _)))
      (fun x => binaryDecode w (∑ j ∈ S, binaryEncode (a x j))) fun x b => ?_) (by simp [hj]; nlinarith)
    simp only [Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, add_zero, Finset.sum_insert hj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨eq_binaryDecode_of_encode_eq h1, by rw [← h1]; exact h2⟩
    · rintro ⟨rfl, h2⟩
      have : ∑ j ∈ S, binaryEncode (a x j) < 2 ^ w := by have := binaryEncode_lt_two_pow (o x); omega
      rw [binaryEncode_binaryDecode this]; exact ⟨rfl, h2⟩

def tensorPow_regroup {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma binaryEncode_padTo {n w} (h : n ≤ w) (a : Fin n → F) : binaryEncode (tensorPow_regroup w a) = binaryEncode a := by
  let g : ℕ → ℕ := fun j => if h : j < n then (a ⟨j, h⟩).val * 2 ^ j else 0
  have e1 : binaryEncode (tensorPow_regroup w a) = ∑ j ∈ range w, g j := by
    rw [binaryEncode_eq_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [tensorPow_regroup, g]; split_ifs <;> simp
  have e2 : binaryEncode a = ∑ j ∈ range n, g j := by
    rw [binaryEncode_eq_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [g, i.2]
  rw [e1, e2]
  exact (Finset.sum_subset (range_mono h) fun j _ hj =>
    by simp only [g, dif_neg (by simpa using hj : ¬ j < n)]).symm
lemma dependsOnOneCoord_padTo [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, DependsOnOneCoord (a · i)) (i) :
    DependsOnOneCoord fun x => tensorPow_regroup w (a x) i := by
  unfold tensorPow_regroup; exact DependsOnOneCoord.dite2 (fun _ => h _) fun _ => DependsOnOneCoord.const 0

lemma circuit_substitute_encoded {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (hWitness : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : hasSizeBound s fun x : ι ⊕ G × Fin w → F =>
      indicator2 (∀ g, binaryEncode (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : hasSizeBound s' fun x : ι ⊕ G × Fin w → F =>
      indicator2 (p (fun i => x (.inl i)) fun g => binaryEncode fun i => x (.inr (g, i)))) :
    hasSizeBound (card G * w + (s + s')) fun x => indicator2 (p x (v x)) := by
  have hv' : ∀ x g, binaryEncode (binaryDecode w (v x g)) = v x g := fun x g => binaryEncode_binaryDecode (hWitness x g)
  refine of_size_le (elim_unique_witness (indicator_and h h') (fun x q => binaryDecode w (v x q.1) q.2) fun x b => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (eq_binaryDecode_of_encode_eq (hb q.1)) q.2,
    by rintro rfl g; exact hv' x g⟩).trans (and_congr_right ?_)
  rintro rfl; simp [hv']

lemma circuit_lookup_eq [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, DependsOnOneCoord (a · j k)) (ho : ∀ j k, DependsOnOneCoord (o · j k))
    (hg : ∀ j k, DependsOnOneCoord (g · j k)) :
    hasSizeBound (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => indicator2 (∀ j, o x j = g x (a x j)) := by
  refine (consistency_rule ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id)
    (fun x => Sum.elim (o x) (g x)) (by simpa using h)
    (by rintro (j | y) k; exacts [ha j k, DependsOnOneCoord.const _])
    (by rintro (j | y) k; exacts [ho j k, hg y k])).mono (by simp)
    fun x => bool_indicator_congr ⟨fun H j => H (.inl j) (.inr (a x j)) rfl, ?_⟩
  rintro H (j | y) (j' | y') e <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at e ⊢
  · rw [H, H, e]
  · rw [H, e]
  · rw [H, e]
  · rw [e]

lemma circuit_count_le {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F}
    (ha : ∀ j, DependsOnOneCoord (act · j)) (hIndexJ : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    hasSizeBound (20 * (card J + 1) * (w + 1)) fun x => indicator2 (prefixCount (act x · = 1) (card J) ≤ n) := by
  haveI : Nonempty (ι ⊕ Fin (card J + 1) × Fin (w + 1)) := ⟨.inr (0, 0)⟩
  have hct : ∀ x t, prefixCount (act x · = 1) t < 2 ^ (w + 1) := fun x t =>
    (card_le_univ _).trans_lt hIndexJ
  refine of_size_le (elim_unique_witness (indicator_and (prefix_count_circuit (act := fun y => act fun i => y (.inl i))
      (r := fun y t k => y (.inr (t, k))) (fun j => (ha j).reindex2 _) fun t k => DependsOnOneCoord.coord3 _)
    (Carry2.binary_lt_with_carry (w + 1) (a := fun y k => y (.inr (Fin.last _, k)))
      (b := fun _ => binaryDecode (w + 1) n) (ci := fun _ => 1) (co := fun _ => 1) (fun k => DependsOnOneCoord.coord3 _)
      (fun k => DependsOnOneCoord.const _) (DependsOnOneCoord.const _) (DependsOnOneCoord.const _)))
    (fun x q => binaryDecode (w + 1) (prefixCount (act x · = 1) q.1) q.2) fun x b => ?_) ?_
  · have hv' : ∀ t, binaryEncode (binaryDecode (w + 1) (prefixCount (act x · = 1) t)) = prefixCount (act x · = 1) t :=
      fun t => binaryEncode_binaryDecode (hct x t)
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (eq_binaryDecode_of_encode_eq (hb q.1)) q.2,
      by rintro rfl t; exact hv' t⟩).trans (and_congr_right ?_)
    rintro rfl
    simp [hv', binaryEncode_binaryDecode hn, ← le_iff_lt_or_eq]
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (card J * w)]

lemma circuit_four_input_pred {ι : Type} {a b c e : (ι → F) → F} (ha : DependsOnOneCoord a) (hb : DependsOnOneCoord b) (hc : DependsOnOneCoord c) (he : DependsOnOneCoord e)
    (p : F → F → F → F → Prop) : hasSizeBound 128 fun x => indicator2 (p (a x) (b x) (c x) (e x)) := by
  exact (circuit_comp_coords (K := Bool × Bool) (g := fun x k => match k with
    | (false, false) => a x | (false, true) => b x | (true, false) => c x | (true, true) => e x)
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun y =>
      indicator2 (p (y (false, false)) (y (false, true)) (y (true, false)) (y (true, true)))).mono
    (by simp) fun x => rfl
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma compact_congr (h : ∀ j, S j → v j = v' j) : valueAtRank S v = valueAtRank S v' := by
  funext i; unfold valueAtRank; split_ifs with hi
  · exact h _ hi.choose_spec.1
  · rfl
lemma compact_apply_comm {K : Type} (v : J → K → F) (i k) : valueAtRank S v i k = valueAtRank S (v · k) i := by
  unfold valueAtRank; split_ifs <;> rfl
lemma indicator_eq_one_iff {p : Prop} : (indicator2 p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [indicator2, hp]
end
lemma extend_zero_eq_iff {α β : Type} (s : α ↪ β) (f g : α → F) :
    (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔ ∀ a, f a = g a := by
  simp only [← funext_iff]; exact (Function.extend_injective s.injective 0).eq_iff
lemma dependsOnOneCoord_extend {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    DependsOnOneCoord fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := by
  unfold Function.extend; exact DependsOnOneCoord.dite2 (fun _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.const 0

lemma circuit_partial_apply {D : Type} {Φ : (D ⊕ ι → F) → LaurentPoly} (h : hasSizeBound s Φ) (d : D → F) :
    hasSizeBound (s + 2) fun x => Φ (Sum.elim d x) := by
  haveI : Nonempty (ι ⊕ Unit) := ⟨.inr ()⟩
  refine (sum_aux_vars (B := Unit) ((atom_relation (DependsOnOneCoord.coord3 (.inr ())) (DependsOnOneCoord.coord3 (.inr ())) (DependsOnOneCoord.coord3 (.inr ()))
    fun a _ _ => a = 0).mul (h.comp (g := fun y : ι ⊕ Unit → F => Sum.elim d fun i => y (.inl i))
      (by rintro (j | i); exacts [DependsOnOneCoord.const _, DependsOnOneCoord.coord3 _])))).mono
    (by rw [Fintype.card_unit]; omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit F) _ (fun c => indicator2 (c = 0) * Φ (Sum.elim d x))
    fun _ => rfl).trans (by simp)

lemma exists_pow_le_two_pow (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt (2 * a) one_lt_two).eventually
      (gt_mem_nhds zero_lt_one))
  refine ⟨N + κ + 2, fun b hb => ?_⟩
  have h1 : ((b : ℝ) ^ (2 * a) / 2 ^ b) < 1 := hN b (by omega)
  rw [div_lt_one (by positivity)] at h1
  have h3 : κ * b + 2 ≤ b ^ 2 := by nlinarith [Nat.mul_le_mul_right b (show κ + 2 ≤ b by omega)]
  calc (κ * b + 2) ^ a ≤ (b ^ 2) ^ a := Nat.pow_le_pow_left h3 a
    _ = b ^ (2 * a) := by rw [← pow_mul]
    _ ≤ 2 ^ b := by exact_mod_cast h1.le

lemma circuit_ite {Φ Ψ : (ι → F) → LaurentPoly} {b : (ι → F) → F} (hb : DependsOnOneCoord b) (h : hasSizeBound s Φ) (h' : hasSizeBound s' Ψ) :
    hasSizeBound (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x := by
  refine ((conditional_rule _ _ _ _ hb h).mul (conditional_rule _ _ _ _ (hb.map (· + 1)) h')).mono le_rfl fun x => ?_
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (b x) with e | e <;>
    simp [e, show (1 + 1 : F) ≠ 1 by decide]

lemma ite_indicator_eq (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then indicator2 p else indicator2 q : LaurentPoly) = indicator2 ((c → p) ∧ (¬ c → q)) := by
  by_cases hc : c <;> simp [hc]
lemma circuit_of_bounded_formula {A : ℕ} {Φ : (ι → F) → LaurentPoly} (h : DependsOnAtMost A Φ) (hΦ : ∀ x, IsSign (Φ x) := by solve_witt_identities) :
    hasSizeBound (8 * 2 ^ A) Φ := by
  obtain ⟨S, hS, hSProp⟩ := h
  refine of_size_le (s := 8 * 2 ^ Fintype.card S) (congr_fun2 (circuit_comp_coords (K := S)
    (g := fun (x : ι → F) k => x k) (fun k => DependsOnOneCoord.coord3 _)
    (fun y => Φ fun i => if h : i ∈ S then y ⟨i, h⟩ else 0) fun y => hΦ _)
      fun x => hSProp x (fun i => if h : i ∈ S then x i else 0) fun i hi => by rw [dif_pos hi]) ?_
  exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right two_pos (by simpa using hS))
lemma sum_indicator_support_eq_extend {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → LaurentPoly) :
    ∑ y, indicator2 (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) := by
  refine (Fintype.sum_of_injective (fun y => Function.extend e y 0) (fun y z h => ?_) _ _
    (fun y hy => ?_) fun y => ?_).symm
  · ext a; simpa [e.injective.extend_apply] using congrFun h (e a)
  · by_contra hNonzero
    refine hy ⟨fun a => y (e a), funext fun p => ?_⟩
    by_cases hp : ∃ a, e a = p
    · obtain ⟨a, rfl⟩ := hp; exact e.injective.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hp).trans (of_indicator_ne_zero (left_ne_zero_of_mul hNonzero) p hp).symm
  · have hz : ∀ p, (¬ ∃ a, e a = p) → Function.extend e y 0 p = 0 :=
      fun p hp => Function.extend_apply' _ _ _ hp
    rw [bool_indicator_of_true hz, one_mul]

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def size2 (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma sum_sum_elim {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → LaurentPoly) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  exact sum_sum_type_fun f
lemma zmod2_eq_zero_or_one (a : F) : a = 0 ∨ a = 1 := by
  revert a; decide

end
end AuxiliaryTheory.SignedSumProduct
