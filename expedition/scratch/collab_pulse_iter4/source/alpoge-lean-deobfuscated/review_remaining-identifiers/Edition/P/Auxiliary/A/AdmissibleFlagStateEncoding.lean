/- Reading edition
Encodes expansion states as flag-and-name vectors injectively, defines lower and upper
flag count windows, and proves admissible flag sums reduce to admissible state assignments
with small indicator size.
-/

module
public import P.Auxiliary.S.SignedDigitExpansionGadget
public import P.Auxiliary.F.FamilySizeWithAdviceClosure

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.GroupTensor
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev TriBits := Fin 3 ⊕ Bool
abbrev fail {IsPlaneNorm : Type} : TriBits ⊕ IsPlaneNorm := .inl (.inr true)

variable {J z κ : ℕ} {StepIndex IsPlaneNorm : Type} [Fintype StepIndex] [Fintype IsPlaneNorm]

def MatchesTermFlag (st : ExpansionTermIndex J z) (f : TriBits) : Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
def encodeState (nm : ExpansionTermIndex J z ↪ (IsPlaneNorm → F)) (st : ExpansionTermIndex J z) : TriBits ⊕ IsPlaneNorm → F := Sum.elim (fun f => indicator2 (MatchesTermFlag st f)) (nm st)

lemma encode_state_injective (nm : ExpansionTermIndex J z ↪ (IsPlaneNorm → F)) : (encodeState nm).Injective := fun _ _ h =>
  nm.injective (funext fun k => congrFun h (.inr k))
lemma encode_state_flag_eq_one_iff (nm : ExpansionTermIndex J z ↪ (IsPlaneNorm → F)) (st : ExpansionTermIndex J z) (f : TriBits) : encodeState nm st (.inl f) = 1 ↔ MatchesTermFlag st f := @indicator_eq_one_iff Val.empty2 _

def flagCount (c : StepIndex → TriBits ⊕ IsPlaneNorm → F) (f : TriBits) : ℕ := #{b | c b (.inl f) = 1}
def flagLowerBound (κ m : ℕ) (s : TriState) (f : TriBits) : ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b => cond b m 0)
def flagUpperBound (κ m : ℕ) (s : TriState) (f : TriBits) : ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2 * κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
def AdmissibleFlags (κ : ℕ) (s : TriState) (c : StepIndex → TriBits ⊕ IsPlaneNorm → F) : Prop :=
  ∀ f, flagLowerBound κ (card StepIndex) s f ≤ flagCount c f ∧ flagCount c f ≤ flagUpperBound κ (card StepIndex) s f

lemma AdmissibleFlags.fail_count_le {c : StepIndex → TriBits ⊕ IsPlaneNorm → F} (h : AdmissibleFlags κ none c) : #{b | c b fail = 1} ≤ 2 * κ := (h (.inr true)).2

lemma flag_count_le_card (c : StepIndex → TriBits ⊕ IsPlaneNorm → F) (f : TriBits) : flagCount c f ≤ card StepIndex := card_le_univ _

lemma admissible_flags_encode_iff (nm : ExpansionTermIndex J z ↪ (IsPlaneNorm → F)) (s : TriState) (st : StepIndex → ExpansionTermIndex J z) :
    AdmissibleFlags κ s (fun b => encodeState nm (st b)) ↔ admissibleTermAssignment κ s st := by
  have hc (f : TriBits) : flagCount (fun b => encodeState nm (st b)) f = #{b | MatchesTermFlag (st b) f} := by simp only [flagCount, encode_state_flag_eq_one_iff]
  have ht : (∀ b, st b ≠ .inr none) ↔ #{b | st b = .inr none} = 0 := by simp [card_eq_zero, filter_eq_empty_iff]
  have hg : (∀ b j, st b ≠ .inl j) ↔ card StepIndex ≤ #{b | ∀ j, st b ≠ .inl j} := by
    rw [← card_univ, (card_filter_le _ _).ge_iff_eq, card_filter_eq_iff]; simp
  have hfl : #{b | ∀ j, st b ≠ .inl j} ≤ card StepIndex := card_le_univ _
  have hn : #{b | st b = .inr none} ≤ card StepIndex := card_le_univ _
  have hd (c : Fin 3) : auxNode st c ≤ card StepIndex := card_le_univ _
  have hu : #{b | st b = .inr none} = 0 → auxNode st 2 = 0 → #{b | ∀ j, st b ≠ .inl j} ≤ auxNode st 0 + auxNode st 1 := by
    intro h1 h2
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies] at h1
    simp only [auxNode, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_exists] at h2
    simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
    rcases hs : st b with j | _ | ⟨c, k⟩
    · exact absurd hs (hb j)
    · exact (h1 hs).elim
    · fin_cases c
      · exact .inl ⟨k, rfl⟩
      · exact .inr ⟨k, rfl⟩
      · exact (h2 k hs).elim
  have e0 (c : Fin 3) : #{b | MatchesTermFlag (st b) (.inl c)} = auxNode st c := by
    unfold auxNode; congr 1; ext; simp [MatchesTermFlag]
  have e1 : #{b | MatchesTermFlag (st b) (.inr false)} = #{b | st b = .inr none} := by
    congr 1; ext; simp [MatchesTermFlag]
  have e2 : #{b | MatchesTermFlag (st b) (.inr true)} = #{b | ∀ j, st b ≠ .inl j} := by
    congr 1; ext; simp [MatchesTermFlag]
  rcases s with _ | _ | _ <;>
    simp only [AdmissibleFlags, admissibleTermAssignment, flagLowerBound, flagUpperBound, hc, e0, e1, e2, Sum.forall, Fin.forall_fin_succ, Bool.forall_bool, ht, hg,
      Option.elim, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true, Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  all_goals have := hd 0; have := hd 1; have := hd 2; omega

lemma sum_admissible_flags_eq (nm : ExpansionTermIndex J z ↪ (IsPlaneNorm → F)) (s : TriState) (T : StepIndex → (TriBits ⊕ IsPlaneNorm → F) → LaurentPoly)
    (hT : ∀ b c, (¬ ∃ st, encodeState nm st = c) → T b c = 0) :
    ∑ c : StepIndex → TriBits ⊕ IsPlaneNorm → F, indicator2 (AdmissibleFlags κ s c) * ∏ b, T b (c b) =
      ∑ st : StepIndex → ExpansionTermIndex J z, indicator2 (admissibleTermAssignment κ s st) * ∏ b, T b (encodeState nm (st b)) := by
  symm
  refine Fintype.sum_of_injective (fun st b => encodeState nm (st b))
    (fun _ _ h => funext fun b => encode_state_injective nm (congrFun h b)) _ _ (fun c hc => ?_) fun st => by rw [admissible_flags_encode_iff]
  obtain ⟨b, hb⟩ : ∃ b, ¬ ∃ st, encodeState nm st = c b := by
    by_contra! h
    exact hc ⟨fun b => (h b).choose, funext fun b => (h b).choose_spec⟩
  rw [prod_eq_zero (mem_univ b) (hT b _ hb), mul_zero]

variable [Val] {ι : Type} [Nonempty ι]

lemma count_range_indicator_small {w : ℕ} {act : (ι → F) → StepIndex → F} (ha : ∀ j, DependsOnOneCoord (act · j)) (hw : card StepIndex < 2 ^ (w + 1))
    (lo hi : ℕ) : hasSizeBound (40 * (card StepIndex + 1) * (w + 1)) fun x =>
      indicator2 (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hl : lo ≤ card StepIndex
  · have hn (j : StepIndex) : DependsOnOneCoord fun x => act x j + 1 := by
      obtain ⟨i, φ, h⟩ := ha j
      exact ⟨i, fun a => φ a + 1, fun x => congrArg (· + 1) (h x)⟩
    have h1 := circuit_count_le hn hw (n := card StepIndex - lo) (by omega)
    have h2 := circuit_count_le ha hw (n := min hi (card StepIndex)) (by omega)
    refine congr_fun2 (of_size_le (indicator_and h1 h2) (le_of_eq (by ring))) fun x => bool_indicator_congr ?_
    have hActOneCount : prefixCount (fun b => act x b = 1) (card StepIndex) = #{b | act x b = 1} := by
      rw [prefixCount_card]; congr
    have hActNeOneCount : prefixCount (fun b => act x b + 1 = 1) (card StepIndex) = #{b | ¬ act x b = 1} := by
      rw [prefixCount_card]; congr 1; ext b; simp only [mem_filter, mem_univ, true_and]
      rcases zmod2_eq_zero_or_one (act x b) with h | h <;> rw [h] <;> decide
    have := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    rw [card_univ] at this
    omega
  · have hk : DependsOnOneCoord fun _ : ι → F => (0 : F) := ⟨Classical.arbitrary ι, fun _ => 0, fun _ => rfl⟩
    refine congr_fun2 (of_size_le (atom_relation hk hk hk fun _ _ _ => False) (Nat.one_le_iff_ne_zero.2 (by positivity)))
      fun x => bool_indicator_congr ?_
    have : #{b | act x b = 1} ≤ card StepIndex := card_le_univ _
    simp only [iff_false]
    omega

lemma admissible_flags_indicator_small {w : ℕ} {c : (ι → F) → StepIndex → TriBits ⊕ IsPlaneNorm → F} (hc : ∀ j k, DependsOnOneCoord (c · j k)) (hw : card StepIndex < 2 ^ (w + 1))
    (s : TriState) : hasSizeBound (200 * (card StepIndex + 1) * (w + 1)) fun x => indicator2 (AdmissibleFlags κ s (c x)) :=
  of_size_le (indicator_forall fun f => count_range_indicator_small (act := fun x b => c x b (.inl f)) (fun b => hc b (.inl f)) hw
    (flagLowerBound κ (card StepIndex) s f) (flagUpperBound κ (card StepIndex) s f))
    (le_of_eq (by simp only [TriBits, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]; ring))

omit [Val] [Nonempty ι] in
lemma exists_universal_selector {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.Has2 j φ → ∀ t, hasSizeBound 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T ⊕ A) (β := Fin a) (by simpa using ha)
  let delta : T → T → F := fun t t' => indicator2 (t' = t)
  have hs : delta.Injective := fun t t' h => by
    have := congrFun h t
    simp only [delta, bool_indicator_of_true rfl] at this
    exact (@indicator_eq_one_iff Val.empty2 _).1 this.symm
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun y => ψ (Function.invFun delta (y ∘ .inl)) (y ∘ .inr)
  refine ⟨fun v => ψ' (v ∘ e), fun v => ⟨_, _, rfl⟩, fun V j ⟨tb, value, hValue, hφ⟩ t => ?_⟩
  have hh : V.Has2 j ψ' := ⟨tb, e.trans value, hValue, hφ⟩
  have hg (k : T ⊕ A) : DependsOnOneCoord fun u : A → F => Sum.elim (delta t) u k := by
    rcases k with t' | k
    · exact ⟨Classical.arbitrary A, fun _ => delta t t', fun _ => rfl⟩
    · exact ⟨k, id, fun _ => rfl⟩
  refine congr_fun2 (hasSizeBound.of_has_mono hh hg) fun u => ?_
  simp only [ψ']
  congr
  exact (Function.leftInverse_invFun hs t).symm

end
end AuxiliaryTheory.SignedSumProduct.GroupTensor
