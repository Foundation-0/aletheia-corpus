module

public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.BlockWords
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size

@[expose] public section

namespace AbcFoundations.Diagonal.WordRouter
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev BlockStateFlag := Fin 3 ⊕ Bool
abbrev fail {Nm : Type} : BlockStateFlag ⊕ Nm := .inl (.inr true)

variable {J z κ : ℕ} {Bl Nm : Type} [Fintype Bl] [Fintype Nm]

def flag (st : BlockWordState J z) (f : BlockStateFlag) : Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
def enc (nm : BlockWordState J z ↪ (Nm → F)) (st : BlockWordState J z) : BlockStateFlag ⊕ Nm → F := Sum.elim (fun f => ind (flag st f)) (nm st)

lemma blockEncoding_injective (nm : BlockWordState J z ↪ (Nm → F)) : (enc nm).Injective := fun a b h =>
  nm.injective (funext fun i => congrFun h (.inr i))
lemma blockEncoding_flag_iff (nm : BlockWordState J z ↪ (Nm → F)) (st : BlockWordState J z) (f : BlockStateFlag) : enc nm st (.inl f) = 1 ↔ flag st f :=
  @ind_eq_one Val.nil _

def cn (c : Bl → BlockStateFlag ⊕ Nm → F) (f : BlockStateFlag) : ℕ := #{b | c b (.inl f) = 1}
def loC (κ m : ℕ) (s : UseState) (f : BlockStateFlag) : ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b => cond b m 0)
def hiC (κ m : ℕ) (s : UseState) (f : BlockStateFlag) : ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2 * κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
def AllowedCodes (κ : ℕ) (s : UseState) (c : Bl → BlockStateFlag ⊕ Nm → F) : Prop :=
  ∀ f, loC κ (card Bl) s f ≤ cn c f ∧ cn c f ≤ hiC κ (card Bl) s f

lemma AllowedCodes.fail_le {c : Bl → BlockStateFlag ⊕ Nm → F} (h : AllowedCodes κ none c) : #{b | c b fail = 1} ≤ 2 * κ := (h (.inr true)).2

lemma flagCount_le_card (c : Bl → BlockStateFlag ⊕ Nm → F) (f : BlockStateFlag) : cn c f ≤ card Bl := card_le_univ _

lemma allowedCodes_blockEncoding_iff (nm : BlockWordState J z ↪ (Nm → F)) (s : UseState) (st : Bl → BlockWordState J z) :
    AllowedCodes κ s (fun b => enc nm (st b)) ↔ Allowed κ s st := by
  have e1 : ∀ c, cn (fun b => enc nm (st b)) (.inl c) = nd st c := fun c => by
    simp only [cn, nd, blockEncoding_flag_iff]; convert rfl; rfl
  have e2 : cn (fun b => enc nm (st b)) (.inr false) ≤ 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [cn, blockEncoding_flag_iff, flag]
  have e3 : card Bl ≤ cn (fun b => enc nm (st b)) (.inr true) ↔ ∀ b j, st b ≠ .inl j := by
    rw [(flagCount_le_card _ _).ge_iff_eq, cn, ← card_univ, card_filter_eq_iff]
    simp [blockEncoding_flag_iff, flag]
  have e4 : (∀ b, st b ≠ .inr none) → nd st 2 = 0 →
      cn (fun b => enc nm (st b)) (.inr true) ≤ nd st 0 + nd st 1 := fun h h2 => by
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [nd, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, not_exists] at h2
    simp only [blockEncoding_flag_iff, mem_filter, mem_univ, true_and, flag, Sum.elim_inr, cond, mem_union] at hb ⊢
    rcases e : st b with j | _ | ⟨c, k⟩
    · exact absurd e (hb j)
    · exact absurd e (h b)
    · fin_cases c
      exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩, absurd e (h2 k)]
  have l := flagCount_le_card fun b => enc nm (st b)
  have l0 := l (.inl 0); have l1 := l (.inl 1); have l2 := l (.inl 2)
  have l3 := l (.inr true); have l4 := l (.inr false)
  rw [e1] at l0 l1 l2
  rcases s with _ | _ | _ <;>
    simp only [AllowedCodes, Allowed, loC, hiC, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, Option.elim, cond,
      Sum.elim_inl, Sum.elim_inr, e1, e2, e3, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
      IsEmpty.forall_iff, zero_le, true_and, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  · refine ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, ?_⟩⟩
    have := e4 h.1 h.2.1
    omega
  · exact ⟨fun h => ⟨h.2.2.1, by omega⟩, fun h => ⟨by omega, l4, h.1, l3⟩⟩
  · exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, l3⟩⟩

lemma sum_codes (nm : BlockWordState J z ↪ (Nm → F)) (s : UseState) (T : Bl → (BlockStateFlag ⊕ Nm → F) → WeightRing)
    (hT : ∀ b c, (¬ ∃ st, enc nm st = c) → T b c = 0) :
    ∑ c : Bl → BlockStateFlag ⊕ Nm → F, ind (AllowedCodes κ s c) * ∏ b, T b (c b) =
      ∑ st : Bl → BlockWordState J z, ind (Allowed κ s st) * ∏ b, T b (enc nm (st b)) := by
  refine (Fintype.sum_of_injective (fun (st : Bl → BlockWordState J z) b => enc nm (st b))
    (fun a b h => funext fun i => blockEncoding_injective nm (congrFun h i)) _ _ (fun c hc => ?_) fun st => ?_).symm
  · by_contra hne
    have : ∀ b, ∃ st, enc nm st = c b := fun b => by
      by_contra h
      exact hne (by rw [prod_eq_zero (mem_univ b) (hT b _ h), mul_zero])
    choose st hst using this
    exact hc ⟨st, funext hst⟩
  · rw [ind_congr (allowedCodes_blockEncoding_iff nm s st)]

variable [Val] {ι : Type} [Nonempty ι]

lemma pc_ind_card_between {w : ℕ} {act : (ι → F) → Bl → F} (ha : ∀ j, Lit (act · j)) (hw : card Bl < 2 ^ (w + 1))
    (lo hi : ℕ) : IsPlainNet (40 * (card Bl + 1) * (w + 1)) fun x =>
      ind (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hlo : lo ≤ card Bl
  · refine (plainNet_and (plainNet_count_le (n := card Bl - lo) (fun j => (ha j).map (· + 1)) hw (by omega))
      (plainNet_count_le (n := min hi (card Bl)) ha hw (by omega))).mono (le_of_eq (by ring)) fun x => ind_congr ?_
    have h1 := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    have h2 : #{b | act x b + 1 = 1} = #{b | ¬ act x b = 1} := by
      congr 1; ext b; rcases f01 (act x b) with h | h <;> simp [h]
    have h3 : ∀ a : Bl → F, ct (a · = 1) (card Bl) = #{b | a b = 1} := fun a => by rw [ct_card_eq_card_filter]; convert rfl
    rw [h3, h3, h2]
    rw [card_univ] at h1
    omega
  · refine (isPlainNet_one_ind (Lit.const 0) (Lit.const 0) (Lit.const 0) fun _ _ _ => False).mono
      (Nat.mul_pos (by omega) (by omega)) fun x => ind_congr ⟨False.elim, fun h => ?_⟩
    exact hlo (h.1.trans (card_le_univ _))

lemma pc_ind_allowedCount {w : ℕ} {c : (ι → F) → Bl → BlockStateFlag ⊕ Nm → F} (hc : ∀ j k, Lit (c · j k)) (hw : card Bl < 2 ^ (w + 1))
    (s : UseState) : IsPlainNet (200 * (card Bl + 1) * (w + 1)) fun x => ind (AllowedCodes κ s (c x)) :=
  isPlainNet_mono (isPlainNet_forall fun f : BlockStateFlag => pc_ind_card_between (fun j => hc j (.inl f)) hw _ _) (le_of_eq (by simp; ring))

omit [Val] [Nonempty ι] in
lemma menu {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.Has j φ → ∀ t, IsPlainNet 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ : Nonempty (T ⊕ A ↪ Fin a) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
  let sel : T → T → F := fun t => Pi.single t 1
  have hs : sel.Injective := fun t t' h => by
    by_contra hne
    simpa [sel, hne] using congrFun h t
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun v => ψ (Function.invFun sel fun t => v (.inl t)) fun k => v (.inr k)
  refine ⟨fun v => ψ' fun k => v (e k), fun v => ⟨_, _, rfl⟩, fun V j ⟨t₀, e', h1, h2⟩ t => ?_⟩
  have hV : V.Has j ψ' := ⟨t₀, e.trans e', h1, h2⟩
  refine plainNet_congr (IsPlainNet.tab hV (g := fun u => Sum.elim (sel t) u) ?_) fun u => ?_
  · rintro (k | k); exacts [Lit.const _, Lit.var _]
  · simp only [ψ', Sum.elim_inl, Sum.elim_inr]
    rw [Function.leftInverse_invFun hs t]

end
end AbcFoundations.Diagonal.WordRouter
