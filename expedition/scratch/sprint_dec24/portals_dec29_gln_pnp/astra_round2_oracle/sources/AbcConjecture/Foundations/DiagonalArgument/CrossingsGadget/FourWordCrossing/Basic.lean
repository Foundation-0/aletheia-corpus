module

public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.FourWordCrossing.Defs

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FourWordCrossing

lemma mono_eq (i : ℕ) (σ : SignType) (h : ℤ) : mono i (σ, h) = (σ : WeightRing) * mono i (1, h) := by
  rcases σ with _ | _ | _ <;> simp [mono]
lemma mono_zero (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : WeightRing) := by
  rw [mono_eq, mono, Finsupp.single_zero]; exact mul_one _
lemma mono_nil (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by simp [mono]
lemma mono_ite (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = ind p * mono i a := by
  by_cases h : p <;> simp [h, mono_nil]

def Calls (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∀ (ι : Type) [Nonempty ι] (g : (ι → F) → κ → F), (∀ k, Lit (g · k)) → IsPlainNet 1 fun x => mono i (ψ (g x))

structure CallableTable where
  κ : Type
  [fin : Fintype κ]
  ψ : (κ → F) → SignType × ℤ
attribute [instance] CallableTable.fin

lemma exists_menu {M : Type} [Fintype M] [Nonempty M] (hM : card M ≤ 256) (T : M → CallableTable) {a R : ℕ}
    (ha : ∀ m, card (T m).κ ≤ a) (hR : ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V : Val) (i : ℕ), V.Has i φ → ∀ m, Calls V i (T m).ψ := by
  obtain ⟨sel⟩ : Nonempty (M ↪ (Fin 8 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m =>
    (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin 8 → F) → M, ∀ m, dec (sel m) = m := ⟨_, Function.leftInverse_invFun sel.injective⟩
  refine ⟨fun y => (T (dec fun k => y (Fin.natAdd a k))).ψ fun k => y (Fin.castAdd 8 (e _ k)), fun y => hR _ _,
    fun V i hV m ι _ g hg => ?_⟩
  refine plainNet_congr (IsPlainNet.tab hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (sel m)) fun k => ?_)
    fun x => ?_
  · induction k using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    · simp only [Function.extend_def]
      exact Lit.dite (fun _ => hg _) fun _ => Lit.const _
    · exact Lit.const _
  · have key : ∀ m', m' = m → (T m).ψ (g x) = (T m').ψ fun k =>
        Fin.append (Function.extend (e m) (g x) 0) (sel m) (Fin.castAdd 8 (e m' k)) := by
      rintro _ rfl
      simp only [Fin.append_left, (e _).injective.extend_apply]
    exact congrArg _ (key _ (by simp only [Fin.append_right, hd]))

def graph {Cd E : Type} (f : (Cd → F) → E → F) (y : Cd ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma graph_snd {Cd E : Type} (f : (Cd → F) → E → F) (y : Cd ⊕ E → F) : (graph f y).2 = 0 := by
  unfold graph; split_ifs <;> rfl
lemma mono_graph {Cd E : Type} (i : ℕ) (f : (Cd → F) → E → F) (c : Cd → F) (a : E → F) :
    mono i (graph f (Sum.elim c a)) = ind (a = f c) :=
  (mono_ite ..).trans (by rw [mono_zero]; exact mul_one _)

variable [V : Val] {ι Cd E Bl J : Type} {s i : ℕ}

lemma plainNet_block_table_bits [Nonempty ι] [Fintype Bl] [Fintype E] {f : (Cd → F) → E → F} (hf : Calls V i (graph f))
    {cd : (ι → F) → Bl → Cd → F} (hc : ∀ b k, Lit (cd · b k)) {Φ : (ι ⊕ Bl × E → F) → WeightRing} (h : IsPlainNet s Φ) :
    IsPlainNet (card (Bl × E) + (card Bl + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have h1 := isPlainNet_prod fun b : Bl => hf (ι ⊕ Bl × E)
    (fun x => Sum.elim (cd (fun j => x (.inl j)) b) fun k => x (.inr (b, k)))
    (by rintro (k | k); exacts [(hc b k).ren Sum.inl, Lit.var _])
  refine plainNet_congr (isPlainNet_mono (isPlainNet_sum (h1.mul h)) (by simp)) fun x => ?_
  simp only [mono_graph, Sum.elim_inl, Sum.elim_inr, prod_ind]
  rw [← sum_ind' (fun p : Bl × E => f (cd x p.1) p.2) fun a => Φ (Sum.elim x a)]
  refine sum_congr rfl fun a _ => ?_
  simp only [funext_iff, Prod.forall]

lemma plainNet_pred_wt [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, Lit (a · j)) (Q : ℕ → Prop) :
    IsPlainNet (4000 * (card J + 1)) fun x => ind (Q (wt (a x))) := by
  have h1 : card J < 2 ^ (Nat.log 2 (card J) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 : 2 ^ (Nat.log 2 (card J) + 1) ≤ 2 * card J + 2 := by
    rcases (card J).eq_zero_or_pos with h | h
    · simp [h]
    · have := Nat.pow_log_le_self 2 h.ne'
      rw [pow_succ]; omega
  have h3 : Nat.log 2 (card J) ≤ card J := Nat.log_le_self _ _
  generalize Nat.log 2 (card J) = l at h1 h2 h3
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_nv_eq_wt (w := l + 1) (fun j => (ha j).ren Sum.inl) fun k => Lit.var (.inr k))
    (plainNet_function_of_literals (fun k => Lit.var (.inr k)) fun o => ind (Q (nv o)))) (fun x => vn (l + 1) (wt (a x))) fun x o => ?_)
    (by simp only [Fintype.card_fin]; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨eq_vn_of_nv_eq h.1, h.1 ▸ h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  have : nv (vn (l + 1) (wt (a x))) = wt (a x) := nv_vn_of_lt_two_pow ((card_le_univ _).trans_lt h1)
  exact ⟨this, this.symm ▸ h⟩

lemma plainNet_pack [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, Lit (act · j)) (hv : ∀ j, Lit (val · j))
    (ho : ∀ j, Lit (out · j)) : IsPlainNet (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      ind (∀ o, out x o = pack (act x · = 1) (val x) (ε o)) := by
  refine plainNet_congr (isPlainNet_mono (pack_plainNet ι J Unit σ N act (fun x j _ => val x j) (fun x k _ => out x (ε.symm k)) h ha
    (fun j _ => hv j) fun j _ => ho _) ?_) fun x => ind_congr ?_
  · rw [pow_succ' (σ + 2) 2]
    rw [mul_assoc (10 ^ 5 * (card J + N)), Fintype.card_unit]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
  · simp only [funext_iff, pack_app, ε.surjective.forall, Equiv.symm_apply_apply, forall_const]

omit V in
lemma pack_wt [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : pack (a · = 1) v n = 0 :=
  @pack_zero Val.nil _ _ _ _ _ _ _ (by unfold wt at h; convert h)

omit V in
lemma pack_eq_iff [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, pack (a · = 1) v (ε o) = pack (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun h j hj => ?_, fun h o => by rw [@pack_congr Val.nil _ _ (a · = 1) _ _ h]⟩
  have := h (ε.symm ⟨rk (a · = 1) j, (@rk_lt Val.nil _ _ (a · = 1) _ hj).trans_le (by unfold wt at hS; convert hS)⟩)
  simpa only [Equiv.apply_symm_apply, @pack_rk Val.nil _ _ _ _ (a · = 1) _ _ hj] using this

end FourWordCrossing
end
end AbcFoundations.Diagonal
