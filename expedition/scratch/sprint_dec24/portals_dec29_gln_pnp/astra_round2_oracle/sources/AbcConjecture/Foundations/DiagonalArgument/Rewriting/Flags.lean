module

public import AbcConjecture.Foundations.DiagonalArgument.ExpansionStep

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open Fintype (card)
noncomputable section
open W (F)

lemma ind_eq_one_iff (p : Prop) : (ind p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [h]

lemma existsUnique_state (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : UseState, ∀ c, a c = ind (s = some c) := by
  have two : ∀ x : F, x = 0 ∨ x = 1 := by decide
  refine existsUnique_of_exists_of_unique ?_ fun s t hs ht => ?_
  · rcases two (a false) with h0 | h0 <;> rcases two (a true) with h1 | h1
    · exact ⟨none, by simp [h0, h1]⟩
    · exact ⟨some true, by simp [h0, h1]⟩
    · exact ⟨some false, by simp [h0, h1]⟩
    · exact absurd ⟨h0, h1⟩ h
  · refine Option.ext fun c => ?_
    rw [← ind_eq_one_iff (s = some c), ← ind_eq_one_iff (t = some c), ← hs, ← ht]

variable {V B : Type} [Fintype V]

lemma sum_ind_flags_eq_ind_card_le (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → UseState, (ind (Bud σ st) * ind (∀ v c, a v c = ind (st v = some c)) : WeightRing) =
      ind (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => existsUnique_state (a v) (h v)
  have e : ∀ st : V → UseState, (∀ v c, a v c = ind (st v = some c)) ↔ st = s :=
    fun st => ⟨fun H => funext fun v => hu v _ (H v), fun H v => H ▸ hs v⟩
  simp only [e, mul_comm (ind (Bud σ _))]
  rw [sum_ind' s fun st => ind (Bud σ st)]
  refine ind_congr (forall_congr' fun c => ?_)
  simp only [hs _ c, ind_eq_one_iff]

lemma sum_states_eq_flags [Fintype B] (σ : ℕ) (g : V → UseState → WeightRing) (g' : V → (Bool ⊕ B → F) → WeightRing)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, ind (∀ c, b (.inl c) = ind (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → UseState, ind (Bud σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, ind (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  simp only [hg, ← sum_pi_prod, prod_mul_distrib, prod_ind, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [← sum_mul]
  by_cases h : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
  · rw [sum_ind_flags_eq_ind_card_le σ (fun v c => β v (.inl c)) h]
  · push Not at h
    obtain ⟨v, h0, h1⟩ := h
    rw [prod_eq_zero (mem_univ v) (hz v _ h0 h1), mul_zero, mul_zero]

lemma sum_index_bits_split {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → WeightRing) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b))),
      fun p q => Sum.elim (p.1 q) fun r => p.2 (q, r.1) r.2, fun ω => ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  funext q r
  cases r <;> rfl

end
end AbcFoundations.Diagonal
