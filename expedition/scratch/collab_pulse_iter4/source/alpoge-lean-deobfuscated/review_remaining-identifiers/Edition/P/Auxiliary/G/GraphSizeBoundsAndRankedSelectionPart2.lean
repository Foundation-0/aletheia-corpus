/- Reading edition
Establishes arithmetic rules for exponential size bounds, combines graph representations
by composition and stacking, and characterizes selection by rank within a finite
predicate.
-/

module

public import P.Auxiliary.B.BudgetedDecodableFunctionCalculus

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
attribute [local instance] Val.empty2
set_option maxRecDepth 8000
section
variable {q N a b i j : ℕ}
lemma le_pow_one_of_le (h : a ≤ q) : a ≤ q ^ 1 := by simpa
lemma pow_le_pow_mul_of_le_pow (n) (h : a ≤ q ^ i) : a ^ n ≤ q ^ (i * n) := by rw [pow_mul]; gcongr
lemma le_mul_pow_zero_of_le (h : a ≤ N) : a ≤ N * q ^ 0 := by simpa
lemma mul_le_scaled_pow_add (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : a * b ≤ N * q ^ (i + j) := by
  rw [pow_add, ← mul_assoc]; gcongr
lemma mul_le_scaled_pow_add_comm (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : b * a ≤ N * q ^ (i + j) := mul_comm a b ▸ mul_le_scaled_pow_add h h'
lemma add_le_scaled_pow_add_succ [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : b ≤ N * q ^ j) : a + b ≤ N * q ^ (i + j + 1) :=
  (add_le_add h h').trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (add_le_pow_add_succ le_rfl le_rfl))
lemma scaled_pow_bound_mono [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : i ≤ j) : a ≤ N * q ^ j :=
  h.trans (Nat.mul_le_mul_left _ (pow_mono_exponent h'))
end
syntax "pb" : tactic
macro_rules | `(tactic| pb) => `(tactic| first
  | with_reducible assumption | with_reducible exact le_rfl | exact le_pow_one_of_le (by omega)
  | ((with_reducible apply add_le_pow_add_succ) <;> pb) | ((with_reducible apply mul_le_pow_add) <;> pb) | ((with_reducible apply pow_le_pow_mul_of_le_pow); pb))
syntax "discharge_nonzero_goals" : tactic
macro_rules | `(tactic| discharge_nonzero_goals) => `(tactic| first
  | with_reducible assumption | exact le_mul_pow_zero_of_le (by omega) | ((with_reducible apply add_le_scaled_pow_add_succ) <;> discharge_nonzero_goals)
  | ((with_reducible apply mul_le_scaled_pow_add); (case h' => pb); discharge_nonzero_goals) | ((with_reducible apply mul_le_scaled_pow_add_comm); (case h' => pb); discharge_nonzero_goals))
macro "nb" : tactic => `(tactic| (apply scaled_pow_bound_mono; (case h => discharge_nonzero_goals); omega))

variable {ι κ R N N' : Type} {s s' m S : ℕ}
lemma hasGraphSizeBound.le {g g' : (ι → F) → κ → F} (h : hasGraphSizeBound s g) (hs : s ≤ s') (e : ∀ x, g' x = g x) : hasGraphSizeBound s' g' := by
  rw [funext e]; exact of_size_le h hs
lemma hasGraphSizeBound.reindex2 {g : (ι → F) → κ → F} (h : hasGraphSizeBound s g) (r : ι → R) : hasGraphSizeBound s fun x => g fun i => x (r i) :=
  reindex_vars h (Sum.map r id)
lemma hasGraphSizeBound.comp [Fintype κ] {g : (ι → F) → κ → F} {f : (κ → F) → R → F} (h : hasGraphSizeBound s g) (h' : hasGraphSizeBound s' f) :
    hasGraphSizeBound (card κ + (s + s')) fun x => f (g x) :=
  hasGraphSizeBound.use (h.reindex2 (R := ι ⊕ R) .inl)
    (reindex_vars h' (Sum.elim Sum.inr fun r => Sum.inl (Sum.inr r)) :)
lemma hasGraphSizeBound.pi_family [Fintype N] {g : N → (ι → F) → κ → F} (h : ∀ j, hasGraphSizeBound s (g j)) :
    hasGraphSizeBound (card N * s) fun x (p : N × κ) => g p.1 x p.2 :=
  congr_fun2 (indicator_forall fun j => reindex_vars (h j) (Sum.map id (j, ·))) fun x => by simp [funext_iff]
lemma hasGraphSizeBound.assembleBits [Fintype κ] {g : (ι → F) → κ → F} (h : ∀ k, hasGraphSizeBound s fun x (_ : Unit) => g x k) :
    hasGraphSizeBound (card κ * s) g :=
  congr_fun2 (indicator_forall fun k => reindex_vars (h k) (Sum.map id fun _ => k)) fun x => by simp [funext_iff]
lemma hasGraphSizeBound.graph_size_of_finite_lookup [Fintype κ] (r : κ → ι) (g : (κ → F) → F) :
    hasGraphSizeBound (16 * 2 ^ card κ) fun x (_ : Unit) => g fun k => x (r k) :=
  of_size_le (reindex_vars (representable_sign_table (κ ⊕ Unit) fun y => indicator2 ((fun k => y (.inr k)) = fun _ => g fun k => y (.inl k)))
    (Sum.map r id)) (by simp [pow_succ]; omega)
lemma hasGraphSizeBound.valueAtRank {J V : Type} [Fintype J] [Fintype V] {σ n : ℕ} (h : card J + n ≤ 2 ^ σ) (act : J → ι)
    (val : J → V → ι) : hasGraphSizeBound (10 ^ 5 * (card J + n) * (card V + σ + 1) * (σ + 1) ^ 2)
      fun x (p : Fin n × V) => valueAtRank (fun j => x (act j) = 1) (fun j k => x (val j k)) p.1 p.2 :=
  congr_fun2 (compaction_rule _ J V σ n _ _ _ h (fun j => DependsOnOneCoord.coord3 (Sum.inl (act j))) (fun j k => DependsOnOneCoord.coord3 (.inl (val j k)))
    fun i k => DependsOnOneCoord.coord3 (.inr (i, k))) fun x => by simp [funext_iff]

lemma IsSmallEncodable.selectionMatrix {Λ : Type} [Fintype Λ] {ν : (R → F) → N} {σ : Λ → (R → F) → N'} (h : IsSmallEncodable m S ν)
    (h' : ∀ i, IsSmallEncodable m S (σ i)) (sl : N → Option Λ) (g : N → Option N' → F) :
    hasGraphSizeBound ((card Λ + 1) * (2 * (m + S) + 16 * (2 ^ m) ^ 2)) fun ω (_ : Unit) => g (ν ω) ((sl (ν ω)).map (σ · ω)) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  refine congr_fun2 (of_size_le (indicator_forall (p := fun (o : Option Λ) x => sl (ν fun i => x (.inl i)) = o →
    x (.inr ()) = g (ν fun i => x (.inl i)) (o.map (σ · fun i => x (.inl i)))) fun o => ?_) (by simp; rfl))
    fun x => by simp [funext_iff, Unique.forall_iff]
  obtain ⟨I', _, μ', valueMap2, k1_2, k2, hLower8⟩ : IsSmallEncodable m S fun ω => o.map (σ · ω) := by
    cases o with
    | none => exact ⟨Empty, inferInstance, 0, fun _ => none, by simp, fun _ => rfl,
        congr_fun2 representable_one fun _ => by simp [funext_iff]⟩
    | some i =>
      obtain ⟨I', _, μ', valueMap2, k1_2, k2, hLower8⟩ := h' i
      exact ⟨I', _, μ', fun u => some (valueMap2 u), k1_2, fun ω => congrArg some (k2 ω), hLower8⟩
  have := hasGraphSizeBound.use (h3.reindex2 (R := R ⊕ Unit) .inl)
    (hasGraphSizeBound.use (hLower8.reindex2 fun i => .inl (.inl i))
    (reindex_vars (representable_sign_table ((Unit ⊕ I) ⊕ I') fun y => indicator2 (sl (dec fun i => y (.inl (.inr i))) = o →
      y (.inl (.inl ())) = g (dec fun i => y (.inl (.inr i))) (valueMap2 fun i => y (.inr i))))
      (Sum.map (Sum.map .inr id) id)))
  refine congr_fun2 (of_size_le this ?_) fun x => by simp only [h2, k2]; rfl
  have := Nat.mul_le_mul (two_pow_mono h1) (two_pow_mono k1_2)
  simp [pow_add, mul_assoc, sq]; omega

def selectByRank {J : Type} [Fintype J] (S : J → Prop) (i : ℕ) : Option J :=
  if h : ∃ j, S j ∧ growthRate S j = i then some h.choose else none
lemma selected_value_eq_option_elim {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i) :
    valueAtRank S v i = (selectByRank S i).elim 0 v := by unfold valueAtRank selectByRank; split_ifs <;> rfl
lemma select_by_rank_eq_some_iff {J : Type} [Fintype J] {S : J → Prop} {i j} : selectByRank S i = some j ↔ S j ∧ growthRate S j = i := by
  unfold selectByRank; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg _ (rank_injective h.choose_spec.1 e.1 (h.choose_spec.2.trans e.2.symm))⟩
  · simpa using fun a b => h ⟨j, a, b⟩
lemma exists_option_embedding_none_zero {A K : Type} [Fintype A] [Fintype K] (h : card A < 2 ^ card K) :
    ∃ e : Option A ↪ (K → F), e none = 0 := by
  obtain ⟨e⟩ : Nonempty (Option A ↪ (K → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨⟨fun o => e o - e none, fun a b h => by simpa using h⟩, sub_self _⟩
lemma prod_option_elim_of_unique_fibers {S C : Type} [Fintype S] [Fintype C] (o : S → Option C) (f : C → LaurentPoly)
    (h : ∀ c, f c ≠ 1 → ∃! s, o s = some c) : ∏ s, (o s).elim 1 f = ∏ c, f c := by
  rw [prod_congr rfl (g := fun s => ∏ c, if o s = some c then f c else 1) fun s _ => by cases o s <;> simp, prod_comm]
  refine prod_congr rfl fun c _ => ?_
  by_cases q : f c = 1
  · simp [q]
  obtain ⟨s, a, b⟩ := h c q
  rw [Fintype.prod_eq_single s fun t e => if_neg fun r => e (b t r), if_pos a]
lemma sum_indicator_eq_of_bij_on {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop} {f : A → LaurentPoly} {g : B → LaurentPoly} (φ : A → B)
    (h1 : ∀ a, p a → q (φ a) ∧ g (φ a) = f a) (h2 : ∀ a b, p a → p b → φ a = φ b → a = b)
    (h3 : ∀ b, q b → ∃ a, p a ∧ φ a = b) : ∑ a, indicator2 (p a) * f a = ∑ b, indicator2 (q b) * g b := by
  simp only [indicator_eq_one_eq_self, ite_mul, one_mul, zero_mul, ← sum_filter]
  exact sum_bij (fun a _ => φ a) (fun a h => by simpa using (h1 a (by simpa using h)).1)
    (fun a h b h' => h2 a b (by simpa using h) (by simpa using h')) (fun b h => by simpa using h3 b (by simpa using h))
    fun a h => (h1 a (by simpa using h)).2.symm

def predCount {J : Type} [Fintype J] (S : J → Prop) : ℕ := #{j | S j}
lemma select_by_rank_eq_none_iff {J : Type} [Fintype J] {S : J → Prop} {i} : selectByRank S i = none ↔ predCount S ≤ i := by
  rw [← not_lt, Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h hi => let ⟨j, a⟩ := exists_rank_eq hi; h j (select_by_rank_eq_some_iff.2 a),
    fun h j a => h ((select_by_rank_eq_some_iff.1 a).2 ▸ rank_lt_card (select_by_rank_eq_some_iff.1 a).1)⟩
lemma indicator_eq_one_eq_prop (p : Prop) : ((indicator2 p : F) = 1) = p := propext (eq_indicator_iff_one_iff.1 rfl)

end
end AuxiliaryTheory.SignedSumProduct
