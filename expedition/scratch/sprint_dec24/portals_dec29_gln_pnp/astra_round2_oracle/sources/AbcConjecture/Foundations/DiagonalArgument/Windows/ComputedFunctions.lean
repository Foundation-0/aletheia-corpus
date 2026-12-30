module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.IndexFunctions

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
attribute [local instance] Val.nil
set_option maxRecDepth 8000
section
variable {q N a b i j : ℕ}
lemma pb1 (h : a ≤ q) : a ≤ q ^ 1 := by simpa
lemma pow_le_pow_mul_of_le_pow₂ (n) (h : a ≤ q ^ i) : a ^ n ≤ q ^ (i * n) := by rw [pow_mul]; gcongr
lemma nb0 (h : a ≤ N) : a ≤ N * q ^ 0 := by simpa
lemma mul_le_mul_pow_add_left (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : a * b ≤ N * q ^ (i + j) := by
  rw [pow_add, ← mul_assoc]; gcongr
lemma nbr (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : b * a ≤ N * q ^ (i + j) := mul_comm a b ▸ mul_le_mul_pow_add_left h h'
lemma nba [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : b ≤ N * q ^ j) : a + b ≤ N * q ^ (i + j + 1) :=
  (add_le_add h h').trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (add_le_pow_add_succ le_rfl le_rfl))
lemma le_mul_pow_of_exponent_le [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : i ≤ j) : a ≤ N * q ^ j :=
  h.trans (Nat.mul_le_mul_left _ (base_pow_le_pow_of_le h'))
end
syntax "pb" : tactic
macro_rules | `(tactic| pb) => `(tactic| first
  | with_reducible assumption | with_reducible exact le_rfl | exact pb1 (by omega)
  | ((with_reducible apply add_le_pow_add_succ) <;> pb) | ((with_reducible apply zmul) <;> pb) | ((with_reducible apply pow_le_pow_mul_of_le_pow₂); pb))
syntax "nb'" : tactic
macro_rules | `(tactic| nb') => `(tactic| first
  | with_reducible assumption | exact nb0 (by omega) | ((with_reducible apply nba) <;> nb')
  | ((with_reducible apply mul_le_mul_pow_add_left); (case h' => pb); nb') | ((with_reducible apply nbr); (case h' => pb); nb'))
macro "nb" : tactic => `(tactic| (apply le_mul_pow_of_exponent_le; (case h => nb'); omega))

variable {ι κ R N N' : Type} {s s' m S : ℕ}
lemma Fn.le {g g' : (ι → F) → κ → F} (h : Fn s g) (hs : s ≤ s') (e : ∀ x, g' x = g x) : Fn s' g' := by
  rw [funext e]; exact isPlainNet_mono h hs
lemma Fn.computedFunction_rename {g : (ι → F) → κ → F} (h : Fn s g) (r : ι → R) : Fn s fun x => g fun i => x (r i) :=
  plainNet_rename h (Sum.map r id)
lemma Fn.comp [Fintype κ] {g : (ι → F) → κ → F} {f : (κ → F) → R → F} (h : Fn s g) (h' : Fn s' f) :
    Fn (card κ + (s + s')) fun x => f (g x) :=
  Fn.use (h.computedFunction_rename (R := ι ⊕ R) .inl)
    (plainNet_rename h' (Sum.elim Sum.inr fun r => Sum.inl (Sum.inr r)) :)
lemma Fn.pi [Fintype N] {g : N → (ι → F) → κ → F} (h : ∀ j, Fn s (g j)) :
    Fn (card N * s) fun x (p : N × κ) => g p.1 x p.2 :=
  plainNet_congr (isPlainNet_forall fun j => plainNet_rename (h j) (Sum.map id (j, ·))) fun x => by simp [funext_iff]
lemma Fn.bits [Fintype κ] {g : (ι → F) → κ → F} (h : ∀ k, Fn s fun x (_ : Unit) => g x k) :
    Fn (card κ * s) g :=
  plainNet_congr (isPlainNet_forall fun k => plainNet_rename (h k) (Sum.map id fun _ => k)) fun x => by simp [funext_iff]
lemma Fn.fn_junta [Fintype κ] (r : κ → ι) (g : (κ → F) → F) :
    Fn (16 * 2 ^ card κ) fun x (_ : Unit) => g fun k => x (r k) :=
  isPlainNet_mono (plainNet_rename (isPlainNet_of_isSignOrZero (κ ⊕ Unit) fun y => ind ((fun k => y (.inr k)) = fun _ => g fun k => y (.inl k)))
    (Sum.map r id)) (by simp [pow_succ]; omega)
lemma Fn.pack {J V : Type} [Fintype J] [Fintype V] {σ n : ℕ} (h : card J + n ≤ 2 ^ σ) (act : J → ι)
    (val : J → V → ι) : Fn (10 ^ 5 * (card J + n) * (card V + σ + 1) * (σ + 1) ^ 2)
      fun x (p : Fin n × V) => pack (fun j => x (act j) = 1) (fun j k => x (val j k)) p.1 p.2 :=
  plainNet_congr (pack_plainNet _ J V σ n _ _ _ h (fun j => Lit.var (Sum.inl (act j))) (fun j k => Lit.var (.inl (val j k)))
    fun i k => Lit.var (.inr (i, k))) fun x => by simp [funext_iff]

lemma IsDecodedObservable.sel {Λ : Type} [Fintype Λ] {ν : (R → F) → N} {σ : Λ → (R → F) → N'} (h : IsDecodedObservable m S ν)
    (h' : ∀ i, IsDecodedObservable m S (σ i)) (sl : N → Option Λ) (g : N → Option N' → F) :
    Fn ((card Λ + 1) * (2 * (m + S) + 16 * (2 ^ m) ^ 2)) fun ω (_ : Unit) => g (ν ω) ((sl (ν ω)).map (σ · ω)) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  refine plainNet_congr (isPlainNet_mono (isPlainNet_forall (p := fun (o : Option Λ) x => sl (ν fun i => x (.inl i)) = o →
    x (.inr ()) = g (ν fun i => x (.inl i)) (o.map (σ · fun i => x (.inl i)))) fun o => ?_) (by simp; rfl))
    fun x => by simp [funext_iff, Unique.forall_iff]
  obtain ⟨I', _, μ', dec', k1, k2, k3⟩ : IsDecodedObservable m S fun ω => o.map (σ · ω) := by
    cases o with
    | none => exact ⟨Empty, inferInstance, 0, fun _ => none, by simp, fun _ => rfl,
        plainNet_congr plainNet_one fun _ => by simp [funext_iff]⟩
    | some i =>
      obtain ⟨I', _, μ', dec', k1, k2, k3⟩ := h' i
      exact ⟨I', _, μ', fun u => some (dec' u), k1, fun ω => congrArg some (k2 ω), k3⟩
  have := Fn.use (h3.computedFunction_rename (R := R ⊕ Unit) .inl)
    (Fn.use (k3.computedFunction_rename fun i => .inl (.inl i))
    (plainNet_rename (isPlainNet_of_isSignOrZero ((Unit ⊕ I) ⊕ I') fun y => ind (sl (dec fun i => y (.inl (.inr i))) = o →
      y (.inl (.inl ())) = g (dec fun i => y (.inl (.inr i))) (dec' fun i => y (.inr i))))
      (Sum.map (Sum.map .inr id) id)))
  refine plainNet_congr (isPlainNet_mono this ?_) fun x => by simp only [h2, k2]; rfl
  have := Nat.mul_le_mul (p2 h1) (p2 k1)
  simp [pow_add, mul_assoc, sq]; omega

def nth {J : Type} [Fintype J] (S : J → Prop) (i : ℕ) : Option J :=
  if h : ∃ j, S j ∧ rk S j = i then some h.choose else none
lemma pack_nth {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i) :
    pack S v i = (nth S i).elim 0 v := by unfold pack nth; split_ifs <;> rfl
lemma nth_eq {J : Type} [Fintype J] {S : J → Prop} {i j} : nth S i = some j ↔ S j ∧ rk S j = i := by
  unfold nth; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg _ (rk_inj h.choose_spec.1 e.1 (h.choose_spec.2.trans e.2.symm))⟩
  · simpa using fun a b => h ⟨j, a, b⟩
lemma exists_code_embedding_none_eq_zero {A K : Type} [Fintype A] [Fintype K] (h : card A < 2 ^ card K) :
    ∃ e : Option A ↪ (K → F), e none = 0 := by
  obtain ⟨e⟩ : Nonempty (Option A ↪ (K → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨⟨fun o => e o - e none, fun a b h => by simpa using h⟩, sub_self _⟩
lemma prod_opt {S C : Type} [Fintype S] [Fintype C] (o : S → Option C) (f : C → WeightRing)
    (h : ∀ c, f c ≠ 1 → ∃! s, o s = some c) : ∏ s, (o s).elim 1 f = ∏ c, f c := by
  rw [prod_congr rfl (g := fun s => ∏ c, if o s = some c then f c else 1) fun s _ => by cases o s <;> simp, prod_comm]
  refine prod_congr rfl fun c _ => ?_
  by_cases q : f c = 1
  · simp [q]
  obtain ⟨s, a, b⟩ := h c q
  rw [Fintype.prod_eq_single s fun t e => if_neg fun r => e (b t r), if_pos a]
lemma sum_ind_bij' {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop} {f : A → WeightRing} {g : B → WeightRing} (φ : A → B)
    (h1 : ∀ a, p a → q (φ a) ∧ g (φ a) = f a) (h2 : ∀ a b, p a → p b → φ a = φ b → a = b)
    (h3 : ∀ b, q b → ∃ a, p a ∧ φ a = b) : ∑ a, ind (p a) * f a = ∑ b, ind (q b) * g b := by
  simp only [ind_eq, ite_mul, one_mul, zero_mul, ← sum_filter]
  exact sum_bij (fun a _ => φ a) (fun a h => by simpa using (h1 a (by simpa using h)).1)
    (fun a h b h' => h2 a b (by simpa using h) (by simpa using h')) (fun b h => by simpa using h3 b (by simpa using h))
    fun a h => (h1 a (by simpa using h)).2.symm

def cn {J : Type} [Fintype J] (S : J → Prop) : ℕ := #{j | S j}
lemma nth_none {J : Type} [Fintype J] {S : J → Prop} {i} : nth S i = none ↔ cn S ≤ i := by
  rw [← not_lt, Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h hi => let ⟨j, a⟩ := rk_surj hi; h j (nth_eq.2 a),
    fun h j a => h ((nth_eq.1 a).2 ▸ rk_lt (nth_eq.1 a).1)⟩
lemma ind_eq_one' (p : Prop) : ((ind p : F) = 1) = p := propext (eq_ind.1 rfl)

end
end AbcFoundations.Diagonal
