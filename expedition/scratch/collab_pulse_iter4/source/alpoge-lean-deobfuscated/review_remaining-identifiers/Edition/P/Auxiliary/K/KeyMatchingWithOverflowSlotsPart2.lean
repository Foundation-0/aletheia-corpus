/- Reading edition
Uses a partial matching hypothesis and bounds on key multiplicities to construct injective
placements of active rows with controlled overflow capacity and auxiliary space.
-/

module

public import P.Auxiliary.P.PlacementSizeDefinitionsAndComposition

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.IndexSet
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {J : Type} [Fintype J] {b : ℕ}

def HasApproximateKeyMatching (c : ℕ) : Prop := ∀ (J KeyType Kv : Type) [Fintype J] [Fintype KeyType] [Fintype Kv] (q : ℕ), 0 < q →
  ∃ μ : (Bool × J × Option KeyType → F) → J → Option J,
    (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
    (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
      ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
    (∀ k (γ : KeyType → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
      q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
    hasSizeBound (c * q ^ 2 * card J * (card KeyType + card Kv + 1)) fun x : Bool × J × Option KeyType ⊕ J ⊕ Bool × J × Kv → F =>
      indicator2 ((∀ a, x (.inr (.inl a)) = indicator2 (μ (fun p => x (.inl p)) a ≠ none)) ∧
        ∀ s v, x (.inr (.inr (true, s, v))) = maskedPushforward (fun _ => 1) (μ fun p => x (.inl p))
          (fun a => x (.inr (.inr (false, a, v)))) (some s))

def act2 (γ : Fin b → F) (t : Option (Fin b)) : F := t.elim 1 γ

lemma eq_active_key_iff {r : Option (Fin b) → F} {γ : Fin b → F} : r = act2 γ ↔ r none = 1 ∧ ∀ t, r (some t) = γ t := by
  simp [funext_iff, Option.forall, act2]

def predCount (p : J → Prop) : ℕ := #{a | p a}
lemma card_filter_eq_pred_count (p : J → Prop) [DecidablePred p] : #{a | p a} = predCount p := by unfold predCount; congr

lemma unmatched_key_count_le {R : Type} (c k : J → R) (μ : J → Option J) (hμ : ∀ a s, μ a = some s → c a = k s) (r : R) :
    predCount (fun a => c a = r ∧ μ a = none) + predCount (k · = r) ≤ predCount (c · = r) + predCount fun s => k s = r ∧ ∀ a, μ a ≠ some s := by
  have h1 := card_filter_add_card_filter_not (s := ({a | c a = r} : Finset J)) fun a => μ a = none
  have h2 := card_filter_add_card_filter_not (s := ({s | k s = r} : Finset J)) fun s => ∀ a, μ a ≠ some s
  have h3 : #{s | k s = r ∧ ¬ ∀ a, μ a ≠ some s} ≤ #{a | c a = r ∧ ¬ μ a = none} := by
    refine card_le_card_of_surjOn (fun a => (μ a).getD a) fun s hs => ?_
    obtain ⟨e, n⟩ := (mem_filter.1 hs).2
    obtain ⟨a, ha⟩ := not_forall.1 n
    have ha := not_not.1 ha
    exact ⟨a, by simp [hμ a s ha, e, ha], by simp [ha]⟩
  simp only [filter_filter, card_filter_eq_pred_count] at h1 h2 h3
  omega

lemma count_le_of_binary_fiber_bounds {B q m : ℕ} (S : J → Prop) (key : J → Fin b → F) (h1 : ∀ a, S a → binaryEncode (key a) < B)
    (h2 : ∀ γ, binaryEncode γ < B → q * predCount (fun a => S a ∧ key a = γ) ≤ m) : q * predCount S ≤ B * m := by
  rw [predCount, card_eq_sum_card_fiberwise (f := key) (t := {γ | binaryEncode γ < B}) fun a ha => by
    simpa using h1 a (by simpa using ha), mul_sum]
  simp only [filter_filter, card_filter_eq_pred_count]
  refine (sum_le_card_nsmul _ _ m fun γ hγ => h2 γ (mem_filter.1 hγ).2).trans (Nat.mul_le_mul_right _ ?_)
  exact (card_le_card_of_injOn binaryEncode (fun γ hγ => by simpa using hγ) binaryEncode_injective.injOn).trans (card_range B).le

lemma exists_overflow_capacity {N B q : ℕ} (hq : 0 < q) (hB : 0 < B) (hN : q ≤ N) : ∃ a ≤ N, N ≤ 2 ^ (Nat.log 2 q + 1) * a ∧
    q * a ≤ 3 * (B * N) ∧ ∀ n ≤ N, q * n ≤ B * (2 * N) → n ≤ a := by
  have h1 := Nat.lt_pow_succ_log_self one_lt_two q
  have h2 := Nat.div_mul_le_self (B * (2 * N)) q
  have h3 := Nat.lt_mul_div_succ (B * (2 * N)) hq
  have h4 := Nat.le_mul_of_pos_left N hB
  refine ⟨min N (B * (2 * N) / q + 1), min_le_left .., ?_, ?_, fun n h h' => le_min h ?_⟩
  · rcases min_choice N (B * (2 * N) / q + 1) with e | e <;> rw [e]
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact le_trans (by nlinarith) (h3.le.trans (Nat.mul_le_mul_right _ h1.le))
  · nlinarith [Nat.mul_le_mul_left q (min_le_right N (B * (2 * N) / q + 1))]
  · exact ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])).trans (Nat.le_succ _)

structure IsKeyedRouting {J' : Type} (k c : J → Option (Fin b) → F) (φ : J → Option (J ⊕ J')) : Prop where
  inj : IsPartialInjection φ
  total : ∀ a, c a none = 1 → φ a ≠ none
  key : ∀ a s, φ a = some (.inl s) → c a = k s ∧ c a none = 1

def KeyMultiplicityBounds (B q : ℕ) (k c : J → Option (Fin b) → F) : Prop := (∀ a, c a none = 1 → binaryEncode (fun t => c a (some t)) < B) ∧
  ∀ γ, binaryEncode γ < B → q * predCount (c · = act2 γ) ≤ q * predCount (k · = act2 γ) + card J

def HasKeyedPlacementSize {J' : Type} (Kv : Type) (s : ℕ) (Good : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
    (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')) : Prop :=
  hasSizeBound s fun x : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F =>
    indicator2 (Good (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) ∧ ∀ p r, x (.inl (.inr p, r)) =
      routedValue2 (φ (fun a t => x (.inr (a, t))) fun a t => x (.inl (.inl a, .inl t))) (fun a => x (.inl (.inl a, r))) p)

def routingFromMatching {J' : Type} (μ : J → Option J) (l : J → F) (ν : J → J') (a : J) : Option (J ⊕ J') :=
  (μ a).elim (if l a = 1 then some (.inr (ν a)) else none) fun s => some (.inl s)

section
variable {J' : Type} {μ : J → Option J} {l : J → F} {ν : J → J'} {a : J}
lemma overflow_placement_inl_iff {s : J} : routingFromMatching μ l ν a = some (.inl s) ↔ μ a = some s := by
  unfold routingFromMatching
  cases μ a <;> simp
lemma overflow_placement_inr_iff (h : l a = 1 → μ a = none) {j : J'} : routingFromMatching μ l ν a = some (.inr j) ↔ l a = 1 ∧ ν a = j := by
  unfold routingFromMatching
  cases e : μ a <;> simp_all
lemma overflow_action_inl (v : J → F) (s : J) : routedValue2 (routingFromMatching μ l ν) v (.inl s) = routedValue2 μ v s := action_congr_fiber fun _ => overflow_placement_inl_iff
lemma overflow_action_inr (h : ∀ a, l a = 1 → μ a = none) (v : J → F) (j : J') :
    routedValue2 (routingFromMatching μ l ν) v (.inr j) = ∑ a, indicator2 (l a = 1 ∧ ν a = j) * v a := by
  simp only [action_eq_sum, overflow_placement_inr_iff (h _)]
end

theorem scaledGermValuation {c₁ : ℕ} (hM : HasApproximateKeyMatching c₁) : ∃ c, ∀ (J Kv : Type) [Fintype J] [Fintype Kv] (b B q T w : ℕ), 0 < q →
    0 < B → q ≤ card J → card J ≤ 2 ^ T → card Kv + b + T + 1 ≤ w →
    ∃ (J' : Type) (_ : Fintype J') (Good : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
      (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * card J ∧ card J' ≤ c * q * card J ∧
      (∀ k c, KeyMultiplicityBounds B q k c → Good k c) ∧ (∀ k c, Good k c → IsKeyedRouting k c (φ k c)) ∧
      HasKeyedPlacementSize Kv (c * q ^ 2 * card J * w) Good φ := by
  obtain ⟨c₂, hC⟩ := localPairing
  refine ⟨2 * c₁ + 20 * c₂ + 4, fun J Kv _ _ b B q T w hq hB hQBound hBound hw => ?_⟩
  obtain ⟨μ, μ1, μ2, hMuBound, hBaseMap⟩ := hM J (Fin b) (Option (Fin b) ⊕ Kv) q hq
  obtain ⟨a, a1, a2, a3, hABound⟩ := exists_overflow_capacity hq hB hQBound
  obtain ⟨J', _, ν, hLowerBound, hRLe, hNuSq⟩ := hC J (Option (Fin b) ⊕ Kv) _ a T a2 (a1.trans hBound)
  have hl : Nat.log 2 q < q := Nat.log_lt_self 2 hq.ne'
  let μ' := fun (k c : J → Option (Fin b) → F) => μ fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)
  let l := fun (k c : J → Option (Fin b) → F) (a : J) => (indicator2 (c a none = 1 ∧ μ' k c a = none) : F)
  have hMuSomeSpec : ∀ k c a s, μ' k c a = some s → c a = k s ∧ c a none = 1 := fun k c a s e =>
    have := μ2 _ _ _ e
    ⟨funext fun t => t.rec (this.1.trans this.2.1.symm) this.2.2, this.1⟩
  have hMuNoneOfLOne : ∀ k c a, l k c a = 1 → μ' k c a = none := fun k c a e => (indicator_eq_one_iff.1 e).2
  refine ⟨J', inferInstance, fun k c => wt (l k c) ≤ a, fun k c => routingFromMatching (μ' k c) (l k c) (ν (l k c)), ?_, ?_,
    fun k c ⟨h1, h2⟩ => ?_, fun k c h => ⟨?_, fun a e => ?_, fun a s e => hMuSomeSpec _ _ _ _ (overflow_placement_inl_iff.1 e)⟩, ?_⟩
  · calc q * card J' ≤ q * (c₂ * (Nat.log 2 q + 1 + 1) * a) := by gcongr
      _ = c₂ * (Nat.log 2 q + 1 + 1) * (q * a) := by ring
      _ ≤ c₂ * (2 * (Nat.log 2 q + 1)) * (3 * (B * card J)) := by gcongr; omega
      _ = 6 * c₂ * (Nat.log 2 q + 1) * B * card J := by ring
      _ ≤ _ := by gcongr; omega
  · calc card J' ≤ c₂ * (2 * q) * card J := hLowerBound.trans (by gcongr; omega)
      _ = 2 * c₂ * q * card J := by ring
      _ ≤ _ := by gcongr; omega
  · refine hABound _ (card_le_univ _) ?_
    rw [wt, card_filter_eq_pred_count]
    refine count_le_of_binary_fiber_bounds _ (fun a t => c a (some t)) (fun a e => h1 a (indicator_eq_one_iff.1 e).1) fun γ hγ => ?_
    have e1 := Nat.mul_le_mul_left q (unmatched_key_count_le c k (μ' k c) (fun a s e => (hMuSomeSpec _ _ _ _ e).1) (act2 γ))
    have e2 := h2 γ hγ
    have hExpEqPow2 := hMuBound (fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)) γ
    simp only [card_filter_eq_pred_count, Bool.cond_true, Bool.cond_false, ← and_assoc, ← eq_active_key_iff] at hExpEqPow2
    have hPenaltyBound : (fun a => l k c a = 1 ∧ (fun t => c a (some t)) = γ) = fun a => c a = act2 γ ∧ μ' k c a = none := by
      ext a; simp only [l, indicator_eq_one_iff, eq_active_key_iff, funext_iff (g := γ)]; tauto
    rw [hPenaltyBound]
    simp only [μ', mul_add] at e1 ⊢
    omega
  · rintro a a' (s | j) e e'
    · exact μ1 _ _ _ _ (overflow_placement_inl_iff.1 e) (overflow_placement_inl_iff.1 e')
    · obtain ⟨e1, e2⟩ := (overflow_placement_inr_iff (hMuNoneOfLOne k c a)).1 e
      obtain ⟨hExpEqPow2, hPenaltyBound⟩ := (overflow_placement_inr_iff (hMuNoneOfLOne k c a')).1 e'
      exact hRLe _ h e1 hExpEqPow2 (e2.trans hPenaltyBound.symm)
  · unfold routingFromMatching
    cases e' : μ' k c a <;> simp [l, e, e']
  have n1 := hBaseMap.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun p => .inl (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) (Sum.elim (fun a => .inr (false, a))
      fun p => .inl (.inl (cond p.1 (.inr (.inl p.2.1)) (.inl p.2.1), p.2.2))))) fun _ => DependsOnOneCoord.coord3 _
  have hNuSqComp := hNuSq.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun a => .inr (true, a)) fun p => .inl (.inl (p.1.map id .inr, p.2)))) fun _ => DependsOnOneCoord.coord3 _
  have hCoordinateFamily := indicator_forall (ι := ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J) fun a : J =>
    atom_relation (DependsOnOneCoord.coord3 (.inr (true, a))) (DependsOnOneCoord.coord3 (.inl (.inl (.inl a, .inl none)))) (DependsOnOneCoord.coord3 (.inr (false, a)))
      fun u v m => u = indicator2 (v = 1 ∧ m ≠ 1)
  refine of_size_le (elim_unique_witness (indicator_and n1 (indicator_and hCoordinateFamily hNuSqComp)) (fun x i => cond i.1
    (l (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2)
    (indicator2 (μ' (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2 ≠ none))) fun x u => ?_) ?_
  · have e : (fun p : Bool × J × Option (Fin b) => x (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) =
        fun p => cond p.1 (x (.inr (p.2.1, p.2.2))) (x (.inl (.inl p.2.1, .inl p.2.2))) :=
      funext fun ⟨s, _⟩ => by cases s <;> rfl
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Sum.map_inl, Sum.map_inr, id, e,
      Sum.forall (α := J) (β := J'), overflow_action_inl, overflow_action_inr (hMuNoneOfLOne _ _)]
    set k := fun a t => x (.inr (a, t))
    set c := fun a t => x (.inl (.inl a, .inl t))
    change ((∀ a, u (false, a) = indicator2 (μ' k c a ≠ none)) ∧ ∀ s v, _ = routedValue2 (μ' k c) _ s) ∧
      (∀ a, u (true, a) = indicator2 (c a none = 1 ∧ _)) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨e1, e2⟩, hExpEqPow2, hPenaltyBound⟩
      have hTrueSliceEqL : (fun a => u (true, a)) = l k c := funext fun a => by
        rw [hExpEqPow2, e1]; simp only [l, ne_eq, indicator_eq_one_iff, not_not]
      simp only [congrFun hTrueSliceEqL] at hPenaltyBound
      exact ⟨funext fun ⟨s, a⟩ => s.rec (e1 a) (congrFun hTrueSliceEqL a), hPenaltyBound.1, e2, hPenaltyBound.2⟩
    · rintro ⟨rfl, e1, e2, hExpEqPow2⟩
      exact ⟨⟨fun _ => rfl, e2⟩, fun a => by simp only [l, Bool.cond_true, Bool.cond_false, ne_eq, indicator_eq_one_iff, not_not],
        e1, hExpEqPow2⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    have h1 : 2 ^ (Nat.log 2 q + 1) ≤ 2 * q := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hq.ne')
    have h2 : Nat.log 2 q ≤ T := (Nat.log_mono_right (hQBound.trans hBound)).trans_eq (Nat.log_pow one_lt_two T)
    have h3 : card J * 1 ≤ card J * (q ^ 2 * w) := Nat.mul_le_mul_left _ (Nat.mul_pos (by positivity) (by omega))
    have h4 : c₁ * q ^ 2 * card J * (b + (b + 1 + card Kv) + 1) ≤ c₁ * q ^ 2 * card J * (2 * w) := by gcongr; omega
    have h5 : c₂ * (Nat.log 2 q + 1 + 1) * (2 ^ (Nat.log 2 q + 1) * a) * (b + 1 + card Kv + T + (Nat.log 2 q + 1) + 1) ≤
        c₂ * (2 * q) * (2 * q * card J) * (3 * w) := by gcongr <;> omega
    nlinarith [Nat.zero_le (c₂ * q ^ 2 * card J * w)]

end
end AuxiliaryTheory.SignedSumProduct.IndexSet
