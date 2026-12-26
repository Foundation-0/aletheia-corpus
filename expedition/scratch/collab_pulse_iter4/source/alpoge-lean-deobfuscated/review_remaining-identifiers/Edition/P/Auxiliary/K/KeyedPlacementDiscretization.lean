/- Reading edition
Defines bounded active keys, replicated keys and a discretized placement built from sorted
local maps and shifts. Proves injectivity, coverage and counting bounds, then assembles a
small invariant placement assuming approximate key matching.
-/

module
public import P.Auxiliary.S.ShiftedPlacementLoadBalancing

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

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

def ActiveKeysBounded (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → binaryEncode (fun t => c o (some t)) < B

lemma ActiveKeysBounded.leftOutputKeys {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : ActiveKeysBounded B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : IsPartialInjection Ψ) : ActiveKeysBounded B (leftOutputKeys Ψ c) := by
  intro o ho
  obtain ⟨o', e⟩ := exists_preimage_of_output_eq_one ho
  rw [output_eq_of_injective_placement hΨ c e] at ho ⊢
  exact h o' ho

lemma pred_count_equiv (σ : J ≃ J) (p : J → Prop) : predCount (fun s => p (σ s)) = predCount p := by
  unfold predCount
  exact Finset.card_equiv σ (by simp)

lemma sum_pred_count_eq_prod_count {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, predCount (fun a => p (g, a)) = predCount p := by
  simp only [predCount, Finset.card_filter, Fintype.sum_prod_type]

def replicatedKey {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := act2 (binaryDecode b s.1)

lemma replicated_key_count_ge {π : ℕ} {γ : Fin b → F} (h : binaryEncode γ < B) :
    π ≤ predCount fun s : Fin B × Fin π => replicatedKey b s = act2 γ := by
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin π)))
    (t := {s : Fin B × Fin π | replicatedKey b s = act2 γ}) (fun p => ((⟨binaryEncode γ, h⟩ : Fin B), p))
    (by
      intro p _
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, congrArg act2 (eq_binaryDecode_of_encode_eq rfl).symm⟩) (by intro p _ p' _ e; simpa using e)
  simpa [predCount] using this

lemma active_key_injective {γ γ' : Fin b → F} (h : act2 γ = act2 γ') : γ = γ' := by
  funext t
  simpa [act2] using congrFun h (some t)

section
variable {Good : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def liftedRouting (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → BinaryVector T) (c : BinaryVector T × J → Option (Fin b) → F) :
    BinaryVector T × J → Option (BinaryVector T × (J ⊕ J')) :=
  shiftPlacement d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)

lemma shift_placement_ne_none_of_active {k : BinaryVector T → J → Option (Fin b) → F} {c : BinaryVector T × J → Option (Fin b) → F}
    {φ : BinaryVector T → J → Option (J ⊕ J')} (h : ∀ g, IsKeyedRouting (k g) (fun a => c (g, a)) (φ g)) (d : J ⊕ J' → BinaryVector T)
    (o : BinaryVector T × J) (e : c o none = 1) : shiftPlacement d φ o ≠ none := by
  simpa [shiftPlacement] using (h o.1).total o.2 e

lemma shifted_sorted_placement_bounds (h1 : ∀ k c, KeyMultiplicityBounds B q k c → Good k c) (h2 : ∀ k c, Good k c → IsKeyedRouting k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, HasContiguousFibers e fun s => c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → BinaryVector T)
    {c : BinaryVector T × J → Option (Fin b) → F} (hc : ActiveKeysBounded B c) :
    (∀ g, Good (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ IsPartialInjection (liftedRouting φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → liftedRouting φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * predCount (fun s => leftOutputKeys (liftedRouting φ σ (shift e m ι) c) c (g, s) = act2 γ) ≤
      ∑ j ∈ range m, predCount (fun a => c (g - ι j, a) = act2 γ) + m * m := by
  have hg : ∀ g, Good (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by dsimp only; rw [pred_count_equiv (σ fun a => c (g, a)) (fun a => c (g, a) = act2 γ)]; omega⟩
  have hEmbed := fun g => h2 _ _ (hg g)
  refine ⟨hg, IsPartialInjection.shiftPlacement fun g => (hEmbed g).inj, fun o => shift_placement_ne_none_of_active hEmbed _ o, fun γ g => ?_⟩
  have := shifted_label_count_le e hm ι c _ _ hEmbed (fun g => hσ fun a => c (g, a)) γ g
  rwa [Finset.sum_congr rfl fun j _ => pred_count_equiv (σ fun a => c (g - ι j, a)) (fun a => c (g - ι j, a) = act2 γ)] at this
end

abbrev SegmentOutputs (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem residue_zero_iff_exists_nsmul {c₁ : ℕ} (hM : HasApproximateKeyMatching c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (Good : (BinaryVector T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (BinaryVector T × Fin B × Fin π → Option (Fin b) → F) → BinaryVector T × Fin B × Fin π →
        Option (BinaryVector T × SegmentOutputs (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : BinaryVector T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | binaryEncode (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, binaryEncode (k o) < B) → Good (fun o => act2 (k o)) ∧ IsPartialInjection (Ψ fun o => act2 (k o)) ∧
          (∀ o, Ψ (fun o => act2 (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => act2 (k o)) o = some (g, .inl (.inl (.inl s))) → binaryEncode (k o) = s.1) ∧
      HasInvariantPlacementSize (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) Good Ψ := by
  obtain ⟨c₀, hc₀⟩ := scaledGermValuation hM
  refine ⟨9 * c₀ + 10 ^ 6, fun T B π q b hq hB hBb hBetaT hLeast hTCard => ?_⟩
  have hp2 : 1 ≤ 2 ^ (T / 2 + 3) := Nat.one_le_two_pow
  have hqLe : q ≤ B * π := le_trans (by
    calc q = q * 1 * 1 := by ring
      _ ≤ q * B * 2 ^ (T / 2 + 3) := by gcongr; omega) hLeast
  have hTPowLe : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨J', _, Good, φ, hJ', -, h1, h2, hst⟩ := hc₀ (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4)
    hq hB (by simpa using hqLe) (by simpa using hTCard) (by simp; omega)
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := Nat.exists_eq_add_one.mpr (by omega)
  have : Nonempty (Fin B × Fin π) := ⟨(⟨0, hB⟩, ⟨0, by rcases Nat.eq_zero_or_pos π with h | h <;> simp_all⟩)⟩
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simpa using hn)
  obtain ⟨σ, hσ, hPlacement⟩ := exists_grouping_perm_with_size_bound (C := Option (Fin b)) e (T := T) (hn ▸ hTCard) (by simpa using hBetaT)
  obtain ⟨ι₁, ι₂, hι⟩ := exists_injective_shift_sums (T := T) (T₁ := T / 2) (T₂ := T - T / 2) (by omega)
  have hA := ((hst.sorted hPlacement).shiftPlacement (shift e (2 ^ (T / 2)) ι₁ : _ ⊕ J' → BinaryVector T))
  have hB' := ((hst.sorted hPlacement).shiftPlacement (shift e (2 ^ (T - T / 2)) ι₂ : _ ⊕ J' → BinaryVector T))
  have hC := (hst.fix_target_keys (replicatedKey (π := π) b)).shiftPlacement (0 : _ ⊕ J' → BinaryVector T)
  refine ⟨J', inferInstance, _, _,
    le_trans hJ' (by simp only [Fintype.card_prod, Fintype.card_fin]; gcongr; omega), ?_, (hA.composeLeft (hB'.composeLeft hC)).mono ?_⟩
  · intro k hkProp hk
    set c0 : BinaryVector T × (Fin B × Fin π) → Option (Fin b) → F := fun o => act2 (k o) with hc0
    have hBoundedC0 : ActiveKeysBounded B c0 := fun o _ => hk o
    obtain ⟨g1, p1, t1, n1⟩ := shifted_sorted_placement_bounds h1 h2 hσ (m := 2 ^ (T / 2)) (by positivity) ι₁ hBoundedC0
    have hFirstPlace := hBoundedC0.leftOutputKeys p1
    obtain ⟨g2, p2, t2, hSecondBounds⟩ := shifted_sorted_placement_bounds h1 h2 hσ (m := 2 ^ (T - T / 2)) (by positivity) ι₂ hFirstPlace
    have hL2 := hFirstPlace.leftOutputKeys p2
    set c1 := leftOutputKeys (liftedRouting φ σ (shift e (2 ^ (T / 2)) ι₁) c0) c0 with hc1
    set c2 := leftOutputKeys (liftedRouting φ σ (shift e (2 ^ (T - T / 2)) ι₂) c1) c1 with hcBound3
    have hPowSumLe : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have a1 : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2) * 2 :=
        (Nat.pow_le_pow_right (by norm_num) (show T - T / 2 ≤ T / 2 + 1 by omega)).trans_eq (pow_succ _ _)
      have a2 : 2 ^ (T / 2 + 3) = 2 ^ (T / 2) * 8 := by rw [pow_add]; norm_num
      have a3 := Nat.one_le_two_pow (n := T / 2)
      omega
    have hRowProp : ∀ g, Good (replicatedKey b) fun a => c2 (g, a) := by
      intro g
      refine h1 _ _ ⟨fun a => hL2 (g, a), fun γ hγ => ?_⟩
      have hsum : ∑ g, predCount (fun a => c0 (g, a) = act2 γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
        rw [sum_pred_count_eq_prod_count (fun o => c0 o = act2 γ), ← pow_add, show T / 2 + (T - T / 2) = T by omega]
        refine le_trans (Finset.card_le_card ?_) (hkProp ⟨binaryEncode γ, hγ⟩)
        intro o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => congrArg binaryEncode (active_key_injective h)
      have hSplitCount := two_shift_count_le (by positivity) (by positivity) ι₁ ι₂ hι (fun g => predCount fun a => c0 (g, a) = act2 γ)
        (fun g => predCount fun a => c1 (g, a) = act2 γ) (fun g => predCount fun a => c2 (g, a) = act2 γ) hsum (fun g => n1 γ g)
        (fun g => hSecondBounds γ g) g
      have hP := replicated_key_count_ge (π := π) hγ
      simp only [Fintype.card_prod, Fintype.card_fin]
      have k1_2 := Nat.mul_le_mul_left q hSplitCount
      have k2 := Nat.mul_le_mul_left q hP
      have hLower8 := Nat.mul_le_mul_left q hPowSumLe
      have hqMulLe : q * 2 ^ (T / 2 + 3) ≤ q * B * 2 ^ (T / 2 + 3) := by
        rw [mul_comm q B, mul_assoc]; exact Nat.le_mul_of_pos_left _ hB
      exact (k1_2.trans_eq (by ring : q * (π + 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2)) =
        q * π + q * (1 + 2 ^ (T    / 2) + 2 ^ (T - T / 2)))).trans (add_le_add k2 ((hLower8.trans hqMulLe).trans hLeast))
    have hM3 := fun g => h2 _ _ (hRowProp g)
    refine ⟨⟨g1, g2, hRowProp⟩, IsPartialInjection.composeLeft p1 (IsPartialInjection.composeLeft p2 (IsPartialInjection.shiftPlacement fun g => (hM3 g).inj)), fun o => ?_, fun o g s h => ?_⟩
    · refine compose_left_ne_none (t1 o rfl) fun p hp => compose_left_ne_none (t2 p ?_) fun p' hp' => shift_placement_ne_none_of_active hM3 0 p' ?_
      · rw [hc1, output_eq_of_injective_placement p1 c0 hp]; rfl
      · rw [hcBound3, output_eq_of_injective_placement p2 c1 hp', hc1, output_eq_of_injective_placement p1 c0 hp]; rfl
    · rw [compose_left_inl_iff, Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      rw [compose_left_inl_iff, Option.bind_eq_some_iff] at h
      obtain ⟨p', hp', h⟩ := h
      rw [shift_placement_eq_some_iff] at h
      have hk' := ((hM3 p'.1).key p'.2 s h.1).1
      change c2 p' = replicatedKey b s at hk'
      rw [hcBound3, output_eq_of_injective_placement p2 c1 hp', hc1, output_eq_of_injective_placement p1 c0 hp] at hk'
      rw [active_key_injective hk', binaryEncode_binaryDecode (s.1.isLt.trans_le hBb)]
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    rw [← hn]
    have k1_2 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (by omega)
    have k2 : B * π * (T + 1) ^ 3 ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
    have hLower8 : B * π * (T + 1) ^ 4 ≤ q ^ 2 * (B * π * (T + 1) ^ 4) := Nat.le_mul_of_pos_left _ (by positivity)
    generalize B * π = X at k1_2 k2 hLower8 ⊢
    generalize (T + 1) ^ 4 = Y at k1_2 k2 hLower8 ⊢
    generalize (T + 1) ^ 3 = Z at k1_2 k2 hLower8 ⊢
    generalize q ^ 2 = Q at k1_2 k2 hLower8 ⊢
    nlinarith [Nat.zero_le (X * Y)]

end
end AuxiliaryTheory.SignedSumProduct.IndexSet
