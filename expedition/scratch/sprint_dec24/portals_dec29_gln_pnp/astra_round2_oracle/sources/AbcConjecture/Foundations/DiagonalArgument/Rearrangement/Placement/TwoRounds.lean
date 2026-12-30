module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.Placement.EvenSpreading

@[expose] public section

namespace AbcFoundations.Diagonal.Place
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

def Low (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → nv (fun t => c o (some t)) < B

lemma Low.nxt {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : Low B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : IsPartialInjective Ψ) : Low B (nxt Ψ c) := fun p e => by
  obtain ⟨o, ho⟩ := exists_lft_eq_some_of_nxt_eq_one e
  rw [nxt_eq_of_lft_eq_some hΨ c ho] at e ⊢
  exact h o e

lemma cn_comp_equiv (σ : J ≃ J) (p : J → Prop) : cn (fun s => p (σ s)) = cn p :=
  card_bij (fun s _ => σ s) (by simp) (by simp) fun s hs => ⟨σ.symm s, by simpa using hs, by simp⟩

lemma sum_cn_prod {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, cn (fun a => p (g, a)) = cn p := by
  simp only [cn, card_filter, Fintype.sum_prod_type]

def placeKey {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := act (vn b s.1)

lemma le_count_placeKey {π : ℕ} {γ : Fin b → F} (h : nv γ < B) :
    π ≤ cn fun s : Fin B × Fin π => placeKey b s = act γ := by
  rw [← card_filter_eq_cn]
  refine (card_fin π).ge.trans (card_le_card_of_injOn (fun p => (⟨_, h⟩, p)) (fun p _ => ?_) fun _ _ _ _ e => by
    simpa using e)
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, congrArg act (eq_vn_of_nv_eq rfl).symm⟩)

lemma act_inj {γ γ' : Fin b → F} (h : act γ = act γ') : γ = γ' := funext (eq_act.1 h).2

section
variable {Good : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def round (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → Bits T) (c : Bits T × J → Option (Fin b) → F) :
    Bits T × J → Option (Bits T × (J ⊕ J')) :=
  glob d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)

lemma glob_total {k : Bits T → J → Option (Fin b) → F} {c : Bits T × J → Option (Fin b) → F}
    {φ : Bits T → J → Option (J ⊕ J')} (h : ∀ g, Moves (k g) (fun a => c (g, a)) (φ g)) (d : J ⊕ J' → Bits T)
    (o : Bits T × J) (e : c o none = 1) : glob d φ o ≠ none := by
  simpa [glob] using (h o.1).total o.2 e

lemma dealing_round_count_le (h1 : ∀ k c, Enough B q k c → Good k c) (h2 : ∀ k c, Good k c → Moves k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, Grouped e fun s => c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → Bits T)
    {c : Bits T × J → Option (Fin b) → F} (hc : Low B c) :
    (∀ g, Good (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ IsPartialInjective (round φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → round φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * cn (fun s => nxt (round φ σ (shift e m ι) c) c (g, s) = act γ) ≤
      ∑ j ∈ range m, cn (fun a => c (g - ι j, a) = act γ) + m * m := by
  have g1 : ∀ g, Good (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by rw [cn_comp_equiv _ fun a => c (g, a) = act γ]; exact Nat.le_add_right ..⟩
  have g2 := fun g => h2 _ _ (g1 g)
  refine ⟨g1, IsPartialInjective.glob fun g => (g2 g).inj, glob_total g2 _, fun γ g => ?_⟩
  exact (shift_count e hm ι c _ _ g2 (fun g => hσ fun a => c (g, a)) γ g).trans_eq
    (congrArg (· + m * m) (sum_congr rfl fun j _ => cn_comp_equiv _ fun a => c (g - ι j, a) = act γ))
end

abbrev Out (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem three {c₁ : ℕ} (hM : MatchKeys c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (Good : (Bits T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (Bits T × Fin B × Fin π → Option (Fin b) → F) → Bits T × Fin B × Fin π →
        Option (Bits T × Out (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : Bits T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | nv (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, nv (k o) < B) → Good (fun o => act (k o)) ∧ IsPartialInjective (Ψ fun o => act (k o)) ∧
          (∀ o, Ψ (fun o => act (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => act (k o)) o = some (g, .inl (.inl (.inl s))) → nv (k o) = s.1) ∧
      CoverNetMovesRecords (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) Good Ψ := by
  obtain ⟨c, hS⟩ := stage hM
  refine ⟨9 * c + 10 ^ 6, fun T B π q b hq hB hb hT h1 h2 => ?_⟩
  have hJ : card (Fin B × Fin π) = B * π := by simp
  have hq' : q * 2 ^ (T / 2 + 3) ≤ B * π := le_trans (by gcongr; exact Nat.le_mul_of_pos_right _ hB) h1
  have hqJ : q ≤ B * π := (Nat.le_mul_of_pos_right _ (by positivity)).trans hq'
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := ⟨B * π - 1, by omega⟩
  have w1 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  obtain ⟨J', _, Good, φ, s1, -, s3, s4, s5⟩ := hS (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4) hq hB
    (hJ ▸ hqJ) (hJ ▸ h2) (by simp; omega)
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (hJ.trans hn)
  have : Nonempty (Fin B × Fin π) := ⟨e.symm 0⟩
  obtain ⟨σ, hσ, nσ⟩ := sorter (C := Option (Fin b)) e (hn ▸ h2) (by simpa)
  obtain ⟨ι₁, ι₂, hι⟩ := exists_complementary_directions (show T / 2 + (T - T / 2) = T by omega)
  have net := ((s5.sorted nσ).glob (shift e (2 ^ (T / 2)) ι₁)).cmp
    (((s5.sorted nσ).glob (shift e (2 ^ (T - T / 2)) ι₂)).cmp ((s5.fixed (placeKey b)).glob 0))
  refine ⟨J', inferInstance, _, _, s1.trans (by rw [hJ]; gcongr; omega), fun k k1 k2 => ?_, net.mono ?_⟩
  swap
  · simp only [hJ, Fintype.card_option, Fintype.card_fin, ← hn]
    have a1 : (T + 1) ^ 3 ≤ (T + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : 1 ≤ q ^ 2 := by apply Nat.one_le_pow; exact hq
    have a3 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := by gcongr; omega
    have a4 := Nat.mul_le_mul_left (B * π) a1
    have a5 := Nat.mul_le_mul_right (B * π * (T + 1) ^ 4) a2
    generalize (T + 1) ^ 4 = w, (T + 1) ^ 3 = w', B * π = N, q ^ 2 = Q at a3 a4 a5 ⊢
    nlinarith
  have l0 : Low B fun o => act (k o) := fun o _ => k2 o
  obtain ⟨g1, i1, t1, n1⟩ := dealing_round_count_le s3 s4 hσ (Nat.two_pow_pos (T / 2)) ι₁ l0
  have l1 := l0.nxt i1
  obtain ⟨g2, i2, t2, n2⟩ := dealing_round_count_le s3 s4 hσ (Nat.two_pow_pos (T - T / 2)) ι₂ l1
  have l2 := l1.nxt i2
  set Ψ₁ := round φ σ (shift e (2 ^ (T / 2)) ι₁) fun o => act (k o)
  set x₁ := nxt Ψ₁ fun o => act (k o)
  set Ψ₂ := round φ σ (shift e (2 ^ (T - T / 2)) ι₂) x₁
  set x₂ := nxt Ψ₂ x₁
  have g3 : ∀ g, Good (placeKey b) fun a => x₂ (g, a) := fun g => s3 _ _ ⟨fun a => l2 (g, a), fun γ hγ => by
    have e0 : ∑ g, cn (fun a => act (k (g, a)) = act γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
      rw [sum_cn_prod fun o => act (k o) = act γ, ← pow_add, show T / 2 + (T - T / 2) = T by omega, ← card_filter_eq_cn]
      exact (card_le_card fun o ho => by simpa using congrArg nv (act_inj (mem_filter.1 ho).2)).trans (k1 ⟨_, hγ⟩)
    have e1 := two_shifts (Nat.two_pow_pos _) (Nat.two_pow_pos _) ι₁ ι₂ hι _ _ _ e0 (n1 γ) (n2 γ) g
    have e2 := le_count_placeKey (π := π) hγ
    have e3 : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e4 : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have := Nat.two_pow_pos (T / 2); simp only [pow_succ] at e3 ⊢; omega
    rw [hJ]
    exact (Nat.mul_le_mul_left q (e1.trans (by omega))).trans ((mul_add q _ _).le.trans (Nat.add_le_add_left hq' _))⟩
  have m3 := fun g => s4 _ _ (g3 g)
  refine ⟨⟨g1, g2, g3⟩, i1.cmp (i2.cmp (IsPartialInjective.glob fun g => (m3 g).inj)), fun o => cmp_ne_none (t1 o rfl) fun p hp => ?_,
    fun o g s h => ?_⟩
  · have a1 : x₁ p none = 1 := congrFun (nxt_eq_of_lft_eq_some i1 _ hp) none
    exact cmp_ne_none (t2 p a1) fun p' hp' => glob_total m3 _ _ ((congrFun (nxt_eq_of_lft_eq_some i2 _ hp') none).trans a1)
  · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 (cmp_inl.1 h)
    obtain ⟨p', hp', h⟩ := Option.bind_eq_some_iff.1 (cmp_inl.1 h)
    have := ((nxt_eq_of_lft_eq_some i2 x₁ hp').trans (nxt_eq_of_lft_eq_some i1 _ hp)).symm.trans ((m3 p'.1).key _ _ (glob_eq.1 h).1).1
    rw [act_inj this, nv_vn_of_lt_two_pow (s.1.2.trans_le hb)]

end
end AbcFoundations.Diagonal.Place
