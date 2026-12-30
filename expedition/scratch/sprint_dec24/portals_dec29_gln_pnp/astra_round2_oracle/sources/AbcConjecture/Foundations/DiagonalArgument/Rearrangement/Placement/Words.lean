module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.Placement.TwoRounds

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

variable {J P P' C Kv Kv' I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma rename_eq {o : O} {g : G} {p' : P'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  unfold rename
  rcases Ψ o with _ | ⟨g', p⟩
  · simp
  · simp only [Option.map_some, Prod.map, id, Option.some.injEq, Prod.mk.injEq]; grind

lemma IsPartialInjective.rename (h : IsPartialInjective Ψ) : IsPartialInjective (rename ρ Ψ) := by
  rintro a b ⟨g, p⟩ e e'
  obtain ⟨p, e1, rfl⟩ := (rename_eq ρ).1 e
  obtain ⟨p', e2, e3⟩ := (rename_eq ρ).1 e'
  exact h _ _ _ e1 (ρ.injective e3 ▸ e2)

variable [Fintype O] (v : O → F) (g : G)
lemma mv_rename (p : P) : mv (rename ρ Ψ) v (g, ρ p) = mv Ψ v (g, p) := mv_congr fun _ => by simp [rename_eq]
lemma mv_rename_out {p' : P'} (h : ¬ ∃ p, ρ p = p') : mv (rename ρ Ψ) v (g, p') = 0 :=
  mv_miss fun _ e => h (((rename_eq ρ).1 e).imp fun _ => And.right)
end

lemma CoverNetMovesRecords.rename [Fintype P'] [Fintype C] [Fintype Kv] {Good : (Bits T × J → C → F) → Prop}
    {Ψ : (Bits T × J → C → F) → Bits T × J → Option (Bits T × P)} (h : CoverNetMovesRecords Kv s Good Ψ) (ρ : P ↪ P') :
    CoverNetMovesRecords Kv (s + card P' * (card C + card Kv)) Good fun c => rename ρ (Ψ c) := by
  have h1 := rc_comp (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2))
    h fun _ => Lit.var _
  have h2 := rc.loc (T := T) (isPlainNet_forall fun i : P' × (C ⊕ Kv) => isPlainNet_one_ind (ι := (J ⊕ P') × (C ⊕ Kv))
    (Lit.var (.inr i.1, i.2)) (Lit.var (.inr i.1, i.2)) (Lit.var (.inr i.1, i.2))
    fun u _ _ => (¬ ∃ p, ρ p = i.1) → u = 0)
  refine rc_congr (rc_mul h1 h2) (by simp) fun x => ?_
  simp only [prod_ind, ind_mul, Sum.map_inl, Sum.map_inr, id, and_assoc, Prod.forall]
  refine ind_congr (and_congr_right' ⟨fun H => ⟨fun g p r => (H ..).trans (mv_rename ..), fun g p r n =>
    (H ..).trans (mv_rename_out ρ _ _ n)⟩, fun H g p r => ?_⟩)
  by_cases n : ∃ p₀, ρ p₀ = p
  · obtain ⟨p, rfl⟩ := n
    exact (H.1 ..).trans (mv_rename ..).symm
  · exact (H.2 g p r n).trans (mv_rename_out ρ _ _ n).symm

lemma CoverNetMovesRecords.chunks [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {Good : (Bits T × J → Option (Fin b) → F) → Prop}
    {Ψ : (Bits T × J → Option (Fin b) → F) → Bits T × J → Option (Bits T × P)} (h : CoverNetMovesRecords Kv s Good Ψ)
    (ε : Kv' ↪ I × Kv) : HasCoverNet (card P * (b + 1) + card I * s) fun x : Bits T → J × Fin b ⊕ (J ⊕ P) × Kv' → F =>
      ind (Good (fun o => act fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        mv (Ψ fun o => act fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have h1 := fun i : I => rc_comp (f := fun (y : (J × Fin b ⊕ (J ⊕ P) × Kv') ⊕ P × Option (Fin b) → F)
    (j : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) => j.2.elim
      (fun t => j.1.elim (fun a => act (fun t => y (.inl (.inl (a, t)))) t) fun p => y (.inr (p, t)))
      fun v => Function.extend ε (fun v' => y (.inl (.inr (j.1, v')))) 0 (i, v)) h (by
      rintro ⟨j, t | v⟩
      · rcases j with a | p
        exacts [t.rec (Lit.const 1) fun _ => Lit.var _, Lit.var _]
      · exact lit_extend₂ ε (fun v' => Sum.inl (Sum.inr (j, v'))) (i, v))
  refine rc_congr (rc_elim (rc_all h1) (fun x g j => mv (Ψ fun o => act fun t => x o.1 (.inl (o.2, t)))
    (fun o => act (fun t => x o.1 (.inl (o.2, t))) j.2) (g, j.1)) fun x u => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := Option (Fin b))]
  constructor
  · intro H
    have H₀ := H (Classical.arbitrary I)
    refine ⟨funext₂ fun g j => (H₀.2 g j.1).1 j.2, H₀.1, fun g p v => ?_⟩
    have := ((H (ε v).1).2 g p).2 (ε v).2
    simpa only [Prod.mk.eta, ε.injective.extend_apply] using this
  · rintro ⟨rfl, h1, h2⟩ i
    refine ⟨h1, fun g p => ⟨fun _ => rfl, fun v => ?_⟩⟩
    by_cases n : ∃ v', ε v' = (i, v)
    · obtain ⟨v', e⟩ := n
      simp only [← e, ε.injective.extend_apply, h2]
    · simp [Function.extend_apply' _ _ _ n, mv_eq]

lemma exists_ports {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : Out J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (α := (J' ⊕ J') ⊕ J') (β := Fin R) (by simp; omega)
  refine ⟨(((Equiv.sumAssoc ..).sumCongr (.refl _)).trans (Equiv.sumAssoc ..)).toEmbedding.trans
    ((Function.Embedding.refl J).sumMap r), ?_⟩
  rintro (((p | p) | p) | p) s <;> simp

theorem place_words_of {c₁ : ℕ} (hM : MatchKeys c₁) : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (Bits T × Fin B × Fin π → Fin b → F) → Bits T × Fin B × Fin π → Bits T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | nv (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, nv (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → nv (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv],
        ∃ Θ : (Bits T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → WeightRing,
        HasCoverNet (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : Bits T × Fin B × Fin π | nv (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : Bits T × Fin B × Fin π, nv (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = ind (∀ g p v, x g (.inr (.inr p, v)) = moved (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c, h⟩ := three hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB hb hT h1 h2 hR hR' => ?_⟩
  obtain ⟨J', _, Good, Ψ, a1, a2, a3⟩ := h T B π q b hq hB hb hT h1 h2
  obtain ⟨ρ, hρ⟩ := exists_ports (J := Fin B × Fin π) (J' := J') (R := R) (Nat.le_of_mul_le_mul_left (c := q)
    (by nlinarith [Nat.zero_le ((Nat.log 2 q + 1) * B * (B * π))]) hq)
  let ψ := fun (k : Bits T × Fin B × Fin π → Fin b → F) o =>
    (rename ρ (Ψ fun o => act (k o)) o).getD (o.1, .inl o.2)
  have hψ : ∀ k : Bits T × Fin B × Fin π → Fin b → F, (∀ o, Ψ (fun o => act (k o)) o ≠ none) → ∀ o p,
      ψ k o = p ↔ rename ρ (Ψ fun o => act (k o)) o = some p := fun k hk o p => by
    obtain ⟨p', e⟩ := Option.ne_none_iff_exists'.1 (hk o)
    simp [ψ, rename, e]
  refine ⟨ψ, fun k k1 k2 => ?_, fun Kv _ => ?_⟩
  · obtain ⟨-, i, t, key⟩ := a2 k k1 k2
    refine ⟨fun o o' e => i.rename ρ _ _ _ ((hψ k t _ _).1 e) ((hψ k t _ _).1 rfl), fun o g p e => ?_⟩
    obtain ⟨p', e1, e2⟩ := (rename_eq ρ).1 ((hψ k t _ _).1 e)
    exact key o g p (hρ _ _ e2 ▸ e1)
  have w0 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  generalize (T + 1) ^ 4 = w at a3 w0 ⊢
  have hN : 0 < B * π := lt_of_lt_of_le (by positivity) h1
  have : Nonempty (Fin B × Fin π) := Fintype.card_pos_iff.1 (by simpa using hN)
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin (card Kv / w + 1) × Fin w) (by
    simpa [mul_comm] using (Nat.lt_mul_div_succ (card Kv) (show 0 < w by omega)).le)
  refine ⟨_, rc.mono ((a3.rename ρ).chunks ε) ?_, fun x k1 k2 => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    have b1 : (card Kv / w + 1) * w ≤ card Kv + w := by
      rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have b2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    generalize card Kv / w + 1 = n at b1 ⊢
    generalize B * π = N, q ^ 2 = Q, card Kv = v at b1 b2 hR' ⊢
    calc (N + R) * (b + 1) + n * (c * Q * N * w + (N + R) * (b + 1 + w))
        ≤ Q * (2 * N) * (v + w) + n * (c * Q * N * w + Q * (2 * N) * (2 * w)) := by
          have : N + R ≤ Q * (2 * N) := le_trans (by omega) (Nat.le_mul_of_pos_left _ b2)
          gcongr ?_ * ?_ + n * (_ + ?_ * ?_) <;> omega
      _ = Q * (2 * N) * (v + w) + (c + 4) * Q * N * (n * w) := by ring
      _ ≤ Q * (2 * N) * (v + w) + (c + 4) * Q * N * (v + w) := by gcongr
      _ = (c + 6) * Q * N * (v + w) := by ring
      _ ≤ _ := by gcongr; omega
  · obtain ⟨g, -, t, -⟩ := a2 (fun o t => x o.1 (.inl (o.2, t))) k1 k2
    simp only [g, true_and, mv, moved, hψ _ t]

end
end AbcFoundations.Diagonal.Place
