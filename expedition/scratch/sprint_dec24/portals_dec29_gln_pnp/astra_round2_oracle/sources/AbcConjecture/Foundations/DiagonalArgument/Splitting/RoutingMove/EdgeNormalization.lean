module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Normalization

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def rR (G₁ G : Type) [Fintype G₁] [Fintype G] (q : Option (G₁ ⊕ G)) : ℕ :=
  q.elim (card G₁ * card G) (Sum.elim (fun _ => card G) fun _ => card G₁)
abbrev RoutingMoveEdgeKind (G₁ G : Type) [Fintype G₁] [Fintype G] := Σ q, Fin (rR G₁ G q)

namespace RoutingMove
variable {H D G₁ G : Type} [Fintype H] [Fintype D] [Fintype G₁] [Fintype G]

theorem finish [Nonempty G₁] [Nonempty G] (port : D × Bool ↪ H) (g : G₁ ⊕ G → Equiv.Perm H) (c : ℕ) :
    ∃ c', ∀ (𝒜 : SplittingSetting) (X X' R Λ : Type) [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ]
    (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (lab : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.Lg → 𝒜.W) → WeightRing)
    (ne : D → X' → (R → F) → ℕ) (ce : D → Bool → Fin 𝒜.z → Λ) (be : X' → (R → F) → H × (G₁ ⊕ G) → ℕ)
    (cw : H → (H × (G₁ ⊕ G)) × Fin 𝒜.z → Λ) (K N Wn : ℕ) (Ψ : ℝ), Ref 𝒜.P 𝒜.k 𝒜.f lab V →
    (∀ k o, IsShortObservable 𝒜.Γ c (ne k o)) → (∀ o p, IsShortObservable 𝒜.Γ c (be o · p)) →
    IsSplittingState 𝒜 c N (Good 𝒜.σ₁ lab) V (fun ω (a : X → Λ → 𝒜.W) => ind ((∀ k o (j : Fin 𝒜.z), j < ne k o ω →
      a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)) ∧
      ∀ o, NetworkCondition (edgeEndpoint g) (be o ω) fun v s => a (ε (o, v)) (cw v s))) →
    (∀ k o ω, ne k o ω ≤ K) → (∀ o ω p, be o ω p ≤ K) → c' * (K + 1) < 𝒜.z →
    (∀ ω, Good 𝒜.σ₁ lab ω → ∑ k, ∑ o, ne k o ω + ∑ o, ∑ p, be o ω p ≤ Wn) →
    (∀ ω, Good 𝒜.σ₁ lab ω → ((∑ k, ∑ o, ne k o ω ^ 2 + ∑ o, (card G₁ * ∑ u, ∑ i, be o ω (u, .inl i) ^ 2 +
      card G * ∑ u, ∑ i, be o ω (u, .inr i) ^ 2) : ℕ) : ℝ) ≤ Ψ) →
    ∃ (pm : RoutingMoveEdgeKind G₁ G → H → Equiv.Perm X') (fl' : RoutingMoveEdgeKind G₁ G → Equiv.Perm H),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      NormalizedState 𝒜 c' (card R) (N + 6 * Wn) (pe fun k => skew ε (pm k) (fl' k)) (c' * (K + 1))
        (2 * (Ψ / (card G₁ * card G)) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm (Option (G₁ ⊕ G)) Unit (rR G₁ G)
    (by rintro (_ | _ | _) <;> simp [rR, Fintype.card_pos]) c one_pos
  refine ⟨c', fun 𝒜 X X' R Λ _ _ _ _ π' ε lab V ne ce be cw K N Wn Ψ hR o1 o2 h b1 b2 hz hW hΨ => ?_⟩
  have hi : Function.Injective fun k => port (k, false) := fun a b h => by simpa using h
  let fl : Equiv.Perm H := Equiv.Perm.viaEmbedding ((Equiv.refl D).prodCongr (Equiv.swap false true)) port
  let pm : H → Equiv.Perm X' := Function.extend (fun k => port (k, false)) π' 1
  let mid : (D → ℕ) → H → Bd 𝒜.z Λ := fun s u => Function.extend (fun k => port (k, false))
    (fun k => (s k, (false, true), ce k))
    (fun u => (0, (false, true), fun _ j => cw u ((u, .inl (Classical.arbitrary G₁)), j))) u
  have m1 : ∀ s k, mid s (port (k, false)) = (s k, (false, true), ce k) := fun s k => hi.extend_apply ..
  have m2 : ∀ s u, (¬ ∃ k, port (k, false) = u) →
      mid s u = (0, (false, true), fun _ j => cw u ((u, .inl (Classical.arbitrary G₁)), j)) :=
    fun s u hu => Function.extend_apply' _ _ _ hu
  have m3 : ∀ s (φ : ℕ → ℕ), φ 0 = 0 → ∑ u, φ (mid s u).1 = ∑ k, φ (s k) := fun s φ h =>
    (Fintype.sum_of_injective _ hi _ _ (fun u hu => by rw [m2 s u hu, h]) fun k => by rw [m1]).symm
  have m4 : ∀ s u, (mid s u).w = (mid s u).1 := fun s u => by
    simp only [mid, Function.extend_def]; split_ifs <;> rfl
  have hG : (0 : ℝ) < card G := by exact_mod_cast Fintype.card_pos
  have hG' : (0 : ℝ) < card G₁ := by exact_mod_cast Fintype.card_pos
  have key := hn 𝒜 X X R Λ (pe fun q : Option (G₁ ⊕ G) => skew ε (q.elim pm fun _ => 1) (q.elim fl g))
    (fun q _ x ω => q.elim (mid (fun k => ne k (ε.symm x).1 ω) (ε.symm x).2) fun i =>
      (be (ε.symm x).1 ω ((ε.symm x).2, i), (false, true),
        fun b j => cw (edgeEndpoint g ((ε.symm x).2, i) b) (((ε.symm x).2, i), j))) K N Wn (Ψ / (card G₁ * card G))
    lab V hR (pe_injective _) ?_ (h.congr fun ω a => ?_) ?_ hz (fun ω hω => ?_) fun ω hω => ?_
  · refine ⟨fun k => k.1.elim pm fun _ => 1, fun k => k.1.elim fl g, ?_, one_add_one_eq_two (R := ℝ) ▸ key⟩
    rintro ⟨_ | _, _⟩ u
    · by_cases hu : ∃ k, port (k, false) = u
      · obtain ⟨k, rfl⟩ := hu
        exact .inr ⟨k, hi.extend_apply ..⟩
      · exact .inl (Function.extend_apply' _ _ _ hu)
    · exact .inl rfl
  · rintro (_ | i) _ x
    · by_cases hu : ∃ k, port (k, false) = (ε.symm x).2
      · obtain ⟨k, hk⟩ := hu
        exact ((o1 k (ε.symm x).1).map fun s => ((s, (false, true), ce k) : Bd _ _)).congr fun ω => by
          simp only [Option.elim, ← hk, m1]
      · exact (IsShortObservable.const _).congr fun ω => m2 (fun k => ne k (ε.symm x).1 ω) _ hu
    · exact (o2 (ε.symm x).1 ((ε.symm x).2, i)).map fun s => ((s, (false, true),
        fun b j => cw (edgeEndpoint g ((ε.symm x).2, i) b) (((ε.symm x).2, i), j)) : Bd _ _)
  · simp only [Option.forall, ε.surjective.forall, Prod.forall, Equiv.symm_apply_apply, Option.elim,
      forall_const, SortingNetworks.NetworkCondition]
    refine ind_congr (and_congr ⟨fun H k o => ?_, fun H o u => ?_⟩ ?_)
    · simpa [m1, pm, fl, pe, hi.extend_apply, Equiv.Perm.viaEmbedding_apply] using H o (port (k, false))
    · by_cases hu : ∃ k, port (k, false) = u
      · obtain ⟨k, rfl⟩ := hu
        simpa [m1, pm, fl, pe, hi.extend_apply, Equiv.Perm.viaEmbedding_apply] using H k o
      · simp [m2 _ _ hu]
    · simp only [pe, Bool.cond_true, Bool.cond_false, skew_apply, edgeEndpoint, id]
      exact ⟨fun H o u i => H i o u, fun H i o u => H o u i⟩
  · rintro (_ | i) _ x ω
    · by_cases hu : ∃ k, port (k, false) = (ε.symm x).2
      · obtain ⟨k, hk⟩ := hu
        simpa only [Option.elim, ← hk, m1] using b1 ..
      · simp [m2 _ _ hu]
    · exact b2 ..
  · refine le_trans (le_of_eq ?_) (hW ω hω)
    simp only [Fintype.sum_option, ← ε.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
      Option.elim, Fintype.sum_unique]
    congr 1
    · rw [sum_comm (s := (univ : Finset D))]
      exact sum_congr rfl fun o _ => m3 _ id rfl
    · rw [sum_comm]
      exact sum_congr rfl fun o _ => sum_comm
  · have k0 := hΨ ω hω
    have k1 : ∑ o, ∑ u, ((mid (fun k => ne k o ω) u).w : ℝ) ^ 2 = ∑ k, ∑ o, (ne k o ω : ℝ) ^ 2 := by
      rw [sum_comm (s := (univ : Finset D))]
      refine sum_congr rfl fun o _ => ?_
      simp only [m4]
      exact_mod_cast m3 _ (· ^ 2) rfl
    have k2 : ∀ {T : Type} [Fintype T] (φ : X' → H → T → ℝ),
        ∑ o, ∑ u, ∑ i, φ o u i = ∑ i, ∑ o, ∑ u, φ o u i := fun φ => by
      rw [sum_comm (t := (univ : Finset X'))]
      exact sum_congr rfl fun o _ => sum_comm
    push_cast at k0
    simp only [sum_add_distrib, ← mul_sum] at k0
    rw [k2, k2, ← k1] at k0
    simp only [Fintype.sum_option, Fintype.sum_sum_type, ← ε.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
      Option.elim, Fintype.sum_unique, ← sum_div, rR, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul]
    simp only [Bd.w, Bool.false_eq_true, ite_false] at k0 ⊢
    rw [div_add_div _ _ hG.ne' hG'.ne', mul_comm (card G : ℝ) (card G₁), ← add_div]
    gcongr ?_ / _
    linarith

end RoutingMove

end
end AbcFoundations.Diagonal.Splitting
