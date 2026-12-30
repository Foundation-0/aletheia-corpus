module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Normalization
import AbcConjecture.Foundations.DiagonalArgument.Splitting.StarMove.Stages

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev StarMoveEdgeKind₂ (D Sy : Type) :=
  Σ q : StarMoveIndex D Sy ⊕ Gd D Sy, Fin (q.elim (fun _ => 640) fun _ => 1279)

open AbcFoundations.Diagonal.Splitting.Star in
theorem star (D Sy : Type) [Fintype D] [Fintype Sy] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : SplittingSetting) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ), 𝒜.IsAdmissibleSplittingSetting → 𝒜.k < 𝒜.km →
    HasCrossing 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    NormalizedState 𝒜 c nR N (fun (k : D × StarLabel D Sy × StarLabel D Sy) b o => (pe π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × StarLabel D Sy × StarLabel D Sy) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.sz c' ≤ 𝒜.nb →
    NormalizedState (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X)) (fun (k : StarMoveEdgeKind₂ D Sy) b => vs π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith)), by
      rw [add_sub_cancel, Real.sq_sqrt (by linarith)]⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * ((1 + ε) * (1 + ε⁻¹)))
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (Gd D Sy) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨c₂, hn⟩ := norm (StarMoveIndex D Sy ⊕ Gd D Sy) (Fin 5) mult (by rintro (_ | _) <;> simp)
    (card (StarMoveIndex D Sy) * (c₁ + 2) + card (StarLabel D Sy × StarLabel D Sy) + card (Gd D Sy × Fin 4) + 22 * c₁ + 7000) hε
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + (t + 4) * card (Gd D Sy) + t + card (StarLabel D Sy) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk ⟨A, ⟨ψ, hψ, hsplit⟩, hA⟩
    ⟨R, Λ, _, _, cl, n, lab, V, hR, href, hst, hob, hK, hΨ⟩ hz hB hnb hsz => ?_⟩
  have hG : 4 * card (Gd D Sy) ≤ (t + 4) * card (Gd D Sy) := Nat.mul_le_mul_right _ (by omega)
  have hKz : c₂ * (2 * K + 1) + 40 * (K + 1) ≤ c' * (K + 1) :=
    le_trans (by nlinarith) (Nat.mul_le_mul_right (K + 1) (by omega : 2 * c₂ + 40 ≤ c'))
  obtain ⟨V', href', s₁⟩ := expand ok hk hψ href (fun k o ω => (hK k o ω).trans (by omega)) (hR.trans hnb)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (szl (by omega))) hsz)
    (le_trans (by
      rw [Fintype.card_prod, Fintype.card_prod _ X]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (le_trans (IsSmallType.fin.mono (by omega)) pow_le_size₂)) hsz) hst
  obtain ⟨n', hn'⟩ : ∃ n' : StarMoveEdgeKind D Sy → X → (R ⊕ ((Gd D Sy × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) → ℕ,
    n' = fun k o ω => n k o fun r => ω (.inl r) := ⟨_, rfl⟩
  rw [← hn'] at s₁
  have hob' : ∀ k o, IsShortObservable 𝒜.Γ c (n' k o) := fun k o => hn' ▸ (hob k o).comp _
  have hK' : ∀ k o ω, n' k o ω ≤ K := fun k o ω => hn' ▸ hK ..
  have hΨ' : ∀ ω, Good 𝒜.σ₁ (labelsAfterStarEpoch lab (𝒜.P.i₀ + 𝒜.k)) ω → ∑ k, ∑ o, (n' k o ω : ℝ) ^ 2 ≤ Ψ :=
    fun ω hω => hn' ▸ hΨ _ (good_left hω)
  have hμ := fun o => hc₁ ▸ isShortObservable_mu (fun u b => Sum.inr (u, b)) o hob'
  have rows : ∀ ω o g row, (mu n' (fun u b => Sum.inr (u, b)) o ω g).2 row ≤
      8 * bc (mu n' (fun u b => Sum.inr (u, b)) o ω g).1 := fun ω o g row =>
    predicateCount_le_eight_mul (c := bc (lens (n' · · ω) o g)) (by have := bc_lens_mul_four_le (n := (n' · · ω)) o g; have := hK' (e0 g) o ω; omega)
  have s₂ := Star.cross (𝒜 := 𝒜.next 1) hA hsplit hμ hK' (by dsimp only; omega) (fun ω hω => l1 (hΨ' ω hω) hB) s₁
  have s₃ := settle (𝒜 := 𝒜.next 1) (fun o => (hμ o).map opt) (fun _ _ _ => rfl) s₂
  refine (hn (𝒜.next 1) X X _ _ (fun q b => vs π q b) _ (2 * K) _ (3 * B) _ _ V' href'
    (fun q b => (vs π q b).injective)
    (fun q p o => (isShortObservable_bundle (fun k o => (hob' k o).mono (by omega)) hμ (fun o => (hμ o).map opt) q p o).mono (by omega))
    (s₃.mono (by omega) le_rfl) (fun q p o ω => bd_le (fun _ _ => rfl) (rows ω) (hK' · · ω) q p o)
    (by dsimp only; omega)
    (fun ω hω => (bd_sum (fun _ _ => rfl) (rows ω)).trans (Nat.mul_le_mul_left 3 (l1 (hΨ' ω hω) hB)))
    fun ω hω => cost_starMove_bound_of_few_heavy_blocks (𝒜 := 𝒜.next 1) hε (fun k o => (hK' k o ω).trans (by dsimp only; omega)) (good_flag hω)
      (hΨ' ω hω)).mono (by omega) ?_ ?_ (by omega) ?_
  · have : card (Gd D Sy) * 3 ≤ c' := by omega
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod _ X, Fintype.card_fin,
      show card (Bool ⊕ Unit) = 3 by simp]
    nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) this]
  · nlinarith [Nat.mul_le_mul_right B (by omega : 31 ≤ c'),
      Nat.mul_le_mul_right (card X) (by omega : 4 * card (Gd D Sy) ≤ c')]
  · have pos : 0 ≤ (1 + ε) * (1 + ε⁻¹) := by positivity
    have h1 : ((1 + δ) * card (Gd D Sy) + c₂ : ℝ) ≤ c' := by
      have : t * card (Gd D Sy) + c₂ ≤ c' := by rw [add_mul] at hc'; omega
      refine le_trans ?_ (Nat.cast_le.2 this); push_cast; gcongr; linarith
    have h2 : (2 * ((1 + ε) * (1 + ε⁻¹)) : ℝ) ≤ c' :=
      le_trans (by linarith) (Nat.cast_le.2 (by omega : t ≤ c'))
    have h3 := mul_le_mul_of_nonneg_right h1 (card X).cast_nonneg
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
    rw [← hεδ] at h3 ⊢
    dsimp only
    linarith

end
end AbcFoundations.Diagonal.Splitting
