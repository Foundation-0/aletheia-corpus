module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Defs
public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.FourWordCrossing
import AbcConjecture.Foundations.DiagonalArgument.Splitting.CrossingRouterGadget.Crossing
import AbcConjecture.Foundations.DiagonalArgument.Splitting.CrossingRouterGadget.RouterUniversalTable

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

def WordCrossingByNets [Val] (D j : ℕ) (p : UseSizes) (l s : ℕ) : Prop := ∃ A : CrossingTable (BitWord l), XId D j p A ∧
  ∀ row st side, HasWordNet s (A row st side) ∧ ∀ a, VariablesInRange j (j + 1) (A row st side a) ∧ nrm D (A row st side a) ≤ 2 ^ (2 * s)
def WordRouterByNets [Val] (D j : ℕ) (p : UseSizes) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : RouterTable (BitWord l) H G β ld, RId D j p fl (· + q) A ∧
  ∀ st v, HasWordNet s (A st v) ∧ ∀ a, VariablesInRange j (j + 1) (A st v a) ∧ nrm D (A st v a) ≤ 2 ^ (2 * s)

theorem cross_of [Val] {D j l s : ℕ} {p : UseSizes} (h : Quad D j p 4 (2 ^ l) s) :
    WordCrossingByNets D j p l (1000 * (s + 2 ^ l)) := cross_words h

def HasCommonRouterTable {k d : ℕ} (g : Fin d → Bits k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.Has j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → WordRouterByNets D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * lg (2 ^ l)⟩ l
      (K * 2 ^ l * lg (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem exists_hasCommonRouterTable (h : RatedCayleyRouting) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → Bits k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, HasCommonRouterTable g β ld K C C' b n φ := by
  obtain ⟨K₀, h⟩ := h
  refine ⟨K₀ + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, hν, hβ, hg, hld, n₀, b, h⟩ := h ν k₀
  obtain ⟨n₁, h₁⟩ := WordRouter.exists_state_count_le_two_pow b
  have hK : 0 < WordRouter.cK (2 ^ k) d β ld := by unfold WordRouter.cK; omega
  refine ⟨k, hk, d, g, β, ld, hd, hν, by omega, by rw [add_mul, add_mul]; omega,
    n₀ + n₁ + 2 * WordRouter.cK (2 ^ k) d β ld, b, _, hK, fun C C' n hC hC' hn => ?_⟩
  have h1 : 1 ≤ C' := (Nat.mul_pos hK (by omega)).trans_le hC'
  have h2 : ∀ a ≤ n₀ + n₁ + 2 * WordRouter.cK (2 ^ k) d β ld, a * (C + C') ^ 3 ≤ n := fun a ha =>
    (Nat.mul_le_mul_right _ ha).trans hn
  obtain ⟨φ, h3, h4⟩ := WordRouter.exists_universal_router_table hd (by omega) hg (h C C' n hC h1 (h2 _ (by omega))) le_rfl hC hC'
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (h2 _ (by omega))) (h₁ _ n (by omega) (h2 _ (by omega)))
  exact ⟨φ, h3, h4⟩

lemma WordCrossingByNets.mono [Val] {D j l s s' : ℕ} {p p' : UseSizes} (h : WordCrossingByNets D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : WordCrossingByNets D j p' l s' := by
  obtain ⟨A, ⟨ψ, tri, hψ⟩, hA⟩ := h
  exact ⟨A, ⟨ψ, fun x => (tri x).mono h1 h2 h3 h4, hψ⟩, fun row st side => ⟨isPlainNet_mono (hA row st side).1 h0, fun a =>
    ⟨((hA row st side).2 a).1, ((hA row st side).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩
lemma WordRouterByNets.mono [Val] {D j l s s' β ld : ℕ} {p p' : UseSizes} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : WordRouterByNets D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : WordRouterByNets D j p' l s' fl β ld := fun q => by
  obtain ⟨A, tri, hA⟩ := h q
  exact ⟨A, fun x => (tri x).mono h1 h2 h3 h4, fun st v => ⟨isPlainNet_mono (hA st v).1 h0, fun a =>
    ⟨((hA st v).2 a).1, ((hA st v).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩

end
end AbcFoundations.Diagonal.Splitting
