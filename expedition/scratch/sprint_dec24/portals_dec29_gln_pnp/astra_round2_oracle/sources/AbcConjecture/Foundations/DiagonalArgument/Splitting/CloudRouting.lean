module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Defs
public import AbcConjecture.Preliminaries.Tensor.FiniteFieldNets.Balancing
import AbcConjecture.Foundations.DiagonalArgument.Splitting.CloudRouting.RelayCounting
import AbcConjecture.Foundations.DiagonalArgument.Splitting.CloudRouting.Cells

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
open Cloud

private def Balances {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (g : G → H) (m c₀ : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] (loc : E → H), ∃ (pos : ℕ → E → H) (mv : ℕ → E → Option G),
    pos 0 = loc ∧ (∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) ∧
    card G * ∑ u, ∑ o, (∑ i : Fin m, nb fun e => pos i e = u ∧ mv i e = some o) ^ 2 ≤
      2 * (1000 * ∑ u, nb (loc · = u) ^ 2 + c₀) ∧
    ∀ v, card H * nb (pos m · = v) ^ 2 ≤ 1000 * ∑ u, nb (loc · = u) ^ 2 + c₀

private lemma balances {k a : ℕ} (hk : k ≤ a * a) :
    ∃ (g : Fin (2 * 4 ^ a) → Bits k) (m c₀ : ℕ), Balances g m c₀ := by
  obtain ⟨g, m, c₀, h⟩ := @RankBalancing.bal ⟨ZMod 2⟩ a k hk
  refine ⟨g, m, c₀, fun E _ loc => ?_⟩
  obtain ⟨pos, mv, start, step, load, top⟩ := h E loc
  simp only [← predicateCount_eq_card_filter] at load top
  refine ⟨pos, mv, start, step, ?_, fun v => ?_⟩
  · rw [Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 2 load
  · simpa using top v

private lemma cl_of_balances {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {g : G → H} {m c₀ : ℕ}
    (hb : Balances g m c₀) {C d β ld : ℕ} (hβ : 0 < β) (hC : ld * d ≤ C * β) :
    VertexBlockWireRouting (fun o => Equiv.addRight (g o)) d β ld (4000 + C ^ 2 * 4000) := by
  obtain ⟨h, hh⟩ : ∃ h, h = card H := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (h * h) + h * β := ⟨_, rfl⟩
  refine ⟨(8 * m + 9) + h * (t + 2) + (2 * c₀ + C ^ 2 * (2 * c₀ + 2 * (h * t ^ 2))), fun J _ a b => ?_⟩
  obtain ⟨pos, mv, start, step, load, top⟩ := hb (J × Bool) fun e => cond e.2 a b e.1
  obtain ⟨c, hc⟩ := valiant_exists_relay_balanced (pos m)
  obtain ⟨v, -, hv⟩ := exists_max_image univ (fun v => nb (pos m · = v)) univ_nonempty
  obtain ⟨r, r₁, r₂⟩ := exists_layers (nb (pos m · = v) + 2 * (h * h)) h0 hβ
  rw [add_assoc, ← ht] at r₂
  rw [← hh] at hc top
  obtain ⟨s, inj, hs⟩ := slots (p := pos m) (c := fun e => c e.1) (r := r) (β := β) fun u w =>
    Nat.le_of_mul_le_mul_left ((hc u w).trans ((Nat.add_le_add_right (hv u (mem_univ _)) _).trans r₁)) h0
  have ends : ∀ p : J × Bool → Prop, nb p ≤ 2 * card J := fun p => (card_le_univ _).trans (by simp [mul_comm])
  have cells : h * (h * (r * β)) ≤ h * (t + 2) * (card J + 1) := by
    have := ends (pos m · = v)
    rw [mul_assoc h (t + 2)]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  refine ⟨r, fun p => ∑ i : Fin m, nb fun e => pos i e = p.1 ∧ mv i e = some p.2, ?_, fun p => ?_, ?_,
    fun 𝓦 Λ cl cl' => ?_⟩
  ·
    have : r ≤ h * (h * (r * β)) := (Nat.le_mul_of_pos_right r hβ).trans
      ((Nat.le_mul_of_pos_left _ h0).trans (Nat.le_mul_of_pos_left _ h0))
    simp only [add_mul _ _ (card J + 1)]
    omega
  ·
    have : ∑ i : Fin m, nb (fun e => pos i e = p.1 ∧ mv i e = some p.2) ≤ (8 * m + 9) * (card J + 1) := by
      refine (sum_le_card_nsmul _ _ _ fun _ _ => ends _).trans ?_
      rw [card_univ, Fintype.card_fin, smul_eq_mul]
      nlinarith
    simp only [add_mul _ _ (card J + 1)] at this ⊢
    omega
  ·
    have cost := cost_router_sum_sq_le hC r₂
    have hQ := sq_ends a b
    have hv := top v
    rw [← hh]
    generalize ∑ u, nb (a · = u) ^ 2 + ∑ u, nb (b · = u) ^ 2 = Z at *
    have := Nat.mul_le_mul_left (C ^ 2) (by omega : 2 * (h * nb (pos m · = v) ^ 2) + 2 * (h * t ^ 2) ≤
      4000 * Z + (2 * c₀ + 2 * (h * t ^ 2)))
    rw [mul_add _ (4000 * Z)] at this
    rw [add_mul, mul_assoc (C ^ 2)]
    dsimp only
    omega
  ·
    obtain ⟨f, hf, value⟩ := wires_eq_up_to_router_uses (start ▸ walk (𝓦 := 𝓦) g step m) inj hs cl cl'
    refine ⟨f, hf.mono ?_ fun _ => le_rfl, value⟩
    have : (4 * m + 3) * (card J * 2) + 3 * card J ≤ (8 * m + 9) * (card J + 1) := by nlinarith
    simp only [← hh, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, add_mul _ _ (card J + 1)] at this ⊢
    omega

theorem vertexBlockRouting_holds : Cloud := by
  refine fun C => ⟨4000 + C ^ 2 * 4000, fun k a d β ld hk hβ hC => ?_⟩
  obtain ⟨g, m, c₀, hb⟩ := balances hk
  exact ⟨_, cl_of_balances hb hβ hC⟩

end
end AbcFoundations.Diagonal.Splitting
