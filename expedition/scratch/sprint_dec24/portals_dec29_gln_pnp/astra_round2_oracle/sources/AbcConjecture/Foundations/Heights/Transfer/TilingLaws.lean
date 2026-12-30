module

public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanInequalities
import AbcConjecture.Foundations.Heights.JetTiling.Sum

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
theorem isZeta_tile (𝒥 : JetTheory.Jets W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ JetTheory.hi η x ≤ l) :
    IsZeta (tile 𝒥) (∑ x ∈ Λ, JetTheory.lo η x ^ 2 * JetTheory.wd η) (∑ x ∈ Λ, JetTheory.lo η x * JetTheory.wd η) l :=
  JetTiling.isZeta 𝒥 l hη hl
omit [Fact p.Prime] [NeZero p] in
theorem curveBound_tile {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (hne : α ≠ γ) (a : σ × Fin n → ℝ≥0)
    (ha : Interlace (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (η : ℝ) (Λ : Finset ℝ) (𝒥 : JetTheory.Jets W n η Λ) (l : ℝ),
      𝒥.CurveNorms → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ JetTheory.hi η x ≤ l) → 2 * k + 8 ≤ p →
      CurveBoundAt (tile 𝒥) (∑ x ∈ Λ, JetTheory.lo η x ^ 2 * JetTheory.wd η) α γ a k
        (η * (n * ∑ x ∈ Λ, JetTheory.lo η x ^ 2 * JetTheory.wd η) + c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := by
  obtain ⟨b, c, hc, hb, hmass, parts⟩ := JetTiling.exists_spread_parts hne ha
  refine ⟨2 * n * k * (2 + 2 * n + n * ∑ q, a q), fun p _ _ W η Λ 𝒥 l hK hη hη' hl hp E N β χ s hE hN hβ hs => ?_⟩
  have dep : ∀ (l : Λ) m, lev (fun j => JetTiling.spread η Λ a (α, l, j)) (m + 1) ≤
      lev (fun j => JetTiling.spread η Λ a (γ, l, j)) m := fun l m => by
    rw [JetTiling.lev_spread, JetTiling.lev_spread]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, tile 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (JetTiling.line E α γ (reduceModPrime (N v))) (JetTiling.spread η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := JetTiling.exists_lift_one (N v)
    simpa only [one_mul, JetTiling.tile_eq] using JetTiling.comb_line hE hne 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := JetTiling.exists_lift hs
  simp only [label]
  rw [JetTiling.tile_eq, JetTiling.tile_eq, JetTiling.comb_line hE hne 𝒥 hβ hχ dep, JetTiling.nrm_comb_sq 𝒥 hE, hmass,
    JetTiling.hS_eq_curve hN fun t => 𝒥.comb (JetTiling.line E α γ t) (JetTiling.spread η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := JetTiling.sum_bound 𝒥 hE hne hK hη hη' hl (b := JetTiling.spread η Λ b)
    (fun l m => by simp only [JetTiling.gap, JetTiling.lev_spread, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (JetTiling.norm_curve_le_sum_norm (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    JetTiling.nrm_spread_le 𝒥 (JetTiling.unif_line hE hne t) hη hη' hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, JetTheory.lo η x ^ 2 * JetTheory.wd η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (JetTiling.wd_nonneg hη hη')
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := JetTiling.error_le (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (JetTiling.card_mul_nonneg hη hη' hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

end AbcFoundations.Heights
