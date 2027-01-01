import Erdos1183.Exceptional
import Erdos1183.Uniform

/-! The moment of a random coarse-bin coefficient averaged over a pool of primes. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical Real
noncomputable section

variable {R : ℕ} [NeZero R]
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod R) ℂ)


def energy (L : ℕ) (y : ZMod R) (p : ℕ) : ℝ :=
  (∑ b ∈ range (p-1), ‖binSum L (((b : ZMod R)+1)*((p : ZMod R)⁻¹*y))‖^2) /
    ((p-1 : ℕ) : ℝ)

theorem energy_nn (L : ℕ) (y : ZMod R) (p : ℕ) : 0 ≤ energy L y p := by
  unfold energy
  positivity

theorem energy_le {p L : ℕ} (y : ZMod R) (hp : p.Prime) : energy L y p ≤ (L:ℝ)^2 := by
  unfold energy
  rw [div_le_iff₀ (by exact_mod_cast (by have := hp.two_le; omega : 0 < p-1)),mul_comm ((L:ℝ)^2)]
  exact binSum_trivial ((p : ZMod R)⁻¹*y) L (p-1)

theorem energy_good {p L : ℕ} {y : ZMod R} (hL : 0 < L) (hy : High L y)
    (hp : p.Prime) (hu : p.Coprime R) (good : p ∉ badSet L y) :
    energy L y p ≤ 2 * L := by
  have hz : (p : ZMod R)*((p : ZMod R)⁻¹*y) = y := by
    rw [← mul_assoc,ZMod.coe_mul_inv_eq_one p hu,one_mul]
  have hs := spread_of_not_bad hp hy hz good
  unfold energy
  rw [div_le_iff₀ (by exact_mod_cast (by have := hp.two_le; omega : 0 < p-1))]
  exact (hs.estimate hL).trans_eq (by ring)

theorem energy_average {L : ℕ} {y : ZMod R} (hL : 0 < L) (hy : High L y)
    {s : Finset ℕ} [Nonempty s]
    (hs : ∀ p ∈ s, p.Prime ∧ p.Coprime R)
    (he : L * (badSet L y).card ≤ s.card) :
    (Law.uniform s).E (fun p => energy L y p.val) ≤ 3 * L := by
  rw [Law.E_uniform_on s (energy L y)]
  have hc : 0 < s.card := Fintype.card_coe s ▸ Fintype.card_pos
  rw [div_le_iff₀ (by positivity)]
  let t := badSet L y
  calc
    _ ≤ ∑ p ∈ s, (2*(L : ℝ) + if p ∈ t then (L:ℝ)^2 else 0) := by
      apply sum_le_sum
      intro p hp
      by_cases h : p ∈ t
      · rw [ite_eq_left h]
        exact (energy_le y (hs p hp).1).trans (le_add_of_nonneg_left (by positivity))
      · rw [ite_eq_right h,add_zero]
        exact energy_good hL hy (hs p hp).1 (hs p hp).2 h
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,← sum_filter,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      have ht : (s.filter (· ∈ t)).card ≤ t.card :=
        card_le_card fun _ ha => (mem_filter.mp ha).2
      have ha : (L : ℝ) * ((s.filter (· ∈ t)).card : ℝ) ≤ s.card := by
        exact_mod_cast (Nat.mul_le_mul_left _ ht).trans he
      linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg L)]

/-- Disjoint pools remove the need to condition on distinctness of the primes. -/
theorem split_pools (s : Finset ℕ) {m t : ℕ} (ht : m*t ≤ s.card) :
    ∃ v : Fin m → Fin t → s, Function.Injective (Function.uncurry v) := by
  have he : Fintype.card (Fin m × Fin t) ≤ Fintype.card s := by simpa using ht
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  exact ⟨fun i j => e (i,j), e.injective⟩

end
end Erdos1183.Slot
