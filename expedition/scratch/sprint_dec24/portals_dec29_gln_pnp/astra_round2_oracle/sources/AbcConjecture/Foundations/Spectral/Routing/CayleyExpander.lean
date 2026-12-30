module

public import AbcConjecture.Foundations.DiagonalArgument.RatedStatements
import AbcConjecture.Preliminaries.Tensor.SpectralPoints.RoutingNetwork

@[expose] public section

open Finset

namespace AbcFoundations.Spectral.ExpanderRouting

open SpectralPoints Diagonal

variable {k D : ℕ}

private theorem cut_one (S : Bits k → Prop) [DecidablePred S] {c : Bits k → ℝ}
    (hc : ∀ u, (if S u then 1 else 0 : ℝ) = ∑ ξ, c ξ * WalshHadamardMatrix ℝ k ξ u) (g : Bits k) :
    ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) = 2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * WalshHadamardMatrix ℝ k ξ g) := by
  have hshift : ∑ u, (if S (u + g) then 1 else 0 : ℝ) = ∑ u, if S u then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight g) fun u => if S u then 1 else 0
  rw [← conv c g, ← sum_boole, two_mul (∑ u, _), mul_sum]
  nth_rewrite 2 [← hshift]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← hc, ← hc]
  by_cases h : S u <;> by_cases h' : S (u + g) <;> simp [h, h']
  norm_num

private theorem expansion (g : Fin D → Bits k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, WalshHadamardMatrix ℝ k ξ (g p) ≤ D) (S : Bits k → Prop)
    [DecidablePred S] : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
  obtain ⟨c, c0, hc⟩ := four fun u => if S u then 1 else 0
  rw [sum_boole] at c0
  have parseval : (#{u | S u} : ℝ) = 2 ^ k * ∑ ξ, c ξ ^ 2 := by
    have := cut_one S hc 0
    simp only [add_zero, ite_true, sum_const_zero, walshHadamard_comm _ (0 : Bits k), walshHadamard_zero_left, mul_one] at this
    linarith
  have hgap : ∑ ξ, c ξ ^ 2 * (2 * ∑ p, WalshHadamardMatrix ℝ k ξ (g p)) ≤ (∑ ξ, c ξ ^ 2) * D + c 0 ^ 2 * D := by
    rw [sum_mul, ← sum_ite_eq_of_mem' univ 0 (fun ξ => c ξ ^ 2 * D) (mem_univ _), ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    by_cases q : ξ = 0
    · simp [q, walshHadamard_zero_left]
      linarith
    · simpa [q] using mul_le_mul_of_nonneg_left (hg ξ q) (sq_nonneg (c ξ))
  simp only [mul_left_comm _ (2 : ℝ), ← mul_sum _ _ (2 : ℝ)] at hgap
  simp only [cut_one S hc, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have := mul_le_mul_of_nonneg_left hgap (mul_pos hN hN).le
  linear_combination this - D * 2 ^ k * parseval + D * (c 0 * 2 ^ k + #{u | S u}) * c0

private theorem expansion_min (g : Fin D → Bits k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, WalshHadamardMatrix ℝ k ξ (g p) ≤ D) (S : Bits k → Prop)
    [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : Bits k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  have h := expansion g hg S
  have hcut : ∑ p, ∑ u, (if S u ↔ S (u + g p) then (0 : ℝ) else 1) =
      #{p : Bits k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    rw [← sum_boole, Fintype.sum_prod_type_right]
    simp only [ite_not]
  have htot : #{u | S u} + #{u | ¬ S u} = 2 ^ k := by
    rw [card_filter_add_card_filter_not]
    simp
  rw [hcut, show (2 : ℝ) ^ k - #{u | S u} = #{u | ¬ S u} from sub_eq_of_eq_add' (by exact_mod_cast htot.symm)] at h
  replace h : D * (#{u | S u} * #{u | ¬ S u}) ≤ 2 ^ k * #{p : Bits k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    exact_mod_cast h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos k)
  have hmin : 2 ^ k * min #{u | S u} #{u | ¬ S u} ≤ 2 * (#{u | S u} * #{u | ¬ S u}) := by
    rw [← htot]
    rcases le_total #{u | S u} #{u | ¬ S u} with q | q
    · rw [min_eq_left q]
      nlinarith
    · rw [min_eq_right q]
      nlinarith
  nlinarith [Nat.mul_le_mul_left D hmin]

theorem connected_of_expansion (hD : 0 < D) {g : Fin D → Fin k → F2}
    (hg : ∀ (S : (Fin k → F2) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → F2) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → F2) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → F2) (hu : S u) : S v := by
  classical
  by_contra hv
  have h := hg S
  simp only [← hS, not_true, filter_false, card_empty] at h
  have h1 : 0 < #{u | S u} := card_pos.2 ⟨u, by simpa⟩
  have h2 : 0 < #{u | ¬ S u} := card_pos.2 ⟨v, by simpa⟩
  exact absurd h (not_le.2 (Nat.mul_pos hD (lt_min h1 h2)))

theorem exists_cayley (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → F2, Submodule.span F2 (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → F2) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → F2) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨g, hg⟩ := gens (k := a * a) a le_rfl
  have hexp := fun S [DecidablePred S] => expansion_min g (by exact_mod_cast hg) S
  refine ⟨g, eq_top_iff.2 fun v _ => ?_, hexp⟩
  refine connected_of_expansion (by positivity) hexp (· ∈ Submodule.span F2 (Set.range g)) (fun u p => ?_) 0 v
    (zero_mem _)
  exact (Submodule.add_mem_iff_left _ (Submodule.subset_span (Set.mem_range_self p))).symm

end AbcFoundations.Spectral.ExpanderRouting
