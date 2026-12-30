import GaussianModel.AllRanks.HodgeSign.Nullity
import GaussianModel.AllRanks.Defs.Shtukas

namespace Grand.Sign
variable {n : ℕ} [HasField n]

theorem isSteady_of_seesChains {Y : Numbers (Exponent n) (2 * frank n)}
    (places : ∃ k, ∀ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) → Y.SeesChains φ) : IsSteady Y := fun φ k u => by
  by_cases e : k + 1 = 2 * frank n
  swap; · exact ⟨0, fun t _ => by simpa [Fin.prod_univ_succ, fibre] using (Y.graded (Fin.cons (poles (t • φ)) fun i => poles (u i)) e).le⟩
  obtain rfl : k = 2 * frank n - 1 := by omega
  obtain ⟨s, places⟩ := places
  let ψ (i : ℕ) : Exponent n := if h : i < 2 * frank n - 1 + 1 then Matrix.vecCons φ u ⟨i, h⟩ else 0
  obtain ⟨C, h⟩ := places ψ (summable_of_ne_finset_zero (s := .range (2 * frank n - 1 + 1)) fun i m => by
    simp only [ψ, mt Finset.mem_range.2 m, dite_false]
    exact Test.gauge_zero s)
  refine ⟨C, fun t m => ?_⟩
  simpa [fibre] using h 1 (-poles (t • φ)) (fun i => poles (u i)) one_pos (isToric_poles _).neg (fun _ => isPolytope_poles _) fun c M _ sum => by
    have le (i) : |c.val (Matrix.vecCons φ u i)| ≤ M := by simpa only [ψ, i.2, dite_true] using le_hasSum sum i.1 fun _ _ => abs_nonneg _
    have p (χ) : poles χ c.val ≤ |c.val χ| := max_le (le_abs_self _) (abs_nonneg _)
    refine ⟨?_, fun j => (abs_of_nonneg (poles_nonneg _ _)).trans_le ((p _).trans (le j.succ))⟩
    rw [one_mul, Pi.neg_apply, neg_le_neg_iff]
    refine (p _).trans (le_trans ?_ (le 0))
    rw [show c.val (t • φ) = t * c.val φ from (c.G ∘ₗ Exponent.incl).map_smul t φ, abs_mul, abs_of_nonneg m.1]
    exact mul_le_of_le_one_left (abs_nonneg _) m.2

end Grand.Sign
