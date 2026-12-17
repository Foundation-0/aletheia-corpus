import Conjectures.Asides.Xkcd2529Economy

/-! # Uniform approximation, with bounds on the moment orders and tuple counts -/

namespace MarbleWalk.Approx
open Filter
noncomputable section

theorem root_eq (n : ℕ) : root n = (Real.log n)^((1:ℝ)/8) := by
  have hn : 0 ≤ Real.log n := by
    by_cases he : n = 0
    · simp [he]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he)
  rw [root,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
    ← Real.rpow_mul hn,← Real.rpow_mul hn]
  norm_num

/-- For small spacings this gives the actual approximation and the order
of every joint count requested by its moment table. -/
theorem uniform_error : ∀ᶠ n : ℕ in atTop, ∀ N k : ℕ, 0 < N → N*k = n →
    (N:ℝ) ≤ (root n)^2 →
    let z := root n
    let m := cutoff n N
    2 ≤ m ∧ m ≤ k ∧
    |approximation N k m (cap k) (order z k) - mean N k| ≤ Real.exp (-z) ∧
    ∀ h, m ≤ h → h < k →
      (order z k h:ℝ) * z^10 ≤ 6401*(n:ℝ) ∧
      ∀ j ≤ order z k h, (tableSize n j:ℝ) ≤ Real.exp (51208*n/z^2) := by
  filter_upwards [eventually_parameters] with n he
  intro N k hN hn hs
  have p := he N k hN hn hs
  subst n
  exact ⟨p.m_two,p.m_le_k,certified hN p.m_two p.m_le_k (fun _ _ _ => le_rfl) p.early_le,
    fun _ hh hk => ⟨p.degree_bound hh hk,fun _ hj => p.table_bound hh hk hj⟩⟩

/-- In the complementary range the multiplicities give exact counts. -/
theorem uniform_grouping : ∀ᶠ n : ℕ in atTop, ∀ N k : ℕ, 0 < N → N*k = n →
    (root n)^2 ≤ (N:ℝ) →
    ((Grouping.sets N k).card:ℝ) ≤ Real.exp (4*n*Real.log (Real.log n)/(root n)^2) := by
  filter_upwards [root_top.eventually (eventually_ge_atTop 2),eventually_gt_atTop (0:ℕ)]
    with n hz hn
  intro N k hN he hs
  subst n
  exact group_count hz (root_power hn) hN hs

end
end MarbleWalk.Approx
