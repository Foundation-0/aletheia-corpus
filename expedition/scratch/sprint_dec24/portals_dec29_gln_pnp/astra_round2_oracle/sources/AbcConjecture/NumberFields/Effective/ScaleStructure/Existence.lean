import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.ScaleData
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone AbcFoundations.WittJets.ExactSetup

theorem existsTiledExactSetup_holds : ExistsTiledExactSetup := by
  classical
  intro A d c₀ n b C J hA hB jets
  have ht : (20 : ℝ) ≤ Real.log J := by
    have := hB.t_ge.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have ht3 : 3 ≤ Real.log J := by linarith
  have hJ : (20 : ℝ) ≤ J := hB.J_ge
  have hb2 : 2 ≤ b := le_trans (by norm_num) hB.b_ge
  obtain ⟨hη, hη'⟩ := eta_mem ht3
  have h0 : (1 : ℝ) / 2 ≤ 1 / 2 := le_rfl
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  have small : 3 * eta J < 1 - 1 / 2 := by
    have e1 : eta J ≤ 1 / 400 := by
      rw [eta, inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hL : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := windows (1 / 2) (eta J) (Real.log J ^ b) with hΛ
  have mem := windows_mem h0 h1 hη hη' hL
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := jets Λ (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (windows_disjoint h0 hη hη' hL)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb2
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have p1 : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    have p2 := hB.pow_b
    have p3 : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  choose ζ' beside using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    exists_beside (hKN P h.1 h.2).2 hη.le (windows_nonempty h0 h1 hη hη' hL small)
      (windows_subset h0 h1 hη hη' low (high.trans h.1)) (windows_card_wd h0 h1 hη hη') (lam := lamOf b J)
      fun l hl => (mem l hl).2.trans le_lamOf
  let ζ : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then tile (𝒥 P h.1 h.2) else fun _ _ => 0
  let ζ'' : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have tiled : Tiled d b C J Λ ζ := ⟨ht3, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
    (windows_card h0 h1 hη hη').trans_eq ?_, 𝒥, fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩
  rotate_left
  · rw [eta, inv_pow, div_inv_eq_mul]
  · have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    funext σ _
    exact dif_pos hh
  have bes : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
      Beside (eta J) Λ (lamOf b J) (ζ'' P) (ζ P) := by
    intro P h h'
    have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    exact (beside P hh).congr (by funext σ _; exact dif_pos hh) (by funext σ _; exact dif_pos hh)
  exact ⟨⟨b, C, c₀, J, hA, hB, ζ, ζ'', tiled, bes⟩, rfl, rfl, rfl, rfl⟩

end AbcNumberFields.E.ScaleData
