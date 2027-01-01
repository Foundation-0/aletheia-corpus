import Ising.Shared.Lattice.Currents.SourceDefs
import Ising.Shared.Lattice.Currents.SourceRecursion

/-!
# A zero-free disc for the even-subgraph sums, uniform in the bond set
-/

namespace Ising3D

/-- The symmetric difference of two pairs sharing the point `x`. -/
theorem symmDiff_pair_pair (x y z : Site) (hxy : x ≠ y) (hxz : x ≠ z) :
    symmDiff ({x, y} : Finset Site) {x, z} = if z = y then ∅ else {y, z} := by
  ext w
  split_ifs with h
  · subst h
    simp
  · simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hwx : w = x
    · subst hwx
      tauto
    · by_cases hwy : w = y
      · subst hwy
        have hwz : w ≠ z := fun e ↦ h e.symm
        tauto
      · tauto

/-- A bond meeting `x` has endpoint set `{x, z}` for some `z ≠ x`. -/
theorem exists_pair_eq_of_meets (b : Bond) (x : Site) (h : b.1 = x ∨ b.1 + unitVec b.2 = x) :
    ∃ z : Site, x ≠ z ∧ ({b.1, b.1 + unitVec b.2} : Finset Site) = {x, z} := by
  rcases h with h | h
  · refine ⟨b.1 + unitVec b.2, ?_, by rw [h]⟩
    rw [← h]
    exact bond_fst_ne_snd b
  · exact ⟨b.1, fun hx ↦ bond_fst_ne_snd b (hx.symm.trans h.symm), by
      rw [h, Finset.pair_comm]⟩

/-- Deleting one bond: `(1 - |v|) |W_{G \ b}| ≤ |W_G|` as soon as the two-point sum of the
endpoints of `b` is dominated by `W_{G \ b}`. -/
theorem norm_sourceSum_erase_le (G : Finset Bond) (b : Bond) (hb : b ∈ G) (v : ℂ)
    (h : ‖sourceSum (G.erase b) {b.1, b.1 + unitVec b.2} v‖ ≤ ‖sourceSum (G.erase b) ∅ v‖) :
    (1 - ‖v‖) * ‖sourceSum (G.erase b) ∅ v‖ ≤ ‖sourceSum G ∅ v‖ := by
  have hsd : symmDiff (∅ : Finset Site) {b.1, b.1 + unitVec b.2} = {b.1, b.1 + unitVec b.2} :=
    bot_symmDiff _
  rw [sourceSum_erase G b hb ∅ v, hsd]
  set S := sourceSum (G.erase b) {b.1, b.1 + unitVec b.2} v
  set W := sourceSum (G.erase b) ∅ v
  have h1 := norm_sub_le (W + v * S) (v * S)
  rw [add_sub_cancel_right, norm_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left h (norm_nonneg v)
  linarith

/-- The two-point bound `|W_G^{xy}| ≤ (q^{deg x} - 1) |W_G^∅|` together with `W_G^∅ ≠ 0`,
by strong induction on the number of bonds, where `(1 - |v|) q = 1` and `q^6 ≤ 2`. -/
theorem sourceSum_two_point_bound (v : ℂ) (q : ℝ) (hq : (1 - ‖v‖) * q = 1) (hq1 : 1 ≤ q)
    (hq6 : q ^ 6 ≤ 2) (n : ℕ) : ∀ G : Finset Bond, G.card = n →
    sourceSum G ∅ v ≠ 0 ∧ ∀ x y : Site, x ≠ y →
      ‖sourceSum G {x, y} v‖ ≤ (q ^ bondDegree G x - 1) * ‖sourceSum G ∅ v‖ := by
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro G hG
  have ha : 0 ≤ ‖v‖ := norm_nonneg v
  have hdom : ∀ (d : ℕ) (s w : ℝ), d ≤ 6 → 0 ≤ w → s ≤ (q ^ d - 1) * w → s ≤ w := by
    intro d s w hd hw hs
    have : q ^ d ≤ q ^ 6 := pow_le_pow_right₀ hq1 hd
    nlinarith
  have hIH : ∀ b ∈ G, sourceSum (G.erase b) ∅ v ≠ 0 ∧ ∀ x y : Site, x ≠ y →
      ‖sourceSum (G.erase b) {x, y} v‖ ≤
        (q ^ bondDegree (G.erase b) x - 1) * ‖sourceSum (G.erase b) ∅ v‖ := by
    intro b hb
    have hpos := Finset.card_pos.mpr ⟨b, hb⟩
    exact ih _ (by rw [Finset.card_erase_of_mem hb]; omega) _ rfl
  have hstar : ∀ b ∈ G, (1 - ‖v‖) * ‖sourceSum (G.erase b) ∅ v‖ ≤ ‖sourceSum G ∅ v‖ := by
    intro b hb
    refine norm_sourceSum_erase_le G b hb v ?_
    exact hdom _ _ _ (bondDegree_le_six _ _) (norm_nonneg _)
      ((hIH b hb).2 _ _ (bond_fst_ne_snd b))
  have hne : sourceSum G ∅ v ≠ 0 := by
    rcases G.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · rw [sourceSum_empty_empty]
      exact one_ne_zero
    · intro h0
      have h1 := hstar b hb
      rw [h0, norm_zero] at h1
      have h2 := norm_pos_iff.mpr (hIH b hb).1
      nlinarith
  refine ⟨hne, fun x y hxy ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (bondDegree G x) with h0 | hpos
  · rw [sourceSum_eq_zero_of_bondDegree_eq_zero G {x, y} x (Finset.mem_insert_self x {y}) h0 v,
      h0]
    simp
  obtain ⟨b, hb⟩ : (G.filter fun b ↦ b.1 = x ∨ b.1 + unitVec b.2 = x).Nonempty := by
    rw [← Finset.card_pos]
    exact hpos
  obtain ⟨hbG, hbx⟩ := Finset.mem_filter.mp hb
  obtain ⟨z, hxz, hpair⟩ := exists_pair_eq_of_meets b x hbx
  have hdeg : bondDegree G x = bondDegree (G.erase b) x + 1 := by
    rw [bondDegree_erase G b hbG x, ite_eq_left (hbx.imp Eq.symm Eq.symm)]
  obtain ⟨-, hP⟩ := hIH b hbG
  have hS : ‖sourceSum (G.erase b) (symmDiff {x, y} {b.1, b.1 + unitVec b.2}) v‖ ≤
      ‖sourceSum (G.erase b) ∅ v‖ := by
    rw [hpair, symmDiff_pair_pair x y z hxy hxz]
    split_ifs with hzy
    · exact le_rfl
    · exact hdom _ _ _ (bondDegree_le_six _ _) (norm_nonneg _) (hP y z (Ne.symm hzy))
  have hxy' := hP x y hxy
  have hst := hstar b hbG
  rw [sourceSum_erase G b hbG {x, y} v, hdeg]
  set S := sourceSum (G.erase b) (symmDiff {x, y} {b.1, b.1 + unitVec b.2}) v
  set j := bondDegree (G.erase b) x
  set w' := ‖sourceSum (G.erase b) ∅ v‖
  set w := ‖sourceSum G ∅ v‖
  have hw' : w' ≤ q * w := by
    have h3 := mul_le_mul_of_nonneg_left hst (by linarith : (0 : ℝ) ≤ q)
    calc w' = q * ((1 - ‖v‖) * w') := by rw [← mul_assoc, mul_comm q, hq, one_mul]
      _ ≤ q * w := h3
  have hQ : 1 ≤ q ^ j := one_le_pow₀ hq1
  have h4 := mul_le_mul_of_nonneg_left hw' (by linarith : 0 ≤ q ^ j - 1 + ‖v‖)
  have h5 := mul_le_mul_of_nonneg_left hS ha
  have h1 := norm_add_le (sourceSum (G.erase b) {x, y} v) (v * S)
  rw [norm_mul] at h1
  have heq : (q ^ j - 1 + ‖v‖) * (q * w) = (q ^ (j + 1) - 1) * w := by
    rw [pow_succ]
    linear_combination (-w) * hq
  linarith

/-- For `|v| ≤ 1/10` and every finite bond set `G` of `ℤ³`, the even-subgraph sum
`W_G^∅(v) = Σ_{E ⊆ G even} v^{|E|}` does not vanish. -/
theorem sourceSum_empty_ne_zero (G : Finset Bond) (v : ℂ) (hv : ‖v‖ ≤ 1 / 10) :
    sourceSum G ∅ v ≠ 0 := by
  have ha : 0 ≤ ‖v‖ := norm_nonneg v
  have h1a : 0 < 1 - ‖v‖ := by linarith
  have hq : (1 - ‖v‖) * (1 - ‖v‖)⁻¹ = 1 := mul_inv_cancel₀ h1a.ne'
  have hq1 : 1 ≤ (1 - ‖v‖)⁻¹ := (one_le_inv₀ h1a).mpr (by linarith)
  have hq6 : (1 - ‖v‖)⁻¹ ^ 6 ≤ 2 := by
    rw [inv_pow]
    have h9 : (9 / 10 : ℝ) ^ 6 ≤ (1 - ‖v‖) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num at h9 ⊢; linarith)
  exact (sourceSum_two_point_bound v _ hq hq1 hq6 G.card G rfl).1

end Ising3D
