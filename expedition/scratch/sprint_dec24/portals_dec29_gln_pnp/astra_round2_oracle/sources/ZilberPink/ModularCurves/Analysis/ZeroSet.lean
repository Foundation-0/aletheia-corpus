import Mathlib
import ZilberPink.ModularCurves.Analysis.Statements
import ZilberPink.ModularCurves.Analysis.ZeroCount

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.FlatTaylorEstimate

open Metric

theorem zero_finset {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]
    (c : ∀ a, ℂ → J a → ℂ) (P : ∀ a, J a → Prop) (μ : ℕ) (κ ρ : ℝ) (ζ0 : ℂ) (hρ : 0 < ρ)
    (hTD : ∀ a α, P a α → TaylorDomination μ κ ρ (fun z => c a z α) ζ0) (hθ : 0 < theta μ κ) :
    ∃ Z : Finset ℂ, ζ0 ∈ Z ∧ (∀ z ∈ Z, z ∈ ball ζ0 (theta μ κ * ρ)) ∧
      (Z.card : ℝ) ≤ 1 + (Fintype.card (Σ a, J a) : ℝ) * μ ∧
      ∀ a α z, P a α → z ∈ ball ζ0 (theta μ κ * ρ) → c a z α = 0 → z ∈ Z := by
  let Zer : (Σ a, J a) → Set ℂ := fun x =>
    {z | z ∈ ball ζ0 (theta μ κ * ρ) ∧ P x.1 x.2 ∧ c x.1 z x.2 = 0}
  have henc : ∀ x, (Zer x).encard ≤ μ := by
    intro x
    by_cases hP : P x.1 x.2
    · have hsub : Zer x ⊆ {z | z ∈ ball ζ0 (theta μ κ * ρ) ∧ (fun z => c x.1 z x.2) z = 0} :=
        fun z hz => ⟨hz.1, hz.2.2⟩
      refine (Set.encard_le_encard hsub).trans ?_
      exact zeroCount_holds μ κ ρ _ ζ0 hρ (hTD _ _ hP)
    · have : Zer x = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hP hz.2.1
      rw [this, Set.encard_empty]
      simp
  have hfin : ∀ x, (Zer x).Finite := fun x => Set.finite_of_encard_le_coe (henc x)
  refine ⟨insert ζ0 (Finset.univ.biUnion fun x => (hfin x).toFinset), Finset.mem_insert_self _ _,
    ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact mem_ball_self (mul_pos hθ hρ)
    · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.1 hz
      exact ((hfin x).mem_toFinset.1 hx).1
  · have hcard : ∀ x, (hfin x).toFinset.card ≤ μ := by
      intro x
      have h := henc x
      rw [(hfin x).encard_eq_coe_toFinset_card] at h
      exact_mod_cast h
    have h1 := Finset.card_insert_le ζ0 (Finset.univ.biUnion fun x => (hfin x).toFinset)
    have h2 : (Finset.univ.biUnion fun x => (hfin x).toFinset).card ≤
        Fintype.card (Σ a, J a) * μ := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ x, (hfin x).toFinset.card ≤ ∑ _x : (Σ a, J a), μ := Finset.sum_le_sum fun x _ => hcard x
        _ = Fintype.card (Σ a, J a) * μ := by simp
    have h3 : (insert ζ0 (Finset.univ.biUnion fun x => (hfin x).toFinset)).card ≤
        1 + Fintype.card (Σ a, J a) * μ := by omega
    exact_mod_cast h3
  · intro a α z hP hz h0
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2
      ⟨⟨a, α⟩, Finset.mem_univ _, (hfin _).mem_toFinset.2 ⟨hz, hP, h0⟩⟩)

theorem one_le_log_inv {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) : 1 ≤ Real.log (1 / η) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h4 : 4 ≤ 1 / η := by
    rw [le_div_iff₀ hη]
    linarith
  linarith [Real.exp_one_lt_d9]

theorem sixteen_le_inv_sq {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) : 16 ≤ r⁻¹ ^ 2 := by
  have h4 : 4 ≤ r⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hr]
    linarith
  nlinarith

end ZilberPinkModularCurves.A.FlatTaylorEstimate
