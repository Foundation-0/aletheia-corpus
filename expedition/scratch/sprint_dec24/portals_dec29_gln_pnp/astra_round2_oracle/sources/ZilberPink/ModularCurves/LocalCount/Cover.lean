import Mathlib
import ZilberPink.ModularCurves.LocalCount.RelationCoefficients
import ZilberPink.ModularCurves.Analysis.CoverGrouping
import ZilberPink.ModularCurves.Analysis.Cover

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H.RelationClassCover

open Metric Finset

noncomputable section

variable {n : ℕ}

theorem card_indexSubsets_le_two_pow (mz : ℕ) : Fintype.card (IndexSubsets mz) ≤ 2 ^ 8 :=
  (Fintype.card_subtype_le _).trans (by simp [Fintype.card_finset])

theorem card_monomialType_le (J : Finset (Fin 8)) (d : ℕ) :
    Fintype.card (MonomialType J d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card := by
  rw [Fintype.card_coe]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem log_facts (T η : ℝ) (hT : 2 ≤ T) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (T / η) ^ 2 := by
  have h8 : 8 ≤ T / η := by
    rw [le_div_iff₀ hη]; nlinarith
  have hL1 : 1 ≤ Real.log (T / η) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have h1 : Real.log (1 / η) ≤ Real.log (T / η) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hη.le)
  exact ⟨h0, by nlinarith⟩

open scoped Classical in
theorem cover (P : Piece n) (S₀ : Finset (Fin n)) (hI : Indep P S₀) (E d : ℕ) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ (mz : ℕ) (Q : IndexSubsets mz → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ),
      (∀ J' α s, (Q J' α).degreeOf s ≤ E) → (∀ J' : IndexSubsets mz, ∃ α ∈ MonomialExponentsOn J'.1 d, Q J' α ≠ 0) →
      ∀ (Sg : Finset ℂ) (T r η : ℝ), (Sg : Set ℂ) ⊆ R → 2 ≤ T → 0 < r → r ≤ 1 / 4 → 0 < η →
      η ≤ 1 / 4 → ((∀ s ∈ S₀, P.e s = 0) ∨ ∀ u ∈ Sg, u.im ≤ T) →
      ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ Cc * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 ∧
        (∀ u ∈ Sg, ∃ j, u ∈ W j) ∧
        ∀ j, Class (cQ P d Q) r η (W j ∩ Sg) ∨ ((Sg.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
  obtain ⟨C0, hC0⟩ := ZilberPinkModularCurves.A.discCover_holds (ExponentVectorCount S₀ E) (gF P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (differentiableOn_gF P S₀ E)
  obtain ⟨C1, hC1⟩ := ZilberPinkModularCurves.A.halfStripCover_holds (ExponentVectorCount S₀ E) (n * E) (gF P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (differentiableOn_gF P S₀ E)
  refine ⟨max C0 0 + max C1 0, by positivity, ?_⟩
  intro mz Q hdeg hne Sg T r η hSg hT hr hr' hη hη' hcase
  have hp := card_indexSubsets_le_two_pow mz
  have hm : ∀ J' : IndexSubsets mz, Fintype.card (MonomialType J'.1 d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card :=
    fun J' => card_monomialType_le J'.1 d
  obtain ⟨hL0, hL⟩ := log_facts T η hT hη hη'
  have hA : 0 ≤ r⁻¹ ^ 2 := by positivity
  have hM0 : C0 ≤ max C0 0 := le_max_left _ _
  have hM1 : C1 ≤ max C1 0 := le_max_left _ _
  have hM0' : 0 ≤ max C0 0 := le_max_right _ _
  have hM1' : 0 ≤ max C1 0 := le_max_right _ _
  have hL2 : 0 ≤ Real.log (T / η) ^ 2 := by positivity
  rcases hcase with h0 | hlow
  ·
    let ct : (J' : IndexSubsets mz) → ℂ → MonomialType J'.1 d → ℂ :=
      fun J' q α => MvPolynomial.eval (fun s : S₀ => P.φ s q) (Q J' α.1)
    have hct : ∀ J' u, cQ P d Q J' u = ct J' (ee u) := by
      intro J' u
      funext α
      have hf : (fun s : S₀ => P.β u s) = (fun s : S₀ => P.φ s (ee u)) := by
        funext s
        simp [Piece.β, h0 s.1 s.2]
      simp only [cQ, ct, hf]
    choose w hw using fun (J' : IndexSubsets mz) (α : MonomialType J'.1 d) => expand_q P S₀ E (Q J' α.1) (hdeg J' α.1)
    have hnz : ∀ J' : IndexSubsets mz, ∃ α, ∃ q ∈ ball (0 : ℂ) 1, ct J' q α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := hne J'
      obtain ⟨u, hu, hv⟩ := ne_of_indep P S₀ hI _ hQ
      refine ⟨⟨α, hα⟩, ee u, qParamOne_mem_unit_ball hu, ?_⟩
      have := congrFun (hct J' u) ⟨α, hα⟩
      rw [← this]
      exact hv
    obtain ⟨m, W, hmN, hcov, hW⟩ := hC0 (IndexSubsets mz) (fun J' => MonomialType J'.1 d) ct w r η hp hm
      (fun J' α q _ => hw J' α q) hnz hr hr' hη hη'
    refine ⟨m, fun j => ee ⁻¹' W j, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C0 * r⁻¹ ^ 2 * Real.log (1 / η) := hmN
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (1 / η) := by gcongr
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (qParamOne_mem_closedBall_quarter (hSg hu)))
      exact ⟨j, hj⟩
    · intro j
      rcases hW j with hc | hs
      · left
        obtain ⟨t, ch, h1, h2, h3, h4, h5⟩ := hc
        refine ⟨t ∘ ee, ch, fun u hu => h1 _ hu.1, h2, h3, h4, fun u hu a => ?_⟩
        obtain ⟨l, hl⟩ := h5 _ hu.1 a
        refine ⟨l, ?_⟩
        rw [hct a u]
        exact hl
      · right
        have : (Sg.filter (fun u => u ∈ ee ⁻¹' W j)).card ≤ 3 := by
          apply fibre3
          · intro u hu
            exact hSg (Finset.mem_filter.1 hu).1
          · intro u hu v hv
            exact hs (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2
        exact_mod_cast this
  ·
    choose w hw using fun (J' : IndexSubsets mz) (α : MonomialType J'.1 d) => expand_u P S₀ E (Q J' α.1) (hdeg J' α.1)
    have hnz : ∀ J' : IndexSubsets mz, ∃ α, ∃ u ∈ UpperHalfPlaneSet₅, cQ P d Q J' u α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := hne J'
      obtain ⟨u, hu, hv⟩ := ne_of_indep P S₀ hI _ hQ
      exact ⟨⟨α, hα⟩, u, hu, hv⟩
    obtain ⟨m, W, hmN, hcov, hW⟩ := hC1 (IndexSubsets mz) (fun J' => MonomialType J'.1 d) (cQ P d Q) w r η T hp hm
      (fun J' α u _ => hw J' α u) hnz hr hr' hη hη' hT
    refine ⟨m, W, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C1 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := hmN
        _ ≤ max C1 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      exact Set.mem_iUnion.1 (hcov ⟨hSg hu, hlow u hu⟩)
    · intro j
      rcases hW j with hc | hs
      · left
        exact ZilberPinkModularCurves.A.Class_mono_holds (IndexSubsets mz) _ (cQ P d Q) r r η η (W j) (W j ∩ Sg) le_rfl le_rfl
          Set.inter_subset_left hc
      · right
        have : (Sg.filter (fun u => u ∈ W j)).card ≤ 1 :=
          Finset.card_le_one.2 (fun a ha b hb =>
            hs (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
        have h' : ((Sg.filter (fun u => u ∈ W j)).card : ℝ) ≤ 1 := by exact_mod_cast this
        linarith

end

end ZilberPinkModularCurves.H.RelationClassCover
