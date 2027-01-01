import Ising.Shared.Analyticity.Polymers.PolymerSmall

/-!
# Low-temperature germ of the magnetization, part 4: flipping the signs of activities

For an abstract polymer model, changing the sign of the activity of one polymer `γ` changes the
partition function by `-2 w(γ) Ξ(R \ N[γ])` (`magGerm_flip`). Under Dobrushin's condition the
partition function of `R \ N[γ]` is at most `e^{|N[γ]|}` times that of `R`, so one flip costs a
factor at most `1 + 2 ‖w γ‖ e^{|N[γ]|}` (`magGerm_flip_norm_le`), and flipping a finite set `P`
of polymers costs at most `exp (Σ_{γ ∈ P} 2 ‖w γ‖ e^{|N[γ]|})` (`magGerm_flip_finset_le`).
Dobrushin's condition is not affected by the flips (`magGerm_crit_congr`).
-/

namespace Ising3D

/-- **Flip identity.** Changing the sign of the activity of a non-empty polymer `γ ⊆ R` changes
the partition function of `R` by `-2 w(γ)` times the partition function of the sites of `R`
which are neither in `γ` nor adjacent to it. -/
theorem magGerm_flip {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    {R γ : Finset V} (hγ : γ ⊆ R) (hne : γ.Nonempty) :
    ottPolymer_Xi G (Function.update w γ (-w γ)) R =
      ottPolymer_Xi G w R - 2 * w γ * ottPolymer_Xi G w (ottPolymer_far G R γ) := by
  classical
  obtain ⟨x, hx⟩ := hne
  set v := Function.update w γ (-w γ) with hv
  have hfar : ottPolymer_Xi G v (ottPolymer_far G R γ) =
      ottPolymer_Xi G w (ottPolymer_far G R γ) := by
    unfold ottPolymer_Xi
    refine Finset.sum_congr rfl fun F hF ↦ Finset.prod_congr rfl fun γ' hγ' ↦ ?_
    have hsub := ((ottPolymer_mem_fam.1 hF).1 γ' hγ').1
    have hne' : γ' ≠ γ := by
      rintro rfl
      exact ((ottPolymer_mem_far.1 (hsub hx)).2 x hx).1 rfl
    rw [hv, Function.update_of_ne hne']
  have hsplit : ∀ u : Finset V → ℂ, ottPolymer_Xi G u R =
      ∑ F ∈ (ottPolymer_fam G R).filter (fun F ↦ γ ∉ F), ∏ γ' ∈ F, u γ' +
        u γ * ottPolymer_Xi G u (ottPolymer_far G R γ) := by
    intro u
    rw [← ottPolymer_sum_fam_through G u hγ hx, add_comm, ottPolymer_Xi]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hout : ∑ F ∈ (ottPolymer_fam G R).filter (fun F ↦ γ ∉ F), ∏ γ' ∈ F, v γ' =
      ∑ F ∈ (ottPolymer_fam G R).filter (fun F ↦ γ ∉ F), ∏ γ' ∈ F, w γ' := by
    refine Finset.sum_congr rfl fun F hF ↦ Finset.prod_congr rfl fun γ' hγ' ↦ ?_
    have hne' : γ' ≠ γ := fun h ↦ (Finset.mem_filter.1 hF).2 (h ▸ hγ')
    rw [hv, Function.update_of_ne hne']
  rw [hsplit v, hsplit w, hout, hfar, hv, Function.update_self]
  ring

/-- The sites of `R` neither in `γ` nor adjacent to it are the sites of `R` outside the closed
neighbourhood of `γ`. -/
theorem magGerm_far_eq_sdiff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (R γ : Finset V) :
    ottPolymer_far G R γ = R \ ottPolymer_nbhd G R γ := by
  classical
  ext y
  simp only [ottPolymer_mem_far, Finset.mem_sdiff, ottPolymer_mem_nbhd]
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, fun ⟨_, u, hu, h'⟩ ↦ ?_⟩
    rcases h' with h' | h'
    · exact (h u hu).1 h'
    · exact (h u hu).2 h'
  · rintro ⟨hy, h⟩
    exact ⟨hy, fun u hu ↦ ⟨fun e ↦ h ⟨hy, u, hu, Or.inl e⟩, fun e ↦ h ⟨hy, u, hu, Or.inr e⟩⟩⟩

/-- **One flip under Dobrushin's condition** (with `α = 1`): changing the sign of the activity
of a non-empty polymer `γ ⊆ Λ` multiplies `‖Ξ(Λ)‖` by at most `1 + 2 ‖w γ‖ e^{|N[γ]|}`. -/
theorem magGerm_flip_norm_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (w : Finset V → ℂ) {Λ : Finset V} (hcrit : ottPolymer_crit G w Λ 1) {γ : Finset V}
    (hγ : γ ⊆ Λ) (hne : γ.Nonempty) :
    ‖ottPolymer_Xi G (Function.update w γ (-w γ)) Λ‖ ≤
      (1 + 2 * ‖w γ‖ * Real.exp ((ottPolymer_nbhd G Λ γ).card)) * ‖ottPolymer_Xi G w Λ‖ := by
  have H : ∀ S ⊆ Λ, ∀ y ∈ S, ‖ottPolymer_Xi G w (S.erase y)‖ ≤
      Real.exp 1 * ‖ottPolymer_Xi G w S‖ := fun S hS y hy ↦
    ottPolymer_norm_le_exp_mul ((ottPolymer_dobrushin G w one_pos hcrit S hS).2 y hy)
  have hfar := ottPolymer_norm_sdiff_le (ottPolymer_Xi G w) zero_le_one H (ottPolymer_nbhd G Λ γ)
  rw [one_mul, ← magGerm_far_eq_sdiff] at hfar
  rw [magGerm_flip G w hγ hne]
  calc ‖ottPolymer_Xi G w Λ - 2 * w γ * ottPolymer_Xi G w (ottPolymer_far G Λ γ)‖
      ≤ ‖ottPolymer_Xi G w Λ‖ + 2 * ‖w γ‖ * ‖ottPolymer_Xi G w (ottPolymer_far G Λ γ)‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
    _ ≤ ‖ottPolymer_Xi G w Λ‖ + 2 * ‖w γ‖ *
          (Real.exp ((ottPolymer_nbhd G Λ γ).card) * ‖ottPolymer_Xi G w Λ‖) := by
        gcongr
    _ = _ := by ring

/-- Dobrushin's condition only depends on the norms of the activities. -/
theorem magGerm_crit_congr {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {w w' : Finset V → ℂ} {Λ : Finset V} (h : ∀ γ, ‖w' γ‖ = ‖w γ‖)
    (hcrit : ottPolymer_crit G w Λ 1) : ottPolymer_crit G w' Λ 1 := by
  intro x hx
  simp only [h]
  exact hcrit x hx

/-- **Flip telescoping.** Under Dobrushin's condition (with `α = 1`), changing the signs of the
activities of a finite set `P` of non-empty polymers of `Λ` multiplies `‖Ξ(Λ)‖` by at most
`exp (Σ_{γ ∈ P} 2 ‖w γ‖ e^{|N[γ]|})`. -/
theorem magGerm_flip_finset_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (w : Finset V → ℂ) {Λ : Finset V} (hcrit : ottPolymer_crit G w Λ 1)
    (P : Finset (Finset V)) (hP : ∀ γ ∈ P, γ ⊆ Λ ∧ γ.Nonempty) :
    ‖ottPolymer_Xi G (fun γ ↦ if γ ∈ P then -w γ else w γ) Λ‖ ≤
      Real.exp (∑ γ ∈ P, 2 * ‖w γ‖ * Real.exp ((ottPolymer_nbhd G Λ γ).card)) *
        ‖ottPolymer_Xi G w Λ‖ := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert γ Q hγQ ih =>
    have hQ : ∀ γ' ∈ Q, γ' ⊆ Λ ∧ γ'.Nonempty := fun γ' h ↦ hP γ' (Finset.mem_insert_of_mem h)
    set wQ : Finset V → ℂ := fun γ' ↦ if γ' ∈ Q then -w γ' else w γ' with hwQ
    have hnorm : ∀ γ', ‖wQ γ'‖ = ‖w γ'‖ := fun γ' ↦ by
      simp only [hwQ]; split_ifs <;> simp
    have hcritQ := magGerm_crit_congr G hnorm hcrit
    have hfun : (fun γ' ↦ if γ' ∈ insert γ Q then -w γ' else w γ') =
        Function.update wQ γ (-wQ γ) := by
      funext γ'
      by_cases h : γ' = γ
      · subst h; simp [hwQ, hγQ]
      · simp [hwQ, h]
    rw [hfun, Finset.sum_insert hγQ, Real.exp_add]
    have h1 := magGerm_flip_norm_le G wQ hcritQ (hP γ (Finset.mem_insert_self γ Q)).1
      (hP γ (Finset.mem_insert_self γ Q)).2
    rw [hnorm γ] at h1
    have h2 := ih hQ
    have hle : 1 + 2 * ‖w γ‖ * Real.exp ((ottPolymer_nbhd G Λ γ).card) ≤
        Real.exp (2 * ‖w γ‖ * Real.exp ((ottPolymer_nbhd G Λ γ).card)) := by
      have := Real.add_one_le_exp (2 * ‖w γ‖ * Real.exp ((ottPolymer_nbhd G Λ γ).card))
      linarith
    calc ‖ottPolymer_Xi G (Function.update wQ γ (-wQ γ)) Λ‖
        ≤ (1 + 2 * ‖w γ‖ * Real.exp ((ottPolymer_nbhd G Λ γ).card)) *
            ‖ottPolymer_Xi G wQ Λ‖ := h1
      _ ≤ Real.exp (2 * ‖w γ‖ * Real.exp ((ottPolymer_nbhd G Λ γ).card)) *
            (Real.exp (∑ γ' ∈ Q, 2 * ‖w γ'‖ * Real.exp ((ottPolymer_nbhd G Λ γ').card)) *
              ‖ottPolymer_Xi G w Λ‖) := by
          gcongr
      _ = _ := by ring

end Ising3D
