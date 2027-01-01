import Ising.Shared.Pressure.Selection.Geometry

/-!
# The finite structural selector, stage F2: the structure of feasible witnesses

A feasible witness is its collar law times the fixed-collar Gibbs law: by the balance equations,
`P(S)/w(S)` with `w(S) = exp(K H_R(S))` (`fss_ham`) is unchanged by the flip of an interior site
(`fss_gibbs_flip`), hence depends only on the collar part `S \ Λ_R` of the configuration
(`fss_feasible_gibbs`, by induction on the interior part `S ∩ Λ_R`).
-/

open Filter Topology MeasureTheory

namespace Ising3D

/-- Flip form of the balance equations: `P(S^x) w(S) = P(S) w(S^x)` for an interior site `x`,
with `w = exp(K H_R)`. -/
theorem fss_gibbs_flip {R : ℕ} {K : ℝ} {P : Finset Site → ℝ} (hP : P ∈ fss_feasible R K)
    {x : Site} (hx : x ∈ cube (R - 1)) {S : Finset Site} (hS : S ∈ (fss_omega R).powerset) :
    P (symmDiff S {x}) * Real.exp (K * fss_ham R S) =
      P S * Real.exp (K * fss_ham R (symmDiff S {x})) := by
  obtain ⟨-, -, -, hbal, -⟩ := hP
  have e : K * fss_ham R (symmDiff S {x}) = K * fss_ham R S +
      -2 * K * spin S x * ∑ d : Fin 3, (spin S (x + unitVec d) + spin S (x - unitVec d)) := by
    rw [fss_ham_flip hx]
    ring
  rw [hbal x hx S hS, e, Real.exp_add]
  ring

set_option linter.unusedVariables false in
/-- **Structure of witnesses.** On a feasible witness, `P(S)/w(S)` depends only on the collar
part of `S`: `P(S) w(S \ Λ_R) = P(S \ Λ_R) w(S)` with `w = exp(K Σ_{E_R} σσ)`; hence the
interior law given the collar is the fixed-collar Gibbs law. -/
theorem fss_feasible_gibbs {R : ℕ} (hR : 1 ≤ R) {K : ℝ} {P : Finset Site → ℝ}
    (hP : P ∈ fss_feasible R K) (S : Finset Site) (hS : S ∈ (fss_omega R).powerset) :
    P S * Real.exp (K * ∑ b ∈ fss_bonds R, bondSpin b (S \ cube (R - 1))) =
      P (S \ cube (R - 1)) * Real.exp (K * ∑ b ∈ fss_bonds R, bondSpin b S) := by
  have key : ∀ T : Finset Site, T ⊆ cube (R - 1) → ∀ S ∈ (fss_omega R).powerset,
      S ∩ cube (R - 1) = T →
        P S * Real.exp (K * fss_ham R (S \ cube (R - 1))) =
          P (S \ cube (R - 1)) * Real.exp (K * fss_ham R S) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ S _ hT
      have : S \ cube (R - 1) = S := by
        rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
        exact hT
      rw [this]
    | insert x T hxT ih =>
      intro hsub S hS hST
      have hxΛ : x ∈ cube (R - 1) := hsub (Finset.mem_insert_self x T)
      have hxS : x ∈ S := (Finset.mem_inter.1 (hST ▸ Finset.mem_insert_self x T)).1
      have hS'Ω : S.erase x ∈ (fss_omega R).powerset :=
        Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans (Finset.mem_powerset.1 hS))
      have hS'T : S.erase x ∩ cube (R - 1) = T := by
        rw [Finset.erase_inter, hST, Finset.erase_insert hxT]
      have hsd : S.erase x \ cube (R - 1) = S \ cube (R - 1) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · exact fun h ↦ ⟨h.1.2, h.2⟩
        · exact fun h ↦ ⟨⟨fun hyx ↦ h.2 (hyx ▸ hxΛ), h.1⟩, h.2⟩
      have hflip : symmDiff (S.erase x) {x} = S := by
        ext y
        simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
        by_cases hyx : y = x
        · simp [hyx, hxS]
        · simp [hyx]
      have h1 := ih (fun y hy ↦ hsub (Finset.mem_insert_of_mem hy)) (S.erase x) hS'Ω hS'T
      have h2 := fss_gibbs_flip hP hxΛ hS'Ω
      rw [hflip] at h2
      rw [hsd] at h1
      have hpos := Real.exp_pos (K * fss_ham R (S.erase x))
      apply mul_right_cancel₀ hpos.ne'
      linear_combination Real.exp (K * fss_ham R (S \ cube (R - 1))) * h2 +
        Real.exp (K * fss_ham R S) * h1
  exact key (S ∩ cube (R - 1)) Finset.inter_subset_right S hS rfl

end Ising3D
