import Ising.Shared.LowTemperature.PolymerExpansion.Gas
import Ising.Shared.Analyticity.Polymers.PolymerLog

/-!
# The Kotecký-Preiss criterion for finite hard-core gases: zero-freeness and the logarithm bound

Audit entry KP (l.1246-1255 of `manuscript/ising_obstructions_combined.tex`): the hard-core
specialisation of the cluster-expansion theorem cited there (Ueltschi, Theorem 1), for a finite
set `Λ` of polymers with a symmetric, reflexive incompatibility relation and complex activities
`w`. If sizes `a(γ)` obey the criterion `lt:eq:kp`

`Σ_{γ' ≁ γ} |w(γ')| e^{a(γ')} ≤ a(γ)`   (the sum over the `γ' ∈ Λ` incompatible with `γ`, `γ`
itself included; the criterion forces `a(γ) ≥ 0`),

then the partition function `Ξ(Λ)` does not vanish and has a logarithm `g`, `exp g = Ξ(Λ)`,
with the bound `lt:eq:logbound`: `|g| ≤ Σ_{γ ∈ Λ} |w(γ)| e^{a(γ)}` (`combQL_kp_logbound`).

Proof (no cluster expansion): by induction on the polymer set, for every `M ⊆ Λ` and `γ ∈ M`,
`|Ξ(M) - Ξ(M ∖ γ)| ≤ (1 - e^{-x_γ}) |Ξ(M ∖ γ)|` with `x_γ = |w(γ)| e^{a(γ)}`
(`combQL_kp_induction`). Indeed `Ξ(M) - Ξ(M ∖ γ) = w(γ) Ξ(M ∖ N(γ))` by the polymer recursion,
removing the polymers of `N(γ) ∖ γ` one at a time costs at most `exp(Σ_{γ' ∈ N(γ) ∖ γ} x_γ')
≤ e^{a(γ) - x_γ}` by the induction hypothesis and the criterion, and
`x e^{-x} ≤ 1 - e^{-x}`. The logarithm is the telescoped sum of the principal logarithms of the
ratios `Ξ(M ∪ γ)/Ξ(M)`, each bounded by `x_γ`.

The absolute convergence of the connected-graph expansion and its pinned bound are stated in
`CombQLKPCluster.lean`.
-/

set_option autoImplicit false

namespace Ising3D

variable {P : Type*}

/-- Removing a set `T` of polymers from `R` changes `‖Z R‖` by at most a factor
`exp (Σ_{y ∈ T} x y)`, provided removing the polymer `y` from any subset of `R` costs at most a
factor `e^{x y}`. -/
theorem combQL_norm_sdiff_le [DecidableEq P] (Z : Finset P → ℂ) (x : P → ℝ) (hx : ∀ y, 0 ≤ x y)
    {R : Finset P} (H : ∀ S ⊆ R, ∀ y ∈ S, ‖Z (S.erase y)‖ ≤ Real.exp (x y) * ‖Z S‖)
    (T : Finset P) : ‖Z (R \ T)‖ ≤ Real.exp (∑ y ∈ T, x y) * ‖Z R‖ := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert y T hy ih =>
    rw [Finset.sum_insert hy, Real.exp_add, Finset.sdiff_insert]
    by_cases hyR : y ∈ R \ T
    · calc ‖Z ((R \ T).erase y)‖ ≤ Real.exp (x y) * ‖Z (R \ T)‖ := H _ Finset.sdiff_subset y hyR
        _ ≤ Real.exp (x y) * (Real.exp (∑ y ∈ T, x y) * ‖Z R‖) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp (x y) * Real.exp (∑ y ∈ T, x y) * ‖Z R‖ := by ring
    · rw [Finset.erase_eq_of_notMem hyR]
      have h1 : 1 ≤ Real.exp (x y) := Real.one_le_exp (hx y)
      have h2 : 0 ≤ Real.exp (∑ y ∈ T, x y) * ‖Z R‖ :=
        mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      calc ‖Z (R \ T)‖ ≤ 1 * (Real.exp (∑ y ∈ T, x y) * ‖Z R‖) := by
            rw [one_mul]
            exact ih
        _ ≤ Real.exp (x y) * (Real.exp (∑ y ∈ T, x y) * ‖Z R‖) :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = Real.exp (x y) * Real.exp (∑ y ∈ T, x y) * ‖Z R‖ := by ring

/-- `x e^{-x} ≤ 1 - e^{-x}` for every real `x`. -/
theorem combQL_mul_exp_neg_le (x : ℝ) : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith [Real.exp_pos (-x)]

open Classical in
/-- **Kotecký-Preiss criterion, inductive form.** Under the criterion `lt:eq:kp` on `Λ`, for
every `M ⊆ Λ` the partition function `Ξ(M)` does not vanish, and removing a polymer `γ` changes
it by a relative amount at most `1 - e^{-x_γ}`, `x_γ = |w(γ)| e^{a(γ)}`. -/
theorem combQL_kp_induction {inc : P → P → Prop} (w : P → ℂ) (a : P → ℝ) (Λ : Finset P)
    (hs : ∀ γ ∈ Λ, ∀ γ' ∈ Λ, inc γ γ' → inc γ' γ) (hr : ∀ γ ∈ Λ, inc γ γ)
    (hkp : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (fun γ' ↦ inc γ γ'), ‖w γ'‖ * Real.exp (a γ') ≤ a γ)
    (M : Finset P) :
    M ⊆ Λ → combQL_gasXi inc w M ≠ 0 ∧ ∀ γ ∈ M,
      ‖combQL_gasXi inc w M - combQL_gasXi inc w (M.erase γ)‖ ≤
        (1 - Real.exp (-(‖w γ‖ * Real.exp (a γ)))) * ‖combQL_gasXi inc w (M.erase γ)‖ := by
  induction M using Finset.strongInduction with
  | H M ih =>
    intro hMΛ
    have hx0 : ∀ y, 0 ≤ ‖w y‖ * Real.exp (a y) := fun y ↦
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    have hdiff : ∀ γ ∈ M, ‖combQL_gasXi inc w M - combQL_gasXi inc w (M.erase γ)‖ ≤
        (1 - Real.exp (-(‖w γ‖ * Real.exp (a γ)))) * ‖combQL_gasXi inc w (M.erase γ)‖ := by
      intro γ hγ
      have hsub : M.erase γ ⊂ M := Finset.erase_ssubset hγ
      have hrem := combQL_norm_sdiff_le (combQL_gasXi inc w)
        (fun y ↦ ‖w y‖ * Real.exp (a y)) hx0 (R := M.erase γ)
        (fun S hS y hy ↦ ottPolymer_norm_le_exp_mul
          ((ih S (hS.trans_ssubset hsub) ((hS.trans hsub.subset).trans hMΛ)).2 y hy))
        ((M.erase γ).filter fun γ' ↦ inc γ γ')
      have hfar : M.filter (fun γ' ↦ ¬inc γ γ') =
          M.erase γ \ (M.erase γ).filter fun γ' ↦ inc γ γ' := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨hyM, hy⟩
          exact ⟨⟨fun h ↦ hy (h ▸ hr γ (hMΛ hγ)), hyM⟩, fun h ↦ hy h.2⟩
        · rintro ⟨⟨hyγ, hyM⟩, hy⟩
          exact ⟨hyM, fun h ↦ hy ⟨⟨hyγ, hyM⟩, h⟩⟩
      have hsum : ∑ y ∈ (M.erase γ).filter (fun γ' ↦ inc γ γ'), ‖w y‖ * Real.exp (a y) ≤
          a γ - ‖w γ‖ * Real.exp (a γ) := by
        have hsubset : insert γ ((M.erase γ).filter fun γ' ↦ inc γ γ') ⊆
            Λ.filter fun γ' ↦ inc γ γ' := by
          intro y hy
          rcases Finset.mem_insert.1 hy with h | hy
          · rw [h]
            exact Finset.mem_filter.2 ⟨hMΛ hγ, hr γ (hMΛ hγ)⟩
          · obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
            exact Finset.mem_filter.2 ⟨hMΛ (Finset.mem_of_mem_erase hy1), hy2⟩
        have hnot : γ ∉ (M.erase γ).filter fun γ' ↦ inc γ γ' := fun h ↦
          (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl
        have h := Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (f := fun y ↦ ‖w y‖ * Real.exp (a y)) fun y _ _ ↦ hx0 y
        rw [Finset.sum_insert hnot] at h
        have := hkp γ (hMΛ hγ)
        linarith
      have hkey : ‖w γ‖ * Real.exp (a γ - ‖w γ‖ * Real.exp (a γ)) ≤
          1 - Real.exp (-(‖w γ‖ * Real.exp (a γ))) := by
        have h := combQL_mul_exp_neg_le (‖w γ‖ * Real.exp (a γ))
        rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
        exact h
      rw [combQL_gasXi_erase_add w hγ (fun γ' hγ' h ↦ hs γ' (hMΛ hγ') γ (hMΛ hγ) h)
        (hr γ (hMΛ hγ)), add_sub_cancel_left, norm_mul, hfar]
      calc ‖w γ‖ * ‖combQL_gasXi inc w (M.erase γ \ (M.erase γ).filter fun γ' ↦ inc γ γ')‖
          ≤ ‖w γ‖ * (Real.exp (∑ y ∈ (M.erase γ).filter (fun γ' ↦ inc γ γ'),
              ‖w y‖ * Real.exp (a y)) * ‖combQL_gasXi inc w (M.erase γ)‖) :=
            mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
        _ ≤ ‖w γ‖ * (Real.exp (a γ - ‖w γ‖ * Real.exp (a γ)) *
              ‖combQL_gasXi inc w (M.erase γ)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hsum)
              (norm_nonneg _)) (norm_nonneg _)
        _ = ‖w γ‖ * Real.exp (a γ - ‖w γ‖ * Real.exp (a γ)) *
              ‖combQL_gasXi inc w (M.erase γ)‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hkey (norm_nonneg _)
    refine ⟨?_, hdiff⟩
    rcases M.eq_empty_or_nonempty with rfl | ⟨γ, hγ⟩
    · simp [combQL_gasXi_empty]
    · intro h0
      have hsub : M.erase γ ⊂ M := Finset.erase_ssubset hγ
      have hne := (ih _ hsub (hsub.subset.trans hMΛ)).1
      have h := ottPolymer_norm_le_exp_mul (hdiff γ hγ)
      rw [h0, norm_zero, mul_zero] at h
      exact hne (norm_le_zero_iff.1 h)

open Classical in
/-- **Kotecký-Preiss criterion: zero-freeness and the logarithm bound `lt:eq:logbound`.** If
`Σ_{γ' ≁ γ} |w(γ')| e^{a(γ')} ≤ a(γ)` for every polymer `γ` of the finite set `Λ`, then
`Ξ(Λ) ≠ 0` and `Ξ(Λ) = exp g` with `|g| ≤ Σ_{γ ∈ Λ} |w(γ)| e^{a(γ)}`. -/
theorem combQL_kp_logbound {inc : P → P → Prop} (w : P → ℂ) (a : P → ℝ) (Λ : Finset P)
    (hs : ∀ γ ∈ Λ, ∀ γ' ∈ Λ, inc γ γ' → inc γ' γ) (hr : ∀ γ ∈ Λ, inc γ γ)
    (hkp : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (fun γ' ↦ inc γ γ'), ‖w γ'‖ * Real.exp (a γ') ≤ a γ) :
    combQL_gasXi inc w Λ ≠ 0 ∧ ∃ g : ℂ, Complex.exp g = combQL_gasXi inc w Λ ∧
      ‖g‖ ≤ ∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ) := by
  have hind := combQL_kp_induction w a Λ hs hr hkp
  refine ⟨(hind Λ (Finset.Subset.refl _)).1, ?_⟩
  have key : ∀ M : Finset P, M ⊆ Λ → ∃ g : ℂ, Complex.exp g = combQL_gasXi inc w M ∧
      ‖g‖ ≤ ∑ γ ∈ M, ‖w γ‖ * Real.exp (a γ) := by
    intro M
    induction M using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, by simp [combQL_gasXi_empty], by simp⟩
    | insert γ M hγ ih =>
      intro hM
      obtain ⟨g, hg1, hg2⟩ := ih ((Finset.subset_insert γ M).trans hM)
      obtain ⟨hne, hd⟩ := hind (insert γ M) hM
      have hd' := hd γ (Finset.mem_insert_self γ M)
      rw [Finset.erase_insert hγ] at hd'
      have hM0 : combQL_gasXi inc w M ≠ 0 := (hind M ((Finset.subset_insert γ M).trans hM)).1
      have hζ : combQL_gasXi inc w (insert γ M) / combQL_gasXi inc w M ≠ 0 :=
        div_ne_zero hne hM0
      have hnorm : ‖combQL_gasXi inc w (insert γ M) / combQL_gasXi inc w M - 1‖ ≤
          1 - Real.exp (-(‖w γ‖ * Real.exp (a γ))) := by
        have hpos : 0 < ‖combQL_gasXi inc w M‖ := norm_pos_iff.2 hM0
        rw [div_sub_one hM0, norm_div, div_le_iff₀ hpos]
        exact hd'
      refine ⟨g + Complex.log (combQL_gasXi inc w (insert γ M) / combQL_gasXi inc w M), ?_, ?_⟩
      · rw [Complex.exp_add, Complex.exp_log hζ, hg1, mul_div_cancel₀ _ hM0]
      · rw [Finset.sum_insert hγ]
        calc _ ≤ ‖g‖ + ‖Complex.log (combQL_gasXi inc w (insert γ M) /
              combQL_gasXi inc w M)‖ := norm_add_le _ _
          _ ≤ ∑ γ ∈ M, ‖w γ‖ * Real.exp (a γ) + ‖w γ‖ * Real.exp (a γ) :=
              add_le_add hg2 (ottPolymer_norm_log_le hnorm)
          _ = _ := add_comm _ _
  exact key Λ (Finset.Subset.refl _)

end Ising3D
