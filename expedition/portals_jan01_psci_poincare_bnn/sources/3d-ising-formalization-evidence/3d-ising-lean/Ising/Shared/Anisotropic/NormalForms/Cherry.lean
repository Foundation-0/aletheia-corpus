import Ising.Shared.Anisotropic.Poles.CatAttach

/-!
# Chain sums and the removal of a cherry

A three-parameter generalisation of `chainSum_attach` (`CatAttach.lean`). A finite set `T`
with a marked element `e₃` is enlarged by two new elements `e₁ ≠ e₂` that meet `e₃` at a vertex
`v` of degree three whose two other neighbours are leaves `ℓ₁, ℓ₂` (a cherry). With vertex
weights `p = ω_v`, `x₁ = ω_{ℓ₁}`, `x₂ = ω_{ℓ₂}` and the weight `w F = ∏_{u ∈ ∂F} ω_u` of a
subset, adding `e_i` multiplies the weight by `x_i / p` if `e₃ ∈ F` and by `p x_i` otherwise,
and adding both multiplies it by `x₁ x₂`.

* `combA_depthSum_cherry`: the depth form of the identity (no resonance assumed);
* `combA_chainSum_cherry`: the chain form;
* `combA_chainSum_cherry_resonant`: if the full set is resonant, `w T · x₁ x₂ = 1`, then
  `chainSum (T ∪ {e₁, e₂}) = δ · chainSum_M T` with the cherry factor
  `δ = 2 (x₁ x₂ - p² x₁ x₂) / ((1 - p x₁)(1 - p x₂)(1 - x₁ x₂))` and the weight
  `w_M F = w F (x₁ x₂)^{[e₃ ∈ F]}` of the tree in which the cherry is contracted to the leaf `v`
  with vertex weight `p x₁ x₂`.

The case `x₁ = 1`, `p x₂ = q x`, `p x₁ = q` is `chainSum_attach` (spine transfer of the
caterpillar). As there, all statements are identities in a field, proved from the recursion
`depthSum w F = Σ_{F' ⊆ F} w F' * depthSum w F'`.
-/

open Finset

namespace Ising3D

section Cherry

variable {α K : Type*} [DecidableEq α] [Field K]

/-- The coefficient `κ = (1/(1 - p x₁) + 1/(1 - p x₂) - 1) / (1 - x₁ x₂)` of the cherry identity
in depth form. -/
noncomputable def combA_cherryKappa (p x₁ x₂ : K) : K :=
  (1 / (1 - p * x₁) + 1 / (1 - p * x₂) - 1) / (1 - x₁ * x₂)

/-- The cherry factor `δ = 2 (x₁ x₂ - p x₁ · p x₂) / ((1 - p x₁)(1 - p x₂)(1 - x₁ x₂))`. -/
noncomputable def combA_cherryFactor (p x₁ x₂ : K) : K :=
  2 * (x₁ * x₂ - p * x₁ * (p * x₂)) / ((1 - p * x₁) * (1 - p * x₂) * (1 - x₁ * x₂))

/-- The termwise identity behind `combA_depthSum_cherry`: the contribution of `F` to the
recursion of `c(· ∪ {e₁, e₂})` equals its contribution to the recursions of the four terms of
the right-hand side. For `e₃ ∈ F` this is an identity of rational functions; for `e₃ ∉ F` the
three depth sums are multiples of `c(F)` (`depthSum_insert_of_mul`). -/
theorem combA_cherry_term (w : Finset α → K) (hw0 : w ∅ = 1) {F : Finset α} (e₃ : α)
    {e₁ e₂ : α} (p x₁ x₂ : K) (hp : p ≠ 0) (he₁ : e₁ ∉ F) (he₂ : e₂ ∉ F)
    (hA : p * x₁ ≠ 1) (hB : p * x₂ ≠ 1) (hC : x₁ * x₂ ≠ 1)
    (hw₁ : ∀ F', F' ⊆ F → w (insert e₁ F') = w F' * if e₃ ∈ F' then x₁ / p else p * x₁)
    (hw₂ : ∀ F', F' ⊆ F → w (insert e₂ F') = w F' * if e₃ ∈ F' then x₂ / p else p * x₂)
    (hnd₁ : ∀ B, B ⊆ insert e₁ F → B ≠ ∅ → w B ≠ 1)
    (hnd₂ : ∀ B, B ⊆ insert e₂ F → B ≠ ∅ → w B ≠ 1) :
    w F * (x₁ * x₂ * (depthSum w (insert e₂ F) / (1 - p * x₁)
          + depthSum w (insert e₁ F) / (1 - p * x₂)
          - combA_cherryKappa p x₁ x₂ * depthSum w F
          + combA_cherryFactor p x₁ x₂ *
            depthSum (fun F' ↦ w F' * if e₃ ∈ F' then x₁ * x₂ else 1) F))
        + w (insert e₂ F) * depthSum w (insert e₂ F)
        + w (insert e₁ F) * depthSum w (insert e₁ F) =
      (w (insert e₂ F) * depthSum w (insert e₂ F) + w F * depthSum w F) / (1 - p * x₁)
        + (w (insert e₁ F) * depthSum w (insert e₁ F) + w F * depthSum w F) / (1 - p * x₂)
        - combA_cherryKappa p x₁ x₂ * (w F * depthSum w F)
        + combA_cherryFactor p x₁ x₂ *
          ((w F * if e₃ ∈ F then x₁ * x₂ else 1) *
            depthSum (fun F' ↦ w F' * if e₃ ∈ F' then x₁ * x₂ else 1) F)
        - w F * depthSum w F := by
  have h1A : (1 - p * x₁) ≠ 0 := sub_ne_zero.mpr (Ne.symm hA)
  have h1B : (1 - p * x₂) ≠ 0 := sub_ne_zero.mpr (Ne.symm hB)
  have h1C : (1 - x₁ * x₂) ≠ 0 := sub_ne_zero.mpr (Ne.symm hC)
  have h1A' : (1 - x₁ * p) ≠ 0 := by rwa [mul_comm]
  have h1B' : (1 - x₂ * p) ≠ 0 := by rwa [mul_comm]
  rw [hw₁ F Finset.Subset.rfl, hw₂ F Finset.Subset.rfl]
  by_cases he : e₃ ∈ F
  · simp only [he, ↓reduceIte]
    unfold combA_cherryKappa combA_cherryFactor
    field_simp
    ring
  · have he' : ∀ F', F' ⊆ F → e₃ ∉ F' := fun F' hF' hm ↦ he (hF' hm)
    have hN : depthSum w (insert e₂ F) = depthSum w F / (1 - p * x₂) := by
      refine depthSum_insert_of_mul w hw0 he₂ (p * x₂) (fun F' hF' ↦ ?_) hnd₂
      rw [hw₂ F' hF']
      simp only [he' F' hF', ↓reduceIte]
    have hL : depthSum w (insert e₁ F) = depthSum w F / (1 - p * x₁) := by
      refine depthSum_insert_of_mul w hw0 he₁ (p * x₁) (fun F' hF' ↦ ?_) hnd₁
      rw [hw₁ F' hF']
      simp only [he' F' hF', ↓reduceIte]
    have hM : depthSum (fun F' ↦ w F' * if e₃ ∈ F' then x₁ * x₂ else 1) F = depthSum w F := by
      refine depthSum_congr fun F' hF' _ ↦ ?_
      simp only [he' F' hF', ↓reduceIte, mul_one]
    rw [hN, hL, hM]
    simp only [he, ↓reduceIte]
    unfold combA_cherryKappa combA_cherryFactor
    field_simp
    ring

/-- **Removing a cherry, depth form.** Let `e₁ ≠ e₂` be two new elements outside `F` such that,
for every `F' ⊆ F`, the weight of `F'` is multiplied by `x_i / p` (if `e₃ ∈ F'`) or by `p x_i`
(if `e₃ ∉ F'`) when `e_i` is added, and by `x₁ x₂` when both are added. If no non-empty subset of
`F ∪ {e₁, e₂}` has weight `1`, then, with `c = depthSum w` and `c_M` the depth sum of
`w F' (x₁ x₂)^{[e₃ ∈ F']}`,
`c(F ∪ {e₁, e₂}) = c(F ∪ {e₂}) / (1 - p x₁) + c(F ∪ {e₁}) / (1 - p x₂) - κ c(F) + δ c_M(F)`. -/
theorem combA_depthSum_cherry (w : Finset α → K) (hw0 : w ∅ = 1) {F : Finset α} (e₃ : α)
    {e₁ e₂ : α} (p x₁ x₂ : K) (hp : p ≠ 0) (he₁ : e₁ ∉ F) (he₂ : e₂ ∉ F) (he₁₂ : e₁ ≠ e₂)
    (hw₁ : ∀ F', F' ⊆ F → w (insert e₁ F') = w F' * if e₃ ∈ F' then x₁ / p else p * x₁)
    (hw₂ : ∀ F', F' ⊆ F → w (insert e₂ F') = w F' * if e₃ ∈ F' then x₂ / p else p * x₂)
    (hw₁₂ : ∀ F', F' ⊆ F → w (insert e₁ (insert e₂ F')) = w F' * (x₁ * x₂))
    (hnd : ∀ B, B ⊆ insert e₁ (insert e₂ F) → B ≠ ∅ → w B ≠ 1) :
    depthSum w (insert e₁ (insert e₂ F)) =
      depthSum w (insert e₂ F) / (1 - p * x₁) + depthSum w (insert e₁ F) / (1 - p * x₂)
        - combA_cherryKappa p x₁ x₂ * depthSum w F
        + combA_cherryFactor p x₁ x₂ *
          depthSum (fun F' ↦ w F' * if e₃ ∈ F' then x₁ * x₂ else 1) F := by
  induction F using Finset.strongInduction with
  | H F ih =>
    set wM : Finset α → K := fun F' ↦ w F' * if e₃ ∈ F' then x₁ * x₂ else 1 with hwM
    have hsub₂ : ∀ F', F' ⊆ F → insert e₂ F' ⊆ insert e₁ (insert e₂ F) := fun F' hF' ↦
      (Finset.insert_subset_insert e₂ hF').trans (Finset.subset_insert e₁ _)
    have hsub₁ : ∀ F', F' ⊆ F → insert e₁ F' ⊆ insert e₁ (insert e₂ F) := fun F' hF' ↦
      Finset.insert_subset_insert e₁ (hF'.trans (Finset.subset_insert e₂ F))
    have hsub₁₂ : ∀ F', F' ⊆ F → insert e₁ (insert e₂ F') ⊆ insert e₁ (insert e₂ F) :=
      fun F' hF' ↦ Finset.insert_subset_insert e₁ (Finset.insert_subset_insert e₂ hF')
    have hsub₀ : ∀ F', F' ⊆ F → F' ⊆ insert e₁ (insert e₂ F) := fun F' hF' ↦
      hF'.trans ((Finset.subset_insert e₂ F).trans (Finset.subset_insert e₁ _))
    have hA : p * x₁ ≠ 1 := by
      have h1 := hnd _ (hsub₁ ∅ (Finset.empty_subset F)) (Finset.insert_nonempty e₁ ∅).ne_empty
      rw [hw₁ ∅ (Finset.empty_subset F)] at h1
      simpa [hw0] using h1
    have hB : p * x₂ ≠ 1 := by
      have h1 := hnd _ (hsub₂ ∅ (Finset.empty_subset F)) (Finset.insert_nonempty e₂ ∅).ne_empty
      rw [hw₂ ∅ (Finset.empty_subset F)] at h1
      simpa [hw0] using h1
    have hC : x₁ * x₂ ≠ 1 := by
      have h1 := hnd _ (hsub₁₂ ∅ (Finset.empty_subset F))
        (Finset.insert_nonempty e₁ _).ne_empty
      rw [hw₁₂ ∅ (Finset.empty_subset F)] at h1
      simpa [hw0] using h1
    have he₁' : e₁ ∉ insert e₂ F := by
      rw [Finset.mem_insert, not_or]
      exact ⟨he₁₂, he₁⟩
    have hwM0 : wM ∅ = 1 := by simp [hwM, hw0]
    have hwMnd : F ≠ ∅ → wM F ≠ 1 := by
      intro hne
      by_cases he₃F : e₃ ∈ F
      · simp only [hwM, he₃F, ↓reduceIte, ← hw₁₂ F subset_rfl]
        exact hnd _ subset_rfl (Finset.insert_nonempty e₁ _).ne_empty
      · simp only [hwM, he₃F, ↓reduceIte, mul_one]
        exact hnd _ (hsub₀ F subset_rfl) hne
    have hP := depthSum_eq_sum_powerset w hw0 (F := F)
      (fun hne ↦ hnd F (hsub₀ F subset_rfl) hne)
    have hM := depthSum_eq_sum_powerset wM hwM0 hwMnd
    have hN := depthSum_insert_eq_sum w hw0 he₂
      (fun B hB ↦ hnd B (hB.trans (hsub₂ F subset_rfl)))
    have hL := depthSum_insert_eq_sum w hw0 he₁
      (fun B hB ↦ hnd B (hB.trans (hsub₁ F subset_rfl)))
    have hQ := depthSum_insert_eq_sum w hw0 he₁' hnd
    rw [Finset.sum_powerset_insert he₂] at hQ
    obtain ⟨Rf, hRf⟩ : ∃ Rf : Finset α → K, ∀ F', Rf F' =
        depthSum w (insert e₂ F') / (1 - p * x₁) + depthSum w (insert e₁ F') / (1 - p * x₂)
          - combA_cherryKappa p x₁ x₂ * depthSum w F'
          + combA_cherryFactor p x₁ x₂ * depthSum wM F' := ⟨_, fun _ ↦ rfl⟩
    have hT : ∀ F' ∈ F.powerset,
        w F' * (x₁ * x₂ * Rf F')
          + w (insert e₂ F') * depthSum w (insert e₂ F')
          + w (insert e₁ F') * depthSum w (insert e₁ F') =
        (w (insert e₂ F') * depthSum w (insert e₂ F') + w F' * depthSum w F') / (1 - p * x₁)
          + (w (insert e₁ F') * depthSum w (insert e₁ F') + w F' * depthSum w F') /
            (1 - p * x₂)
          - combA_cherryKappa p x₁ x₂ * (w F' * depthSum w F')
          + combA_cherryFactor p x₁ x₂ * (wM F' * depthSum wM F')
          - w F' * depthSum w F' := by
      intro F' hF'
      rw [Finset.mem_powerset] at hF'
      rw [hRf F']
      exact combA_cherry_term w hw0 e₃ p x₁ x₂ hp (fun hm ↦ he₁ (hF' hm))
        (fun hm ↦ he₂ (hF' hm)) hA hB hC (fun F'' hF'' ↦ hw₁ F'' (hF''.trans hF'))
        (fun F'' hF'' ↦ hw₂ F'' (hF''.trans hF'))
        (fun B hB ↦ hnd B (hB.trans (hsub₁ F' hF'))) (fun B hB ↦ hnd B (hB.trans (hsub₂ F' hF')))
    have hS := Finset.sum_congr (rfl : F.powerset = F.powerset) hT
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, ← hP, ← hM] at hS
    have hSQ : ∑ F' ∈ F.powerset,
          w (insert e₁ (insert e₂ F')) * depthSum w (insert e₁ (insert e₂ F')) =
        ∑ F' ∈ F.powerset, w F' * (x₁ * x₂ * Rf F') - w F * (x₁ * x₂ * Rf F)
          + w F * (x₁ * x₂) * depthSum w (insert e₁ (insert e₂ F)) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset_self F),
        ← Finset.sum_erase_add F.powerset (fun F' ↦ w F' * (x₁ * x₂ * Rf F'))
          (Finset.mem_powerset_self F), hw₁₂ F subset_rfl]
      have hE : ∑ F' ∈ F.powerset.erase F,
            w (insert e₁ (insert e₂ F')) * depthSum w (insert e₁ (insert e₂ F')) =
          ∑ F' ∈ F.powerset.erase F, w F' * (x₁ * x₂ * Rf F') := by
        refine Finset.sum_congr rfl fun F' hF' ↦ ?_
        rw [Finset.mem_erase, Finset.mem_powerset] at hF'
        have hss : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hF'.2, hF'.1⟩
        rw [hw₁₂ F' hss.subset, ih F' hss (fun hm ↦ he₁ (hss.subset hm))
          (fun hm ↦ he₂ (hss.subset hm)) (fun F'' hF'' ↦ hw₁ F'' (hF''.trans hss.subset))
          (fun F'' hF'' ↦ hw₂ F'' (hF''.trans hss.subset))
          (fun F'' hF'' ↦ hw₁₂ F'' (hF''.trans hss.subset))
          (fun B hB ↦ hnd B (hB.trans (hsub₁₂ F' hss.subset))), ← hRf F']
        ring
      rw [hE]
      ring
    have htop : w F * (x₁ * x₂) ≠ 1 := by
      rw [← hw₁₂ F subset_rfl]
      exact hnd _ subset_rfl (Finset.insert_nonempty e₁ _).ne_empty
    have hne : (1 - w F * (x₁ * x₂)) ≠ 0 := sub_ne_zero.mpr (Ne.symm htop)
    rw [← hRf F]
    refine mul_left_cancel₀ hne ?_
    linear_combination hQ + hSQ + hS + hN - hRf F - hN / (1 - p * x₁) - hL / (1 - p * x₂)

/-- **Removing a cherry, chain form.** In the situation of `combA_depthSum_cherry` with
`e₃ ∈ T`, assume only that no non-empty *proper* subset of `T ∪ {e₁, e₂}` has weight `1`. Then
`chainSum (T ∪ {e₁, e₂}) = (1 - w T · x₁ x₂) (c(T ∪ {e₂}) / (1 - p x₁) + c(T ∪ {e₁}) / (1 - p x₂)
- κ c(T)) + δ · chainSum_M T`. -/
theorem combA_chainSum_cherry (w : Finset α → K) (hw0 : w ∅ = 1) {T : Finset α}
    {e₃ e₁ e₂ : α} (p x₁ x₂ : K) (hp : p ≠ 0) (he₃T : e₃ ∈ T) (he₁ : e₁ ∉ T) (he₂ : e₂ ∉ T)
    (he₁₂ : e₁ ≠ e₂)
    (hw₁ : ∀ F, F ⊆ T → w (insert e₁ F) = w F * if e₃ ∈ F then x₁ / p else p * x₁)
    (hw₂ : ∀ F, F ⊆ T → w (insert e₂ F) = w F * if e₃ ∈ F then x₂ / p else p * x₂)
    (hw₁₂ : ∀ F, F ⊆ T → w (insert e₁ (insert e₂ F)) = w F * (x₁ * x₂))
    (hnd : ∀ B, B ⊂ insert e₁ (insert e₂ T) → B ≠ ∅ → w B ≠ 1) :
    chainSum (chainGain w) (insert e₁ (insert e₂ T)) =
      (1 - w T * (x₁ * x₂)) *
          (depthSum w (insert e₂ T) / (1 - p * x₁) + depthSum w (insert e₁ T) / (1 - p * x₂)
            - combA_cherryKappa p x₁ x₂ * depthSum w T)
        + combA_cherryFactor p x₁ x₂ *
          chainSum (chainGain fun F ↦ w F * if e₃ ∈ F then x₁ * x₂ else 1) T := by
  set wM : Finset α → K := fun F ↦ w F * if e₃ ∈ F then x₁ * x₂ else 1 with hwM
  have hTne : T ≠ ∅ := Finset.ne_empty_of_mem he₃T
  have he₁' : e₁ ∉ insert e₂ T := by
    rw [Finset.mem_insert, not_or]
    exact ⟨he₁₂, he₁⟩
  have hss₂ : insert e₂ T ⊂ insert e₁ (insert e₂ T) := Finset.ssubset_insert he₁'
  have hss₁ : insert e₁ T ⊂ insert e₁ (insert e₂ T) := by
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.insert_subset_insert e₁ (Finset.subset_insert e₂ T), fun h ↦ ?_⟩
    have hmem : e₂ ∈ insert e₁ T := h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self e₂ T)
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · exact he₁₂ h1.symm
    · exact he₂ h1
  have hss0 : T ⊂ insert e₁ (insert e₂ T) := (Finset.ssubset_insert he₂).trans hss₂
  have hss₁₂ : ∀ F', F' ⊂ T → insert e₁ (insert e₂ F') ⊂ insert e₁ (insert e₂ T) := by
    intro F' hF'
    obtain ⟨a, haT, haF⟩ := Finset.exists_of_ssubset hF'
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.insert_subset_insert e₁ (Finset.insert_subset_insert e₂ hF'.subset), fun h ↦ ?_⟩
    have hmem : a ∈ insert e₁ (insert e₂ F') :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haT)
    simp only [Finset.mem_insert] at hmem
    rcases hmem with rfl | rfl | h1
    · exact he₁ haT
    · exact he₂ haT
    · exact haF h1
  have hA : p * x₁ ≠ 1 := by
    have h1 := hnd (insert e₁ ∅)
      ((Finset.insert_subset_insert e₁ (Finset.empty_subset T)).trans_ssubset hss₁)
      (Finset.insert_nonempty e₁ ∅).ne_empty
    rw [hw₁ ∅ (Finset.empty_subset T)] at h1
    simpa [hw0] using h1
  have hB : p * x₂ ≠ 1 := by
    have h1 := hnd (insert e₂ ∅)
      ((Finset.insert_subset_insert e₂ (Finset.empty_subset T)).trans_ssubset hss₂)
      (Finset.insert_nonempty e₂ ∅).ne_empty
    rw [hw₂ ∅ (Finset.empty_subset T)] at h1
    simpa [hw0] using h1
  have hC : x₁ * x₂ ≠ 1 := by
    have h1 := hnd _ (hss₁₂ ∅ (Finset.empty_ssubset.mpr (Finset.nonempty_of_ne_empty hTne)))
      (Finset.insert_nonempty e₁ _).ne_empty
    rw [hw₁₂ ∅ (Finset.empty_subset T)] at h1
    simpa [hw0] using h1
  have hwM0 : wM ∅ = 1 := by simp [hwM, hw0]
  have hwMT : wM T = w T * (x₁ * x₂) := by simp only [hwM, he₃T, ↓reduceIte]
  have hP := depthSum_eq_sum_powerset w hw0 (F := T) (fun hne ↦ hnd T hss0 hne)
  have hN := depthSum_insert_eq_sum w hw0 he₂ (fun B hB ↦ hnd B (hB.trans_ssubset hss₂))
  have hL := depthSum_insert_eq_sum w hw0 he₁ (fun B hB ↦ hnd B (hB.trans_ssubset hss₁))
  have hAM := chainSum_chainGain_eq_sum wM hwM0 hTne
  rw [Finset.ssubsets] at hAM
  have hMsum : ∑ F' ∈ T.powerset, wM F' * depthSum wM F' =
      chainSum (chainGain wM) T + wM T * depthSum wM T := by
    rw [hAM, Finset.sum_erase_add _ _ (Finset.mem_powerset_self T)]
  have hAch := chainSum_chainGain_eq_sum w hw0
    (Finset.insert_nonempty e₁ (insert e₂ T)).ne_empty
  rw [Finset.ssubsets, Finset.sum_erase_eq_sub (Finset.mem_powerset_self _),
    Finset.sum_powerset_insert he₁', Finset.sum_powerset_insert he₂,
    Finset.sum_powerset_insert he₂, ← hP] at hAch
  obtain ⟨Rf, hRf⟩ : ∃ Rf : Finset α → K, ∀ F', Rf F' =
      depthSum w (insert e₂ F') / (1 - p * x₁) + depthSum w (insert e₁ F') / (1 - p * x₂)
        - combA_cherryKappa p x₁ x₂ * depthSum w F'
        + combA_cherryFactor p x₁ x₂ * depthSum wM F' := ⟨_, fun _ ↦ rfl⟩
  have hT : ∀ F' ∈ T.powerset,
      w F' * (x₁ * x₂ * Rf F')
        + w (insert e₂ F') * depthSum w (insert e₂ F')
        + w (insert e₁ F') * depthSum w (insert e₁ F') =
      (w (insert e₂ F') * depthSum w (insert e₂ F') + w F' * depthSum w F') / (1 - p * x₁)
        + (w (insert e₁ F') * depthSum w (insert e₁ F') + w F' * depthSum w F') / (1 - p * x₂)
        - combA_cherryKappa p x₁ x₂ * (w F' * depthSum w F')
        + combA_cherryFactor p x₁ x₂ * (wM F' * depthSum wM F')
        - w F' * depthSum w F' := by
    intro F' hF'
    rw [Finset.mem_powerset] at hF'
    rw [hRf F']
    exact combA_cherry_term w hw0 e₃ p x₁ x₂ hp (fun hm ↦ he₁ (hF' hm)) (fun hm ↦ he₂ (hF' hm))
      hA hB hC (fun F'' hF'' ↦ hw₁ F'' (hF''.trans hF'))
      (fun F'' hF'' ↦ hw₂ F'' (hF''.trans hF'))
      (fun B hB ↦ hnd B ((hB.trans (Finset.insert_subset_insert e₁ hF')).trans_ssubset hss₁))
      (fun B hB ↦ hnd B ((hB.trans (Finset.insert_subset_insert e₂ hF')).trans_ssubset hss₂))
  have hS := Finset.sum_congr (rfl : T.powerset = T.powerset) hT
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, ← hP, hMsum] at hS
  have hSQ : ∑ F' ∈ T.powerset,
        w (insert e₁ (insert e₂ F')) * depthSum w (insert e₁ (insert e₂ F')) =
      ∑ F' ∈ T.powerset, w F' * (x₁ * x₂ * Rf F') - w T * (x₁ * x₂ * Rf T)
        + w (insert e₁ (insert e₂ T)) * depthSum w (insert e₁ (insert e₂ T)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset_self T),
      ← Finset.sum_erase_add T.powerset (fun F' ↦ w F' * (x₁ * x₂ * Rf F'))
        (Finset.mem_powerset_self T)]
    have hE : ∑ F' ∈ T.powerset.erase T,
          w (insert e₁ (insert e₂ F')) * depthSum w (insert e₁ (insert e₂ F')) =
        ∑ F' ∈ T.powerset.erase T, w F' * (x₁ * x₂ * Rf F') := by
      refine Finset.sum_congr rfl fun F' hF' ↦ ?_
      rw [Finset.mem_erase, Finset.mem_powerset] at hF'
      have hss : F' ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hF'.2, hF'.1⟩
      rw [hw₁₂ F' hss.subset, combA_depthSum_cherry w hw0 e₃ p x₁ x₂ hp
        (fun hm ↦ he₁ (hss.subset hm)) (fun hm ↦ he₂ (hss.subset hm)) he₁₂
        (fun F'' hF'' ↦ hw₁ F'' (hF''.trans hss.subset))
        (fun F'' hF'' ↦ hw₂ F'' (hF''.trans hss.subset))
        (fun F'' hF'' ↦ hw₁₂ F'' (hF''.trans hss.subset))
        (fun B hB ↦ hnd B (hB.trans_ssubset (hss₁₂ F' hss))), ← hRf F']
      ring
    rw [hE]
    ring
  linear_combination hAch + hSQ + hS - hN / (1 - p * x₁) - hL / (1 - p * x₂)
    + combA_cherryFactor p x₁ x₂ * depthSum wM T * hwMT - w T * (x₁ * x₂) * hRf T

/-- **Removing a cherry at a resonance.** In the situation of `combA_chainSum_cherry`, if the
full set is resonant, `w T · x₁ x₂ = 1`, the chain sum of `T ∪ {e₁, e₂}` is the cherry factor
`δ` times the chain sum of `T` for the weight `w F (x₁ x₂)^{[e₃ ∈ F]}`. -/
theorem combA_chainSum_cherry_resonant (w : Finset α → K) (hw0 : w ∅ = 1) {T : Finset α}
    {e₃ e₁ e₂ : α} (p x₁ x₂ : K) (hp : p ≠ 0) (he₃T : e₃ ∈ T) (he₁ : e₁ ∉ T) (he₂ : e₂ ∉ T)
    (he₁₂ : e₁ ≠ e₂)
    (hw₁ : ∀ F, F ⊆ T → w (insert e₁ F) = w F * if e₃ ∈ F then x₁ / p else p * x₁)
    (hw₂ : ∀ F, F ⊆ T → w (insert e₂ F) = w F * if e₃ ∈ F then x₂ / p else p * x₂)
    (hw₁₂ : ∀ F, F ⊆ T → w (insert e₁ (insert e₂ F)) = w F * (x₁ * x₂))
    (hnd : ∀ B, B ⊂ insert e₁ (insert e₂ T) → B ≠ ∅ → w B ≠ 1)
    (hres : w T * (x₁ * x₂) = 1) :
    chainSum (chainGain w) (insert e₁ (insert e₂ T)) =
      combA_cherryFactor p x₁ x₂ *
        chainSum (chainGain fun F ↦ w F * if e₃ ∈ F then x₁ * x₂ else 1) T := by
  rw [combA_chainSum_cherry w hw0 p x₁ x₂ hp he₃T he₁ he₂ he₁₂ hw₁ hw₂ hw₁₂ hnd, hres,
    sub_self, zero_mul, zero_add]

end Cherry

end Ising3D
