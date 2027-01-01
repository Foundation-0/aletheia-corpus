import Ising.Shared.Criticality.PlusStates.Main

/-!
# Lower bounds for the spontaneous magnetization from free magnetizations in a field

Two statements that transfer a lower bound on free-boundary magnetizations in a positive field
to the spontaneous magnetization (`β ≥ 0`):

* `gibbs_field_le_plusMagM`: if `x + cube M ⊆ Λ`, the free-boundary magnetization at `x` of `Λ`
  in the field `h` is at most the plus-boundary magnetization at the origin of `cube M` in the
  field `h` (raise the site fields to the plus boundary field, then shrink the region);
* `le_spontaneousMagnetization_of_plusMagM`: a constant `c` that is a lower bound for
  `⟨σ_0⟩⁺_{cube M, h}`, for all `M` and all small `h > 0`, is a lower bound for
  `spontaneousMagnetization β` (let `h ↓ 0`, then take the infimum over `M`).

Together: a bound `c ≤ ⟨σ_x⟩_{Λ, h}` for free states in a field, uniform in the region `Λ`
(with `x` deep inside `Λ`) and in small `h > 0`, yields `c ≤ spontaneousMagnetization β`.
-/

open Finset Filter Topology

namespace Ising3D

/-- **Free states in a field are dominated by plus states.** For `β ≥ 0`, every real `h`, and
a region `Λ` containing the translate `x + cube M`, the free-boundary magnetization
`⟨σ_x⟩_{Λ, β, h}` is at most the plus-boundary magnetization `⟨σ_0⟩⁺_{cube M, h}` at the origin
of `cube M` in the field `h`: the plus boundary field is nonnegative (monotonicity in the site
fields), and plus states decrease with the region and are translation covariant. -/
theorem gibbs_field_le_plusMagM {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) {Λ : Finset Site} {x : Site}
    {M : ℕ} (hsub : (cube M).image (· + x) ⊆ Λ) :
    gibbs Λ (fun _ ↦ β) h (fun S ↦ spin S x) ≤ plusMagM β h (cube M) 0 := by
  have hJ : ∀ a b, 0 ≤ siteField_latticeCoupling β a b :=
    fun a b ↦ siteField_latticeCoupling_nonneg hβ a b
  have hxmem : x ∈ (cube M).image (· + x) :=
    Finset.mem_image.2 ⟨0, lebowitzProd_zero_mem_cube M, zero_add x⟩
  have h1 : gibbs Λ (fun _ ↦ β) h (fun S ↦ spin S x) ≤
      siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ + fun _ ↦ h) x := by
    rw [plusMag_gibbs_eq_siteField]
    exact siteField_mag_le_of_field_le Λ _ hJ (fun z _ ↦ by
      simp only [Pi.add_apply, adcsPlusField]
      have : (0 : ℝ) ≤ β * adcsNExt Λ z := mul_nonneg hβ (Nat.cast_nonneg _)
      linarith) x
  have h2 := plusMag_field_anti hβ (fun _ ↦ h) hsub hxmem
  have ht := plusMag_field_translate β h (cube M) x 0
  rw [zero_add] at ht
  rw [ht] at h2
  exact h1.trans h2

/-- **Lower bounds pass to the spontaneous magnetization.** Let `β ≥ 0` and `h₀ > 0`. If
`c ≤ ⟨σ_0⟩⁺_{cube M, h}` for every `M` and every `h ∈ (0, h₀)`, where
`⟨σ_0⟩⁺_{cube M, h} = plusMagM β h (cube M) 0`, then `c ≤ spontaneousMagnetization β`: letting
`h ↓ 0` gives `c ≤ adcsPlusMag β M` for every `M`, and the spontaneous magnetization is the
infimum of these. -/
theorem le_spontaneousMagnetization_of_plusMagM {β : ℝ} (hβ : 0 ≤ β) {c h₀ : ℝ} (hh₀ : 0 < h₀)
    (hc : ∀ h, 0 < h → h < h₀ → ∀ M, c ≤ plusMagM β h (cube M) 0) :
    c ≤ spontaneousMagnetization β := by
  rw [spontaneousMagnetization_eq_iInf hβ]
  refine le_ciInf fun M ↦ ?_
  have hcont := ((plusMag_continuous_siteField_mag (cube M) (siteField_latticeCoupling β)
    (adcsPlusField β (cube M)) 0).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h0 : siteField_mag (cube M) (siteField_latticeCoupling β)
      (adcsPlusField β (cube M) + fun _ ↦ (0 : ℝ)) 0 = adcsPlusMag β M := by
    have := plusMagM_zero_cube β M
    rwa [plusMagM] at this
  rw [h0] at hcont
  refine ge_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
  exact hc h hh.1 hh.2 M

end Ising3D
