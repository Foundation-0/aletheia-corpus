import Ising.Shared.Criticality.PlusStates.Jensen
import Ising.Shared.Criticality.PlusStates.Pressure

/-!
# Plus magnetization, stage 5: the two chord bounds for the pressure in a field

Let `p(h) = pressure (fun _ ↦ β) h`, `β ≥ 0`, and `h > 0`. The Jensen tangent lines of
`log Z⁺_{box L}` at the two ends of `[0, h]` (`plusMag_siteField_jensen`) give, for every box,

`h Σ_x ⟨σ_x⟩⁺_{box L, 0} ≤ log Z⁺_{box L}(h) - log Z⁺_{box L}(0) ≤ h Σ_x ⟨σ_x⟩⁺_{box L, h}`.

* **Lower end** (`plusMag_mul_iInf_le_pressure_sub`). Every `x ∈ box L` has
  `box L ⊆ x + cube R` with `R = L 0 + L 1 + L 2`, so by monotonicity in the region and
  translation covariance `⟨σ_x⟩⁺_{box L, 0} ≥ adcsPlusMag β R ≥ ⨅ M, adcsPlusMag β M`.
* **Upper end** (`pressure_sub_le_mul_plusMagM`). A site `x` of the interior of `box L` at
  depth `M` has `x + cube M ⊆ box L`, so `⟨σ_x⟩⁺_{box L, h} ≤ ⟨σ_0⟩⁺_{cube M, h}`; the other
  sites contribute at most `1` each and are a vanishing fraction of the box.

Dividing by `h |box L|` and letting the box grow (`plusMag_tendsto_pressure`), for every `M`:

`h · ⨅ M, adcsPlusMag β M ≤ p(h) - p(0) ≤ h · ⟨σ_0⟩⁺_{cube M, h}`.
-/

open Finset Filter Topology

namespace Ising3D

/-- **Upper chord bound.** For `β ≥ 0`, `h > 0` and every `M`,
`p(h) - p(0) ≤ h · ⟨σ_0⟩⁺_{cube M, h}`, where `p(h) = pressure (fun _ ↦ β) h` and
`⟨σ_0⟩⁺_{cube M, h} = plusMagM β h (cube M) 0` is the plus-boundary magnetization at the origin
of `cube M` in the field `h`. In a box, the Jensen tangent at the field `h` bounds
`log Z⁺(h) - log Z⁺(0)` by `h Σ_x ⟨σ_x⟩⁺_{box L, h}`; the sites of the interior at depth `M`
contribute at most `⟨σ_0⟩⁺_{cube M, h}` each, the remaining ones at most `1`. -/
theorem pressure_sub_le_mul_plusMagM {β : ℝ} (hβ : 0 ≤ β) {h : ℝ} (hh : 0 < h) (M : ℕ) :
    pressure (fun _ ↦ β) h - pressure (fun _ ↦ β) 0 ≤ h * plusMagM β h (cube M) 0 := by
  set m := plusMagM β h (cube M) 0 with hm
  set r : (Fin 3 → ℕ) → ℝ := fun L ↦
    ((∏ i, (L i - 2 * M) : ℕ) : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) with hr
  have hfin : ∀ L : Fin 3 → ℕ, (0 : ℝ) < ((L 0 * L 1 * L 2 : ℕ) : ℝ) →
      Real.log (plusMagZ β h (box L)) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
          Real.log (plusMagZ β 0 (box L)) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) ≤
        h * (m * r L + (1 - r L)) := by
    intro L hN
    set N : ℝ := ((L 0 * L 1 * L 2 : ℕ) : ℝ) with hNdef
    -- Jensen at the field `h`
    have hj := plusMag_siteField_jensen (box L) (siteField_latticeCoupling β)
      (adcsPlusField β (box L) + fun _ ↦ h) (-h)
    have he : (adcsPlusField β (box L) + (fun _ ↦ h)) + (fun _ ↦ -h) =
        adcsPlusField β (box L) + fun _ ↦ (0 : ℝ) := by
      funext x; simp
    rw [he] at hj
    -- the sum of the magnetizations
    have hsub := plusMagInterior_subset_box L M
    have hsum : ∑ x ∈ box L, plusMagM β h (box L) x ≤
        ((plusMagInterior L M).card : ℝ) * m + (N - (plusMagInterior L M).card) := by
      rw [← Finset.sum_sdiff hsub]
      have h1 : ∑ x ∈ plusMagInterior L M, plusMagM β h (box L) x ≤
          ∑ _x ∈ plusMagInterior L M, m := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hsubx := cube_image_add_subset_box hx
        have hxmem : x ∈ (cube M).image (· + x) :=
          Finset.mem_image.2 ⟨0, lebowitzProd_zero_mem_cube M, zero_add x⟩
        have := plusMag_field_anti hβ (fun _ ↦ h) hsubx hxmem
        have ht := plusMag_field_translate β h (cube M) x 0
        rw [zero_add] at ht
        rw [ht] at this
        exact this
      have h2 : ∑ x ∈ box L \ plusMagInterior L M, plusMagM β h (box L) x ≤
          ∑ _x ∈ box L \ plusMagInterior L M, (1 : ℝ) :=
        Finset.sum_le_sum fun x hx ↦ (siteField_mag_lt_one _ _ _ (Finset.mem_sdiff.1 hx).1).le
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub, mul_one,
        Nat.cast_sub (Finset.card_le_card hsub), card_box] at h2
      linarith
    have hcard : ((plusMagInterior L M).card : ℝ) = r L * N := by
      rw [plusMagInterior_card]
      simp only [hr]
      rw [← hNdef, div_mul_cancel₀ _ hN.ne']
    rw [hcard] at hsum
    have hj' : Real.log (plusMagZ β h (box L)) - Real.log (plusMagZ β 0 (box L)) ≤
        h * ∑ x ∈ box L, plusMagM β h (box L) x := by
      simp only [plusMagZ, plusMagM]
      linarith
    rw [← sub_div, div_le_iff₀ hN]
    calc _ ≤ h * ∑ x ∈ box L, plusMagM β h (box L) x := hj'
      _ ≤ h * (r L * N * m + (N - r L * N)) := mul_le_mul_of_nonneg_left hsum hh.le
      _ = h * (m * r L + (1 - r L)) * N := by ring
  have hl := (plusMag_tendsto_pressure hβ h).sub (plusMag_tendsto_pressure hβ 0)
  have hR : Tendsto (fun L ↦ h * (m * r L + (1 - r L))) atTop
      (𝓝 (h * (m * 1 + (1 - 1)))) :=
    ((((tendsto_prod_sub_div_card_box (2 * M)).const_mul m).add
      ((tendsto_prod_sub_div_card_box (2 * M)).const_sub 1))).const_mul h
  have := le_of_tendsto_of_tendsto hl hR
    (plusMag_eventually_card_pos.mono fun L hL ↦ hfin L hL)
  simpa using this

/-- **Lower chord bound.** For `β ≥ 0` and `h > 0`,
`h · ⨅ M, adcsPlusMag β M ≤ p(h) - p(0)`, where `p(h) = pressure (fun _ ↦ β) h`. In a box, the
Jensen tangent at zero field bounds `log Z⁺(h) - log Z⁺(0)` below by
`h Σ_x ⟨σ_x⟩⁺_{box L, 0}`, and every site `x` of the box has
`⟨σ_x⟩⁺_{box L, 0} ≥ adcsPlusMag β (L 0 + L 1 + L 2)` because `box L ⊆ x + cube (L 0 + L 1 + L 2)`
(monotonicity of plus states in the region, and translation covariance). -/
theorem plusMag_mul_iInf_le_pressure_sub {β : ℝ} (hβ : 0 ≤ β) {h : ℝ} (hh : 0 < h) :
    h * (⨅ M, adcsPlusMag β M) ≤ pressure (fun _ ↦ β) h - pressure (fun _ ↦ β) 0 := by
  set m := ⨅ M, adcsPlusMag β M with hm
  have hfin : ∀ L : Fin 3 → ℕ, (0 : ℝ) < ((L 0 * L 1 * L 2 : ℕ) : ℝ) →
      h * m ≤ Real.log (plusMagZ β h (box L)) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
          Real.log (plusMagZ β 0 (box L)) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
    intro L hN
    have hj := plusMag_siteField_jensen (box L) (siteField_latticeCoupling β)
      (adcsPlusField β (box L) + fun _ ↦ (0 : ℝ)) h
    have he : (adcsPlusField β (box L) + (fun _ ↦ (0 : ℝ))) + (fun _ ↦ h) =
        adcsPlusField β (box L) + fun _ ↦ h := by
      funext x; simp
    rw [he] at hj
    have hlow : ∀ x ∈ box L, m ≤ plusMagM β 0 (box L) x := by
      intro x hx
      have hsub := plusMag_box_subset_cube_image hx
      have h1 := plusMag_field_anti hβ (fun _ ↦ (0 : ℝ)) hsub hx
      have ht := plusMag_field_translate β 0 (cube (L 0 + L 1 + L 2)) x 0
      rw [zero_add] at ht
      rw [ht] at h1
      have h2 : m ≤ adcsPlusMag β (L 0 + L 1 + L 2) := ciInf_le (adcsPlusMag_bddBelow hβ) _
      rw [← plusMagM_zero_cube] at h2
      exact h2.trans h1
    have hsum : ((L 0 * L 1 * L 2 : ℕ) : ℝ) * m ≤ ∑ x ∈ box L, plusMagM β 0 (box L) x := by
      have := Finset.sum_le_sum hlow
      rwa [Finset.sum_const, nsmul_eq_mul, card_box] at this
    rw [← sub_div, le_div_iff₀ hN]
    have hj' : h * ∑ x ∈ box L, plusMagM β 0 (box L) x ≤
        Real.log (plusMagZ β h (box L)) - Real.log (plusMagZ β 0 (box L)) := by
      simp only [plusMagZ, plusMagM]
      exact hj
    nlinarith [mul_le_mul_of_nonneg_left hsum hh.le]
  have hl := (plusMag_tendsto_pressure hβ h).sub (plusMag_tendsto_pressure hβ 0)
  exact ge_of_tendsto hl (plusMag_eventually_card_pos.mono fun L hL ↦ hfin L hL)

end Ising3D
