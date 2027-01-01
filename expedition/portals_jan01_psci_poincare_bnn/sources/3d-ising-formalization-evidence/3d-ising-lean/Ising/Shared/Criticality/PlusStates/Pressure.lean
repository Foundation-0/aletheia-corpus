import Ising.Shared.Criticality.PlusStates.Field
import Ising.Shared.Criticality.PlusStates.Count
import Ising.Shared.Criticality.BoundaryConditions.Box

/-!
# Plus magnetization, stage 4: the plus-boundary pressure

The plus-boundary objects in a uniform field `h`, on a finite region `Λ ⊆ ℤ³`:

* `plusMagZ β h Λ`, the partition function `Z⁺_Λ(h)` of the nearest-neighbour model on `Λ` in
  the site field `adcsPlusField β Λ + h` (spins outside `Λ` frozen to `+`, field `h` inside);
* `plusMagM β h Λ x`, the magnetization `⟨σ_x⟩⁺_{Λ, h}` of that model.

Main statements:

* `adcsPlusMag_eq_siteField`, `plusMagM_zero_cube`: the ghost-graph magnetization
  `adcsPlusMag β M` of `AdcsLattice` is `⟨σ_0⟩⁺_{cube M, 0}`;
* `continuous_adcsPlusMag`: `β ↦ adcsPlusMag β M` is continuous;
* `adcsPlusMag_mem_Icc`, `adcsPlusMag_bddBelow`: `0 ≤ adcsPlusMag β M ≤ 1` for `β ≥ 0`;
* `plusMag_tendsto_pressure`: for `β ≥ 0` the plus-boundary pressure
  `log Z⁺_{box L}(h) / |box L|` converges, as all the sides of the box tend to infinity, to
  the free-boundary pressure `pressure (fun _ ↦ β) h` (the boundary field changes `log Z` by
  at most `β` times the number of bonds leaving the box, which is `o(|box L|)`).
-/

open Finset Filter Topology

namespace Ising3D

/-! ### The ghost-graph plus magnetization in boundary-field form -/

/-- The plus magnetization `adcsPlusMag β M` (defined through the ghost graph of `cube M`) is
the magnetization at the origin of the nearest-neighbour model on `cube M` in the boundary
field `adcsPlusField β (cube M)`. -/
theorem adcsPlusMag_eq_siteField (β : ℝ) (M : ℕ) :
    adcsPlusMag β M =
      siteField_mag (cube M) (siteField_latticeCoupling β) (adcsPlusField β (cube M)) 0 :=
  adcsPlus_eq_siteField_mag β _ (adcsGhost_notMem_cube M) (lebowitzProd_zero_mem_cube M)

/-- Each entry of the lattice coupling, `β` on nearest-neighbour pairs and `0` otherwise, is a
continuous function of `β`. -/
theorem plusMag_continuous_latticeCoupling (x y : Site) :
    Continuous fun β : ℝ ↦ siteField_latticeCoupling β x y := by
  unfold siteField_latticeCoupling
  by_cases hP : ∃ d : Fin 3, y = x + unitVec d
  · simp only [hP, ↓reduceIte]; exact continuous_id
  · simp only [hP, ↓reduceIte]; exact continuous_const

/-- For a fixed cube, the plus magnetization `β ↦ adcsPlusMag β M` is continuous on `ℝ`: it is
a ratio of finite sums of exponentials of linear functions of `β`, with positive denominator. -/
theorem continuous_adcsPlusMag (M : ℕ) : Continuous fun β : ℝ ↦ adcsPlusMag β M := by
  simp only [adcsPlusMag_eq_siteField]
  have hJ := plusMag_continuous_latticeCoupling
  have h1 : Continuous fun β : ℝ ↦ siteField_sum (cube M) (siteField_latticeCoupling β)
      (adcsPlusField β (cube M)) (fun S ↦ spin S 0) := by
    simp only [siteField_sum, siteField_weight, siteField_energy, adcsPlusField]
    fun_prop
  have h2 : Continuous fun β : ℝ ↦ siteField_partition (cube M) (siteField_latticeCoupling β)
      (adcsPlusField β (cube M)) := by
    simp only [siteField_partition, siteField_weight, siteField_energy, adcsPlusField]
    fun_prop
  exact h1.div h2 fun β ↦ (siteField_partition_pos _ _ _).ne'

/-! ### Plus-boundary partition function and magnetization in a uniform field -/

/-- The plus-boundary partition function `Z⁺_Λ(h)` of `Λ` in the uniform field `h`: the
partition function of the nearest-neighbour model on `Λ` at inverse temperature `β` in the
site field `adcsPlusField β Λ + h` (every spin outside `Λ` equal to `+1`). -/
noncomputable def plusMagZ (β h : ℝ) (Λ : Finset Site) : ℝ :=
  siteField_partition Λ (siteField_latticeCoupling β) (adcsPlusField β Λ + fun _ ↦ h)

/-- The plus-boundary magnetization `⟨σ_x⟩⁺_{Λ, h}` at the site `x` of `Λ` in the uniform field
`h`: the expectation of the spin at `x` in the nearest-neighbour model on `Λ` at inverse
temperature `β` in the site field `adcsPlusField β Λ + h`. -/
noncomputable def plusMagM (β h : ℝ) (Λ : Finset Site) (x : Site) : ℝ :=
  siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ + fun _ ↦ h) x

/-- At zero field the plus-boundary magnetization at the origin of `cube M` is the plus
magnetization of `AdcsLattice`: `⟨σ_0⟩⁺_{cube M, 0} = adcsPlusMag β M`. -/
theorem plusMagM_zero_cube (β : ℝ) (M : ℕ) : plusMagM β 0 (cube M) 0 = adcsPlusMag β M := by
  rw [adcsPlusMag_eq_siteField, plusMagM]
  exact siteField_mag_congr _ _ (fun x _ ↦ by simp) _

/-- For `β ≥ 0` the plus magnetization lies in `[0, 1]`: `0 ≤ adcsPlusMag β M ≤ 1` (first
Griffiths inequality, and `|σ_0| = 1`). -/
theorem adcsPlusMag_mem_Icc {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) : adcsPlusMag β M ∈ Set.Icc (0 : ℝ) 1 :=
  adcsPlus_pair_mem_Icc hβ M (Finset.mem_insert_of_mem (lebowitzProd_zero_mem_cube M))
    (Finset.mem_insert_self _ _)

/-- For `β ≥ 0` the plus magnetizations `adcsPlusMag β M`, `M ∈ ℕ`, are bounded below (by
`0`), so that their infimum is a genuine infimum. -/
theorem adcsPlusMag_bddBelow {β : ℝ} (hβ : 0 ≤ β) : BddBelow (Set.range (adcsPlusMag β)) :=
  ⟨0, by rintro _ ⟨M, rfl⟩; exact (adcsPlusMag_mem_Icc hβ M).1⟩

/-! ### The plus-boundary pressure has the same limit as the free one -/

/-- **Plus pressure = free pressure.** For `β ≥ 0` and every real field `h`, the plus-boundary
pressure `log Z⁺_{box L}(h) / (L 0 · L 1 · L 2)` tends to `pressure (fun _ ↦ β) h` as all the
sides of the box tend to infinity. By `plusMag_abs_log_sub_free_le` and
`plusMag_sum_adcsNExt_box_le` the plus and free pressures of `box L` differ by at most
`6 β (1 - ∏ i, (L i - 2) / (L 0 · L 1 · L 2))`, which tends to `0`. -/
theorem plusMag_tendsto_pressure {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    Tendsto (fun L : Fin 3 → ℕ ↦
        Real.log (plusMagZ β h (box L)) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 (pressure (fun _ ↦ β) h)) := by
  have hfree := tendsto_pressure (fun _ ↦ β) h
  have ht := tendsto_prod_sub_div_card_box 2
  have hu : Tendsto (fun L : Fin 3 → ℕ ↦ 6 * β * (1 - ((∏ i, (L i - 2) : ℕ) : ℝ) /
      ((L 0 * L 1 * L 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using (ht.const_sub 1).const_mul (6 * β)
  have hdiff : Tendsto (fun L : Fin 3 → ℕ ↦
      (Real.log (plusMagZ β h (box L)) - Real.log (partitionFn (box L) (fun _ ↦ β) h)) /
        ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hu
    filter_upwards [plusMag_eventually_card_pos] with L hL
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hL, div_le_iff₀ hL,
      plusMag_partitionFn_eq_siteField]
    refine (plusMag_abs_log_sub_free_le hβ (box L) h).trans ?_
    have hs := plusMag_sum_adcsNExt_box_le L
    have : 6 * β * (1 - ((∏ i, (L i - 2) : ℕ) : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) *
        ((L 0 * L 1 * L 2 : ℕ) : ℝ) =
        β * (6 * (((L 0 * L 1 * L 2 : ℕ) : ℝ) - ((∏ i, (L i - 2) : ℕ) : ℝ))) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hs hβ
  have hsum := hfree.add hdiff
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [plusMag_eventually_card_pos] with L hL
  field_simp
  ring

end Ising3D
