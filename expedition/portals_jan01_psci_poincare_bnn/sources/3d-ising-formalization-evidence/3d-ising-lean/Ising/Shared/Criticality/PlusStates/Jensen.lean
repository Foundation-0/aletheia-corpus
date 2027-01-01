import Ising.Shared.Lattice.SiteFields.FKG

/-!
# Plus magnetization, stage 1: the Jensen tangent line of `log Z` in a uniform field

For a site-field model on a finite set `Vs` (couplings `J`, site fields `g`; see
`SiteFieldDefs`), adding a uniform field `c` multiplies the weight of a configuration by
`exp (c Σ_x σ_x)`. Hence `Z(g + c) / Z(g)` is the `g`-average of `exp (c Σ_x σ_x)`, and Jensen's
inequality for the exponential gives the tangent-line bound

`c · Σ_x ⟨σ_x⟩_g ≤ log Z(g + c) - log Z(g)`   (`plusMag_siteField_jensen`).

Used at `g` with `c`, and at `g + c` with `-c`, it bounds the chord of `c ↦ log Z(g + c)` by
the total magnetizations at its two ends. This is the only convexity input of the
identification of the spontaneous magnetization with the plus-boundary magnetization
(`PlusMagChord`, `PlusMagMain`); no convexity of the limiting pressure is needed.

The file also records that the magnetization of a finite model is a continuous function of a
uniform extra field (`plusMag_continuous_siteField_mag`).
-/

open Finset Filter Topology

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- **Jensen tangent line of `log Z`.** For the site-field model on a finite set `Vs` with
couplings `J` and site fields `g`, and a uniform extra field `c` (of either sign),
`c · Σ_{x ∈ Vs} ⟨σ_x⟩_g ≤ log Z(g + c) - log Z(g)`.
Indeed `Z(g + c) = Z(g) · ⟨exp (c Σ_x σ_x)⟩_g`, and `⟨exp X⟩ ≥ exp ⟨X⟩` by convexity. -/
theorem plusMag_siteField_jensen (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (c : ℝ) :
    c * ∑ x ∈ Vs, siteField_mag Vs J g x ≤
      Real.log (siteField_partition Vs J (g + fun _ ↦ c)) -
        Real.log (siteField_partition Vs J g) := by
  have hZ := siteField_partition_pos Vs J g
  have hp0 : ∀ S ∈ Vs.powerset,
      0 ≤ siteField_weight Vs J g S / siteField_partition Vs J g := fun S _ ↦
    div_nonneg (siteField_weight_pos _ _ _ _).le hZ.le
  have hp1 : ∑ S ∈ Vs.powerset, siteField_weight Vs J g S / siteField_partition Vs J g = 1 := by
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have hJ := (convexOn_exp).map_sum_le hp0 hp1
    (fun S _ ↦ Set.mem_univ (c * ∑ x ∈ Vs, spin S x))
  have hmean : ∑ S ∈ Vs.powerset, (siteField_weight Vs J g S / siteField_partition Vs J g) •
      (c * ∑ x ∈ Vs, spin S x) = c * ∑ x ∈ Vs, siteField_mag Vs J g x := by
    simp only [smul_eq_mul, siteField_mag, siteField_gibbs, siteField_sum, Finset.mul_sum,
      Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
    ring
  have hZc : siteField_partition Vs J (g + fun _ ↦ c) =
      siteField_partition Vs J g * ∑ S ∈ Vs.powerset,
        (siteField_weight Vs J g S / siteField_partition Vs J g) •
          Real.exp (c * ∑ x ∈ Vs, spin S x) := by
    rw [Finset.mul_sum]
    conv_lhs => rw [siteField_partition]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [siteField_weight_add, ← Finset.mul_sum, smul_eq_mul]
    field_simp
  have hpos : 0 < ∑ S ∈ Vs.powerset,
      (siteField_weight Vs J g S / siteField_partition Vs J g) •
        Real.exp (c * ∑ x ∈ Vs, spin S x) := by
    have := siteField_partition_pos Vs J (g + fun _ ↦ c)
    rw [hZc] at this
    exact pos_of_mul_pos_right this hZ.le
  rw [hZc, Real.log_mul hZ.ne' hpos.ne', add_sub_cancel_left, ← hmean]
  rw [← Real.log_exp (∑ S ∈ Vs.powerset, _ • _)]
  exact Real.log_le_log (Real.exp_pos _) (by simpa using hJ)

/-- The magnetization `⟨σ_o⟩_{g + c}` of a finite site-field model is a continuous function of
the uniform extra field `c`: it is a ratio of two finite sums of exponentials of affine
functions of `c`, with positive denominator. -/
theorem plusMag_continuous_siteField_mag (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    (o : V) : Continuous fun c : ℝ ↦ siteField_mag Vs J (g + fun _ ↦ c) o := by
  have hZ : ∀ c : ℝ, siteField_partition Vs J (g + fun _ ↦ c) ≠ 0 :=
    fun c ↦ (siteField_partition_pos _ _ _).ne'
  have h1 : Continuous fun c : ℝ ↦ siteField_sum Vs J (g + fun _ ↦ c) (fun S ↦ spin S o) := by
    simp only [siteField_sum, siteField_weight, siteField_energy, Pi.add_apply]
    fun_prop
  have h2 : Continuous fun c : ℝ ↦ siteField_partition Vs J (g + fun _ ↦ c) := by
    simp only [siteField_partition, siteField_weight, siteField_energy, Pi.add_apply]
    fun_prop
  exact h1.div h2 hZ

end Ising3D
