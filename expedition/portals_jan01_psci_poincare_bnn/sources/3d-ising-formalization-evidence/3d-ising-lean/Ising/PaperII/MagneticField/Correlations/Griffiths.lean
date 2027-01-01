import Ising.PaperII.Moments.Thermodynamics.Magnetization
import Ising.Shared.Criticality.MeanField.Limit
import Ising.Shared.Criticality.PlusStates.Chord
import Ising.Shared.Lattice.Graphs.TwoPointMonotone
import Ising.Shared.Pressure.ZeroField.ExtraThermal

/-!
# Stage ExAP: a Griffiths lower bound for the magnetization in a field

Input of the divergence of the zero-field susceptibility (tex 750 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, inventory entry J58):
for `K ≥ 0` the magnetization `m(K, h) = ∂_h ψ₃(K, h)` (`exAG_mag K h`) of the infinite system
dominates the free-boundary magnetization at the origin of every finite cube, and the latter has
slope `Σ_{x ∈ cube} ⟨σ_0 σ_x⟩_{cube}` at zero field. Hence `m(K, h)/h` is eventually larger than
every constant below a partial sum `Σ_{x ∈ F} ⟨σ_0 σ_x⟩_K` of the two-point function
(`twoPoint K x`).

* `exAP_gks_chord`: `(h₂ - h₁) ⟨σ_0⟩_{cube M, K, h₁} ≤ ψ₃(K, h₂) - ψ₃(K, h₁)` for `0 ≤ h₁ ≤ h₂`;
* `exAP_gks_mag_ge`: `⟨σ_0⟩_{cube M, K, h} ≤ m(K, h)` for `h > 0`;
* `exAP_gks_deriv_zero`: the slope of `h ↦ ⟨σ_0⟩_{cube M, K, h}` at `h = 0`;
* `exAP_gks_eventually`: if `c < Σ_{x ∈ F} twoPoint K x` then `c h ≤ m(K, h)` for all small
  `h > 0`.
-/

open Filter Topology

set_option autoImplicit false

namespace Ising3D

/-- **Translation covariance of a magnetization in a field.** Translating the region by `a`
moves the magnetization with it: `⟨σ_{x + a}⟩_{Λ + a, K, h} = ⟨σ_x⟩_{Λ, K, h}`, for every
coupling `K` and every field `h`. -/
theorem exAP_gks_gibbs_spin_image_add (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) (x a : Site) :
    gibbs (Λ.image (· + a)) K h (fun S ↦ spin S (x + a)) = gibbs Λ K h (fun S ↦ spin S x) := by
  rw [gibbs, gibbs, partitionFn, partitionFn, sum_powerset_image_add, sum_powerset_image_add]
  simp only [boltzmann_image_add, spin_image_add]

/-- **Finite-volume chord bound.** For `b ≥ 0`, `h₁ ≤ h₂` and every finite region `Λ`:
`(h₂ - h₁) Σ_{x ∈ Λ} ⟨σ_x⟩_{Λ, b, h₁} ≤ log Z_Λ(b, h₂) - log Z_Λ(b, h₁)`. The derivative of
`h ↦ log Z_Λ(b, h)` is the sum of the magnetizations, which is nondecreasing in the field. -/
theorem exAP_gks_log_partitionFn_chord (Λ : Finset Site) {b : ℝ} (hb : 0 ≤ b) {h₁ h₂ : ℝ}
    (h₁₂ : h₁ ≤ h₂) :
    (h₂ - h₁) * ∑ x ∈ Λ, gibbs Λ (fun _ ↦ b) h₁ (fun S ↦ spin S x) ≤
      Real.log (partitionFn Λ (fun _ ↦ b) h₂) - Real.log (partitionFn Λ (fun _ ↦ b) h₁) := by
  set c := ∑ x ∈ Λ, gibbs Λ (fun _ ↦ b) h₁ (fun S ↦ spin S x) with hc
  have hd : ∀ h : ℝ, HasDerivAt
      (fun h' : ℝ ↦ Real.log (partitionFn Λ (fun _ ↦ b) h') - h' * c)
      (∑ x ∈ Λ, gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S x) - c) h := by
    intro h
    have h2 : HasDerivAt (fun h' : ℝ ↦ h' * c) c h := by
      simpa using (hasDerivAt_id h).mul_const c
    exact (magMF_hasDerivAt_log_partitionFn_field Λ b h).sub h2
  have h0 : ∀ h ∈ Set.Icc h₁ h₂,
      0 ≤ ∑ x ∈ Λ, gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S x) - c := by
    intro h hh
    rw [hc, sub_nonneg]
    exact Finset.sum_le_sum fun x _ ↦ magMF_gibbs_spin_mono_field hb hh.1 Λ x
  have key : Real.log (partitionFn Λ (fun _ ↦ b) h₁) - h₁ * c ≤
      Real.log (partitionFn Λ (fun _ ↦ b) h₂) - h₂ * c :=
    magMF_le_of_hasDerivAt_nonneg
      (f := fun h' : ℝ ↦ Real.log (partitionFn Λ (fun _ ↦ b) h') - h' * c)
      (f' := fun h ↦ ∑ x ∈ Λ, gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S x) - c) h₁₂ hd h0
  linarith

/-- **Vanishing of the zero-field magnetization.** For every real `K`, every finite region `Λ`
and every site `x ∈ Λ`: `⟨σ_x⟩_{Λ, K, 0} = 0`, by the global spin flip `S ↦ Λ \ S`, which
preserves the zero-field Boltzmann weight and changes the sign of `σ_x`. -/
theorem exAP_gks_gibbs_spin_zero_field (Λ : Finset Site) (K : ℝ) {x : Site} (hx : x ∈ Λ) :
    gibbs Λ (fun _ ↦ K) 0 (fun S ↦ spin S x) = 0 := by
  have hflip : ∑ S ∈ Λ.powerset, spin S x * boltzmann Λ (fun _ ↦ K) 0 S =
      -∑ S ∈ Λ.powerset, spin S x * boltzmann Λ (fun _ ↦ K) 0 S := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun S ↦ Λ \ S) (fun S ↦ Λ \ S) ?_ ?_ ?_ ?_ ?_
    · intro S _
      exact Finset.mem_powerset.2 Finset.sdiff_subset
    · intro S _
      exact Finset.mem_powerset.2 Finset.sdiff_subset
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
    · intro S _
      have hs : spin (Λ \ S) x = -spin S x := by
        by_cases hT : x ∈ S <;> simp [spin, hx, hT]
      rw [zeroField_boltzmann_sdiff, hs]
      ring
  have h0 : ∑ S ∈ Λ.powerset, spin S x * boltzmann Λ (fun _ ↦ K) 0 S = 0 := by linarith
  rw [gibbs, h0, zero_div]

/-- **Chord bound from below.** For `K ≥ 0`, `0 ≤ h₁ ≤ h₂` and every `M`:
`(h₂ - h₁) ⟨σ_0⟩_{cube M, K, h₁} ≤ ψ₃(K, h₂) - ψ₃(K, h₁)`, where `⟨σ_0⟩_{cube M, K, h₁}` is the
free-boundary magnetization at the origin of the cube `[-M, M]³` in the field `h₁`. In a box the
logarithm of the partition function is convex in the field with derivative the sum of the
magnetizations; the sites at depth `M` contribute at least `⟨σ_0⟩_{cube M}` each (monotonicity
in the region, translation invariance), the others at least `0` (first Griffiths inequality). -/
theorem exAP_gks_chord (K : ℝ) (hK : 0 ≤ K) (h₁ h₂ : ℝ) (h₁nn : 0 ≤ h₁) (h₁₂ : h₁ ≤ h₂)
    (M : ℕ) :
    (h₂ - h₁) * gibbs (cube M) (fun _ ↦ K) h₁ (fun S ↦ spin S 0) ≤
      pressure (fun _ ↦ K) h₂ - pressure (fun _ ↦ K) h₁ := by
  set m := gibbs (cube M) (fun _ ↦ K) h₁ (fun S ↦ spin S 0) with hm
  set r : (Fin 3 → ℕ) → ℝ := fun L ↦
    ((∏ i, (L i - 2 * M) : ℕ) : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) with hr
  have hfin : ∀ L : Fin 3 → ℕ, (0 : ℝ) < ((L 0 * L 1 * L 2 : ℕ) : ℝ) →
      (h₂ - h₁) * (m * r L) ≤
        Real.log (partitionFn (box L) (fun _ ↦ K) h₂) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
          Real.log (partitionFn (box L) (fun _ ↦ K) h₁) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
    intro L hN
    set N : ℝ := ((L 0 * L 1 * L 2 : ℕ) : ℝ) with hNdef
    have hsub := plusMagInterior_subset_box L M
    have hsum : ((plusMagInterior L M).card : ℝ) * m ≤
        ∑ x ∈ box L, gibbs (box L) (fun _ ↦ K) h₁ (fun S ↦ spin S x) := by
      rw [← Finset.sum_sdiff hsub]
      have h1 : ∑ _x ∈ plusMagInterior L M, m ≤
          ∑ x ∈ plusMagInterior L M, gibbs (box L) (fun _ ↦ K) h₁ (fun S ↦ spin S x) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hsubx := cube_image_add_subset_box hx
        have hxmem : x ∈ (cube M).image (· + x) :=
          Finset.mem_image.2 ⟨0, lebowitzProd_zero_mem_cube M, zero_add x⟩
        have := magMF_gibbs_spin_mono_region hK h₁nn hsubx hxmem
        have ht := exAP_gks_gibbs_spin_image_add (cube M) (fun _ ↦ K) h₁ 0 x
        rw [zero_add] at ht
        rw [ht] at this
        exact this
      have h2 : 0 ≤ ∑ x ∈ box L \ plusMagInterior L M,
          gibbs (box L) (fun _ ↦ K) h₁ (fun S ↦ spin S x) :=
        Finset.sum_nonneg fun x hx ↦
          magMF_gibbs_spin_nonneg hK h₁nn (box L) (Finset.mem_sdiff.1 hx).1
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      linarith
    have hcard : ((plusMagInterior L M).card : ℝ) = r L * N := by
      rw [plusMagInterior_card]
      simp only [hr]
      rw [← hNdef, div_mul_cancel₀ _ hN.ne']
    rw [hcard] at hsum
    have hj := exAP_gks_log_partitionFn_chord (box L) hK h₁₂
    rw [← sub_div, le_div_iff₀ hN]
    calc (h₂ - h₁) * (m * r L) * N = (h₂ - h₁) * (r L * N * m) := by ring
      _ ≤ (h₂ - h₁) * ∑ x ∈ box L, gibbs (box L) (fun _ ↦ K) h₁ (fun S ↦ spin S x) :=
        mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 h₁₂)
      _ ≤ _ := hj
  have hl := (tendsto_pressure (fun _ ↦ K) h₂).sub (tendsto_pressure (fun _ ↦ K) h₁)
  have hR : Tendsto (fun L ↦ (h₂ - h₁) * (m * r L)) atTop (𝓝 ((h₂ - h₁) * (m * 1))) :=
    ((tendsto_prod_sub_div_card_box (2 * M)).const_mul m).const_mul (h₂ - h₁)
  have := le_of_tendsto_of_tendsto hR hl
    (plusMag_eventually_card_pos.mono fun L hL ↦ hfin L hL)
  simpa using this

/-- **The magnetization dominates the finite-volume free magnetizations.** For `K ≥ 0`, `h > 0`
and every `M`: `⟨σ_0⟩_{cube M, K, h} ≤ m(K, h) = ∂_h ψ₃(K, h)`. -/
theorem exAP_gks_mag_ge (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) (M : ℕ) :
    gibbs (cube M) (fun _ ↦ K) h (fun S ↦ spin S 0) ≤ exAG_mag K h := by
  have hd := (exAG_mag_hasDerivAt K hK h hh).tendsto_slope_zero_right
  refine ge_of_tendsto hd (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
  have ht0 : (0 : ℝ) < t := ht
  have hch := exAP_gks_chord K hK h (h + t) hh.le (by linarith) M
  rw [add_sub_cancel_left] at hch
  rw [smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht0, mul_comm]
  exact hch

/-- **The zero-field slope of a finite-volume magnetization.** For every real `K` and every
`M`, the free-boundary magnetization `h ↦ ⟨σ_0⟩_{cube M, K, h}` has derivative
`Σ_{x ∈ cube M} ⟨σ_0 σ_x⟩_{cube M, K, 0}` at `h = 0` (the fluctuation formula; the product of the
magnetizations vanishes at zero field by the global spin flip). -/
theorem exAP_gks_deriv_zero (K : ℝ) (M : ℕ) :
    HasDerivAt (fun h : ℝ ↦ gibbs (cube M) (fun _ ↦ K) h (fun S ↦ spin S 0))
      (∑ x ∈ cube M, gibbs (cube M) (fun _ ↦ K) 0 (fun S ↦ spin S 0 * spin S x)) 0 := by
  have hd := magMF_hasDerivAt_gibbs_field (cube M) (fun S ↦ spin S 0) K 0
  have h0 := exAP_gks_gibbs_spin_zero_field (cube M) K (lebowitzProd_zero_mem_cube M)
  simp only [h0, zero_mul, sub_zero] at hd
  exact hd

/-- **The slope of the magnetization at zero field dominates the partial sums of the two-point
function.** For `K ≥ 0`, a finite set `F` of sites and a real `c < Σ_{x ∈ F} ⟨σ_0 σ_x⟩_K`:
`c h ≤ m(K, h)` for all sufficiently small `h > 0`. -/
theorem exAP_gks_eventually (K : ℝ) (hK : 0 ≤ K) (F : Finset Site) (c : ℝ)
    (hc : c < ∑ x ∈ F, twoPoint K x) : ∀ᶠ h in 𝓝[>] (0 : ℝ), c * h ≤ exAG_mag K h := by
  have hlim : Tendsto (fun n : ℕ ↦
      ∑ x ∈ F, gibbs (cube n) (fun _ ↦ K) 0 (fun S ↦ spin S 0 * spin S x)) atTop
      (𝓝 (∑ x ∈ F, twoPoint K x)) :=
    tendsto_finsetSum F fun x _ ↦ tendsto_twoPoint_of_sandwich K hK x (fun n ↦ cube n) 0
      (fun n ↦ Finset.Subset.refl _) (fun n ↦ Finset.Subset.refl _)
  obtain ⟨n₀, hn₀⟩ := exists_subset_cube F
  obtain ⟨n, hn, hcn⟩ := ((eventually_ge_atTop n₀).and (hlim.eventually_const_lt hc)).exists
  have hF : F ⊆ cube n := hn₀.trans (cube_subset_cube hn)
  have hcD : c < ∑ x ∈ cube n, gibbs (cube n) (fun _ ↦ K) 0 (fun S ↦ spin S 0 * spin S x) :=
    lt_of_lt_of_le hcn (Finset.sum_le_sum_of_subset_of_nonneg hF fun x hx _ ↦
      suscGibbs_pair_nonneg hK (lebowitzProd_zero_mem_cube n) hx)
  have hd := (exAP_gks_deriv_zero K n).tendsto_slope_zero_right
  have h0 := exAP_gks_gibbs_spin_zero_field (cube n) K (lebowitzProd_zero_mem_cube n)
  filter_upwards [hd.eventually_const_lt hcD, self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  rw [zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ ht0'] at ht
  exact ht.le.trans (exAP_gks_mag_ge K hK t ht0' n)

end Ising3D
