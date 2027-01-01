import Ising.Shared.Analyticity.Pressure.CondCubeIntegral
import Ising.Shared.Consequences.Correlations.EnergySecondDeriv
import Ising.Shared.Foundations.BondsDensity

/-!
# Block-energy scaling forces energy divergence (first conclusion of C58)

If the truncated energy correlations at `β_c` were summable, translation invariance of the free
state would bound the block variance by `Var(E_L) ≤ L³ Σ_x ⟨ε₀ ; ε_x⟩`, so the normalised
variance `L^{-2(3 - Δ)} Var(E_L)` would tend to `0` for `Δ < 3/2`. Under hypothesis B1 its limit
is `a² I` with `I = ∫∫_{[0,1]³ × [0,1]³} |u - v|^{-2Δ} du dv`, which is a genuine positive number
for `Δ < 3/2` (`unitCube_integral_pos`: the singularity is integrable in dimension three, so the
Bochner integrals are not junk values). Hence `a = 0`, against B2.
-/

open Filter Topology MeasureTheory

namespace Ising3D

/-! ## Translation invariance of the energy correlations -/

/-- The truncated energy correlation of two arbitrary sites as a sum of nine pair
covariances. -/
theorem energyCov_eq_sum_pairs (β : ℝ) (hβ : 0 ≤ β) (x y : Site) :
    energyCov β x y = ∑ d : Fin 3, ∑ d' : Fin 3,
      (gibbsInf β (fun S ↦ spin S x * spin S (x + unitVec d) *
          (spin S y * spin S (y + unitVec d'))) -
        gibbsInf β (fun S ↦ spin S x * spin S (x + unitVec d)) *
          gibbsInf β (fun S ↦ spin S y * spin S (y + unitVec d'))) := by
  have ex : energyAt x = fun S ↦ ∑ d : Fin 3, spin S x * spin S (x + unitVec d) := rfl
  have ey : energyAt y = fun S ↦ ∑ d' : Fin 3, spin S y * spin S (y + unitVec d') := rfl
  have exy : (fun S ↦ energyAt x S * energyAt y S) = fun S ↦ ∑ d : Fin 3, ∑ d' : Fin 3,
      spin S x * spin S (x + unitVec d) * (spin S y * spin S (y + unitVec d')) := by
    funext S
    rw [ex, ey, Finset.sum_mul_sum]
  have hx := tendsto_gibbs_cube_finset_sum β Finset.univ _ _
    fun d _ ↦ tendsto_gibbs_cube_of_eq_prod β hβ (exists_prod_spin_pair x (x + unitVec d))
  have hy := tendsto_gibbs_cube_finset_sum β Finset.univ _ _
    fun d' _ ↦ tendsto_gibbs_cube_of_eq_prod β hβ (exists_prod_spin_pair y (y + unitVec d'))
  have hxy := tendsto_gibbs_cube_finset_sum β Finset.univ _ _ fun d _ ↦
    tendsto_gibbs_cube_finset_sum β Finset.univ _ _ fun d' _ ↦
      tendsto_gibbs_cube_of_eq_prod β hβ
        (exists_prod_spin_pair_mul_pair x (x + unitVec d) y (y + unitVec d'))
  rw [energyCov, exy, ex, ey, gibbsInf_eq_of_tendsto hx, gibbsInf_eq_of_tendsto hy,
    gibbsInf_eq_of_tendsto hxy, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_sub_distrib]

/-- Translation invariance of the free state for a product of two spins. -/
theorem gibbsInf_pair_add (β : ℝ) (hβ : 0 ≤ β) (p q a : Site) :
    gibbsInf β (fun S ↦ spin S (p + a) * spin S (q + a)) =
      gibbsInf β (fun S ↦ spin S p * spin S q) := by
  have h1 : (fun S : Finset Site ↦ spin S p * spin S q) =
      fun S ↦ ∏ y ∈ symmDiff {p} {q}, spin S y := by
    funext S
    rw [← prod_spin_mul_prod_spin]
    simp
  have h2 : (fun S : Finset Site ↦ spin S (p + a) * spin S (q + a)) =
      fun S ↦ ∏ y ∈ (symmDiff {p} {q} : Finset Site).image (· + a), spin S y := by
    funext S
    rw [Finset.image_symmDiff _ _ (add_left_injective a), ← prod_spin_mul_prod_spin]
    simp
  rw [h1, h2, gibbsInf_image_add β hβ]

/-- Translation invariance of the free state for a product of four spins. -/
theorem gibbsInf_pair_mul_pair_add (β : ℝ) (hβ : 0 ≤ β) (p q c c' a : Site) :
    gibbsInf β (fun S ↦ spin S (p + a) * spin S (q + a) *
        (spin S (c + a) * spin S (c' + a))) =
      gibbsInf β (fun S ↦ spin S p * spin S q * (spin S c * spin S c')) := by
  have h1 : (fun S : Finset Site ↦ spin S p * spin S q * (spin S c * spin S c')) =
      fun S ↦ ∏ y ∈ symmDiff (symmDiff {p} {q}) (symmDiff {c} {c'}), spin S y := by
    funext S
    rw [← prod_spin_mul_prod_spin, ← prod_spin_mul_prod_spin, ← prod_spin_mul_prod_spin]
    simp
  have h2 : (fun S : Finset Site ↦ spin S (p + a) * spin S (q + a) *
        (spin S (c + a) * spin S (c' + a))) =
      fun S ↦ ∏ y ∈ (symmDiff (symmDiff {p} {q}) (symmDiff {c} {c'}) :
        Finset Site).image (· + a), spin S y := by
    funext S
    rw [Finset.image_symmDiff _ _ (add_left_injective a),
      Finset.image_symmDiff _ _ (add_left_injective a),
      Finset.image_symmDiff _ _ (add_left_injective a), ← prod_spin_mul_prod_spin,
      ← prod_spin_mul_prod_spin, ← prod_spin_mul_prod_spin]
    simp
  rw [h1, h2, gibbsInf_image_add β hβ]

/-- Translation invariance of the truncated energy correlations in the free state. -/
theorem energyCov_add_add (β : ℝ) (hβ : 0 ≤ β) (x y a : Site) :
    energyCov β (x + a) (y + a) = energyCov β x y := by
  rw [energyCov_eq_sum_pairs β hβ, energyCov_eq_sum_pairs β hβ]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
  rw [add_right_comm x a, add_right_comm y a, gibbsInf_pair_mul_pair_add β hβ,
    gibbsInf_pair_add β hβ, gibbsInf_pair_add β hβ]

/-- The truncated energy correlation depends only on the difference of the two sites. -/
theorem energyCov_eq_zero_sub (β : ℝ) (hβ : 0 ≤ β) (x y : Site) :
    energyCov β x y = energyCov β 0 (y - x) := by
  have h := energyCov_add_add β hβ 0 (y - x) x
  rwa [zero_add, sub_add_cancel] at h

/-! ## The block variance under summable correlations -/

/-- The block-energy variance is nonnegative (second Griffiths inequality). -/
theorem blockEnergyVariance_nonneg (β : ℝ) (hβ : 0 ≤ β) (L : ℕ) :
    0 ≤ blockEnergyVariance β L :=
  Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by
    rw [energyCov_eq_zero_sub β hβ]
    exact energyCov_zero_nonneg β hβ _

/-- If the truncated energy correlations are summable, the block-energy variance is at most
the volume `L³` times their sum. -/
theorem blockEnergyVariance_le (β : ℝ) (hβ : 0 ≤ β)
    (hs : Summable fun x : Site ↦ energyCov β 0 x) (L : ℕ) :
    blockEnergyVariance β L ≤ (L : ℝ) ^ 3 * ∑' x : Site, energyCov β 0 x := by
  have hinner : ∀ x ∈ box fun _ ↦ L,
      ∑ y ∈ box fun _ ↦ L, energyCov β x y ≤ ∑' z : Site, energyCov β 0 z := by
    intro x _
    have h1 : ∑ y ∈ box fun _ ↦ L, energyCov β x y =
        ∑ z ∈ (box fun _ ↦ L).image (· - x), energyCov β 0 z := by
      rw [Finset.sum_image fun y _ y' _ h ↦ sub_left_injective h]
      exact Finset.sum_congr rfl fun y _ ↦ energyCov_eq_zero_sub β hβ x y
    rw [h1]
    exact hs.sum_le_tsum _ fun z _ ↦ energyCov_zero_nonneg β hβ z
  calc blockEnergyVariance β L
      ≤ ∑ _x ∈ box fun _ ↦ L, ∑' z : Site, energyCov β 0 z := Finset.sum_le_sum hinner
    _ = (L : ℝ) ^ 3 * ∑' x : Site, energyCov β 0 x := by
        rw [Finset.sum_const, card_box, nsmul_eq_mul]
        push_cast
        ring

/-- If the truncated energy correlations at `β_c` are summable and `Δ < 3/2`, the normalised
block-energy variance `L^{-2(3 - Δ)} Var(E_L)` tends to `0`. -/
theorem tendsto_blockEnergyVariance_zero_of_summable {Δ : ℝ} (hΔ : Δ < 3 / 2)
    (hs : Summable fun x : Site ↦ energyCov criticalCoupling 0 x) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (-2 * (3 - Δ)) * blockEnergyVariance criticalCoupling L)
      atTop (𝓝 0) := by
  have hβ := criticalCoupling_nonneg
  set σ : ℝ := ∑' x : Site, energyCov criticalCoupling 0 x with hσ
  have hup : Tendsto (fun L : ℕ ↦ σ * (L : ℝ) ^ (-(3 - 2 * Δ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < 3 - 2 * Δ)).comp
      tendsto_natCast_atTop_atTop).const_mul σ
    rwa [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun L ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _)
      (blockEnergyVariance_nonneg _ hβ L)) ?_ hup
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  calc (L : ℝ) ^ (-2 * (3 - Δ)) * blockEnergyVariance criticalCoupling L
      ≤ (L : ℝ) ^ (-2 * (3 - Δ)) * ((L : ℝ) ^ 3 * σ) :=
        mul_le_mul_of_nonneg_left (blockEnergyVariance_le _ hβ hs L)
          (Real.rpow_nonneg hLpos.le _)
    _ = σ * (L : ℝ) ^ (-(3 - 2 * Δ)) := by
        have h3 : (L : ℝ) ^ 3 = (L : ℝ) ^ (3 : ℝ) := by
          rw [← Real.rpow_natCast]
          norm_num
        have hexp : -(3 - 2 * Δ) = -2 * (3 - Δ) + 3 := by ring
        rw [h3, hexp, Real.rpow_add hLpos]
        ring

/-! ## Block-energy scaling forces energy divergence -/

/-- **C58, first conclusion (unconditional).** Under B1 (block-energy scaling with overlap `a`
and dimension `Δ`), B2 (`a ≠ 0`) and B3 (`Δ < 3/2`), the truncated energy correlations at `β_c`
are not summable. -/
theorem energyDivergence_of_blockEnergyScaling (Δ a : ℝ) (hΔ : Δ < 3 / 2) (ha : a ≠ 0)
    (hB : BlockEnergyScaling Δ a) : EnergyDivergence := by
  intro hs
  have h0 := tendsto_blockEnergyVariance_zero_of_summable hΔ hs
  have hI : 0 < ∫ u in unitCube, ∫ v in unitCube, ‖u - v‖ ^ (-2 * Δ) :=
    unitCube_integral_pos (by linarith)
  rcases mul_eq_zero.1 (tendsto_nhds_unique hB h0) with h | h
  · exact ha (pow_eq_zero_iff two_ne_zero |>.1 h)
  · exact hI.ne' h

/-- **C58, first two conclusions (unconditional).** Under B1–B3, `(EE∞)` holds and `ψ'' → ∞` as
`β ↑ β_c`. -/
theorem energyDivergence_and_second_derivative_of_blockEnergyScaling (Δ a : ℝ)
    (hΔ : Δ < 3 / 2) (ha : a ≠ 0) (hB : BlockEnergyScaling Δ a) :
    EnergyDivergence ∧ Tendsto (deriv (deriv isoPressure)) (𝓝[<] criticalCoupling) atTop :=
  have h := energyDivergence_of_blockEnergyScaling Δ a hΔ ha hB
  ⟨h, second_derivative_diverges_of_energyDivergence h⟩

end Ising3D
