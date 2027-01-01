import Ising.Shared.Lattice.SiteFields.Definitions

/-!
# One spin of the site-field Ising model: marginal law, effective field, field shifts

Fix a vertex `v ∈ Vs`. By vertex removal (`siteField_sum_removal`) the spin at `v` is `+` with
probability `p = w₊ / (w₊ + w₋)`, where `w₊ = e^{g v} Z_{Vs \ v}(g + J_v)` and
`w₋ = e^{-g v} Z_{Vs \ v}(g - J_v)`, and given `σ_v = ±` the rest is the model on `Vs.erase v`
with field `g ± J_v` (`J_v = siteField_link J v`).

* `siteField_gibbs_removal`: `⟨A⟩_g = p ⟨A⟩⁺ + (1 - p) ⟨A(· ∪ {v})⟩⁻`.
* `siteField_mag_self_eq`, `siteField_mag_removal`, `siteField_two_point_removal`,
  `siteField_covariance_eq` (the identity (3.2) of Ding–Song–Sun).
* `siteField_mag_self_shift`: changing the field at `v` by `η` acts on `⟨σ_v⟩` by the Möbius
  map `m ↦ (m + tanh η) / (1 + m tanh η)` (that is, `⟨σ_v⟩ = tanh(λ + g v)` for an effective
  field `λ` that does not depend on `g v`); `siteField_mag_shift` is the resulting formula for
  `⟨σ_o⟩`, `o ≠ v`, the decomposition (2.12) of Ding–Song–Sun.
* `siteField_two_point_zero`: at zero field `⟨σ_o σ_v⟩_0 = ⟨σ_o⟩_{J_v}` on `Vs.erase v`.
-/

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- The weight `w₊ = e^{g v} Z_{Vs \ v}(g + J_v)` of the configurations with `σ_v = +`, up to
the common factor `e^{J v v}`. -/
def siteField_plusWeight (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (v : V) : ℝ :=
  Real.exp (g v) * siteField_partition (Vs.erase v) J (g + siteField_link J v)

/-- The weight `w₋ = e^{-g v} Z_{Vs \ v}(g - J_v)` of the configurations with `σ_v = -`, up to
the common factor `e^{J v v}`. -/
def siteField_minusWeight (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (v : V) : ℝ :=
  Real.exp (-g v) * siteField_partition (Vs.erase v) J (g - siteField_link J v)

/-- The probability `p = w₊ / (w₊ + w₋)` that the spin at `v` is `+`. -/
def siteField_plusProb (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (v : V) : ℝ :=
  siteField_plusWeight Vs J g v / (siteField_plusWeight Vs J g v + siteField_minusWeight Vs J g v)

/-- `w₊ > 0`. -/
theorem siteField_plusWeight_pos (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (v : V) :
    0 < siteField_plusWeight Vs J g v :=
  mul_pos (Real.exp_pos _) (siteField_partition_pos _ _ _)

/-- `w₋ > 0`. -/
theorem siteField_minusWeight_pos (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (v : V) :
    0 < siteField_minusWeight Vs J g v :=
  mul_pos (Real.exp_pos _) (siteField_partition_pos _ _ _)

/-- `0 < p`. -/
theorem siteField_plusProb_pos (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (v : V) :
    0 < siteField_plusProb Vs J g v :=
  div_pos (siteField_plusWeight_pos Vs J g v)
    (add_pos (siteField_plusWeight_pos Vs J g v) (siteField_minusWeight_pos Vs J g v))

/-- `p < 1`. -/
theorem siteField_plusProb_lt_one (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (v : V) :
    siteField_plusProb Vs J g v < 1 := by
  have h1 := siteField_plusWeight_pos Vs J g v
  have h2 := siteField_minusWeight_pos Vs J g v
  rw [siteField_plusProb, div_lt_one (add_pos h1 h2)]
  linarith

/-! ### Removal of `v` at the level of expectations -/

/-- **Vertex removal for expectations**: `⟨A⟩_g = p ⟨A⟩⁺ + (1 - p) ⟨A(· ∪ {v})⟩⁻`, where `±`
are the models on `Vs.erase v` with fields `g ± J_v`. -/
theorem siteField_gibbs_removal (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    (A : Finset V → ℝ) {v : V} (hv : v ∈ Vs) :
    siteField_gibbs Vs J g A =
      siteField_plusProb Vs J g v * siteField_gibbs (Vs.erase v) J (g + siteField_link J v) A +
        (1 - siteField_plusProb Vs J g v) *
          siteField_gibbs (Vs.erase v) J (g - siteField_link J v) fun S ↦ A (insert v S) := by
  have hZp := siteField_partition_pos (Vs.erase v) J (g + siteField_link J v)
  have hZm := siteField_partition_pos (Vs.erase v) J (g - siteField_link J v)
  have h1 := siteField_plusWeight_pos Vs J g v
  have h2 := siteField_minusWeight_pos Vs J g v
  have hq : 1 - siteField_plusProb Vs J g v = siteField_minusWeight Vs J g v /
      (siteField_plusWeight Vs J g v + siteField_minusWeight Vs J g v) := by
    rw [siteField_plusProb, eq_div_iff (add_pos h1 h2).ne', sub_mul,
      div_mul_cancel₀ _ (add_pos h1 h2).ne']
    ring
  rw [hq, siteField_plusProb, siteField_gibbs, siteField_partition_eq_sum,
    siteField_sum_removal Vs J g A hv, siteField_sum_removal Vs J g _ hv,
    ← siteField_partition_eq_sum, ← siteField_partition_eq_sum, Real.exp_add,
    sub_eq_add_neg (J v v), Real.exp_add]
  unfold siteField_plusWeight siteField_minusWeight siteField_gibbs at *
  field_simp

/-- `⟨σ_v⟩_g = 2p - 1`. -/
theorem siteField_mag_self_eq (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) {v : V}
    (hv : v ∈ Vs) : siteField_mag Vs J g v = 2 * siteField_plusProb Vs J g v - 1 := by
  rw [siteField_mag, siteField_gibbs_removal Vs J g _ hv,
    siteField_gibbs_obs_congr (Vs.erase v) J _ (B := fun _ ↦ 1) fun S hS ↦
      siteField_spin_of_notMem fun h ↦ Finset.notMem_erase v Vs (hS h),
    siteField_gibbs_obs_congr (Vs.erase v) J _ (B := fun _ ↦ -1) fun S _ ↦
      siteField_spin_insert_self S v,
    siteField_gibbs_const, siteField_gibbs_const]
  ring

/-- `-1 < ⟨σ_v⟩_g`. -/
theorem siteField_neg_one_lt_mag (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) {v : V}
    (hv : v ∈ Vs) : -1 < siteField_mag Vs J g v := by
  rw [siteField_mag_self_eq Vs J g hv]
  linarith [siteField_plusProb_pos Vs J g v]

/-- `⟨σ_v⟩_g < 1`. -/
theorem siteField_mag_lt_one (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) {v : V}
    (hv : v ∈ Vs) : siteField_mag Vs J g v < 1 := by
  rw [siteField_mag_self_eq Vs J g hv]
  linarith [siteField_plusProb_lt_one Vs J g v]

/-- `⟨σ_o⟩_g = p ⟨σ_o⟩⁺ + (1 - p) ⟨σ_o⟩⁻` for `o ≠ v`. -/
theorem siteField_mag_removal (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) {v o : V}
    (hv : v ∈ Vs) (hov : o ≠ v) :
    siteField_mag Vs J g o =
      siteField_plusProb Vs J g v * siteField_mag (Vs.erase v) J (g + siteField_link J v) o +
        (1 - siteField_plusProb Vs J g v) *
          siteField_mag (Vs.erase v) J (g - siteField_link J v) o := by
  rw [siteField_mag, siteField_gibbs_removal Vs J g _ hv]
  simp only [siteField_spin_insert_of_ne _ hov]
  rfl

/-- `⟨σ_o σ_v⟩_g = p ⟨σ_o⟩⁺ - (1 - p) ⟨σ_o⟩⁻` for `o ≠ v`. -/
theorem siteField_two_point_removal (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) {v o : V}
    (hv : v ∈ Vs) (hov : o ≠ v) :
    siteField_gibbs Vs J g (fun S ↦ spin S o * spin S v) =
      siteField_plusProb Vs J g v * siteField_mag (Vs.erase v) J (g + siteField_link J v) o -
        (1 - siteField_plusProb Vs J g v) *
          siteField_mag (Vs.erase v) J (g - siteField_link J v) o := by
  rw [siteField_gibbs_removal Vs J g _ hv,
    siteField_gibbs_obs_congr (Vs.erase v) J _ (B := fun S ↦ spin S o) fun S hS ↦ by
      rw [siteField_spin_of_notMem fun h ↦ Finset.notMem_erase v Vs (hS h), mul_one]]
  simp only [siteField_spin_insert_of_ne _ hov, siteField_spin_insert_self, mul_neg, mul_one,
    siteField_gibbs_neg_obs]
  rw [siteField_mag, siteField_mag]
  ring

/-- **The identity (3.2) of Ding–Song–Sun**:
`⟨σ_o σ_v⟩ - ⟨σ_o⟩ ⟨σ_v⟩ = 2 p (1 - p) (⟨σ_o | σ_v = +⟩ - ⟨σ_o | σ_v = -⟩)`. -/
theorem siteField_covariance_eq (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) {v o : V}
    (hv : v ∈ Vs) (hov : o ≠ v) :
    siteField_gibbs Vs J g (fun S ↦ spin S o * spin S v) -
        siteField_mag Vs J g o * siteField_mag Vs J g v =
      2 * siteField_plusProb Vs J g v * (1 - siteField_plusProb Vs J g v) *
        (siteField_mag (Vs.erase v) J (g + siteField_link J v) o -
          siteField_mag (Vs.erase v) J (g - siteField_link J v) o) := by
  rw [siteField_two_point_removal Vs J g hv hov, siteField_mag_removal Vs J g hv hov,
    siteField_mag_self_eq Vs J g hv]
  ring

/-! ### Shifting the field at `v` -/

/-- The fields `g ± J_v` on `Vs.erase v` do not see the value of `g` at `v`. -/
theorem siteField_link_field_congr (Vs : Finset V) (J : V → V → ℝ) {g g' : V → ℝ} {v : V}
    (hoff : ∀ x ∈ Vs, x ≠ v → g' x = g x) (ε : ℝ) :
    ∀ x ∈ Vs.erase v, (g' + ε • siteField_link J v) x = (g + ε • siteField_link J v) x := by
  intro x hx
  rw [Pi.add_apply, Pi.add_apply, hoff x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]

/-- The magnetisation given `σ_v = +` does not depend on the field at `v`. -/
theorem siteField_mag_plus_congr (Vs : Finset V) (J : V → V → ℝ) {g g' : V → ℝ} {v : V}
    (hoff : ∀ x ∈ Vs, x ≠ v → g' x = g x) (o : V) :
    siteField_mag (Vs.erase v) J (g' + siteField_link J v) o =
      siteField_mag (Vs.erase v) J (g + siteField_link J v) o := by
  have h := siteField_link_field_congr Vs J hoff 1
  rw [one_smul] at h
  exact siteField_mag_congr _ J h o

/-- The magnetisation given `σ_v = -` does not depend on the field at `v`. -/
theorem siteField_mag_minus_congr (Vs : Finset V) (J : V → V → ℝ) {g g' : V → ℝ} {v : V}
    (hoff : ∀ x ∈ Vs, x ≠ v → g' x = g x) (o : V) :
    siteField_mag (Vs.erase v) J (g' - siteField_link J v) o =
      siteField_mag (Vs.erase v) J (g - siteField_link J v) o := by
  have h := siteField_link_field_congr Vs J hoff (-1)
  rw [neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  exact siteField_mag_congr _ J h o

/-- Raising the field at `v` by `η` multiplies `w₊` by `e^η`. -/
theorem siteField_plusWeight_shift (Vs : Finset V) (J : V → V → ℝ) {g g' : V → ℝ} {v : V}
    {η : ℝ} (hoff : ∀ x ∈ Vs, x ≠ v → g' x = g x) (hv' : g' v = g v + η) :
    siteField_plusWeight Vs J g' v = Real.exp η * siteField_plusWeight Vs J g v := by
  have h := siteField_link_field_congr Vs J hoff 1
  rw [one_smul] at h
  rw [siteField_plusWeight, siteField_plusWeight, siteField_partition_congr _ J h, hv',
    Real.exp_add]
  ring

/-- Raising the field at `v` by `η` multiplies `w₋` by `e^{-η}`. -/
theorem siteField_minusWeight_shift (Vs : Finset V) (J : V → V → ℝ) {g g' : V → ℝ} {v : V}
    {η : ℝ} (hoff : ∀ x ∈ Vs, x ≠ v → g' x = g x) (hv' : g' v = g v + η) :
    siteField_minusWeight Vs J g' v = Real.exp (-η) * siteField_minusWeight Vs J g v := by
  have h := siteField_link_field_congr Vs J hoff (-1)
  rw [neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  rw [siteField_minusWeight, siteField_minusWeight, siteField_partition_congr _ J h, hv',
    neg_add, Real.exp_add]
  ring

/-- The Möbius identity behind `tanh(λ + η) = (tanh λ + tanh η) / (1 + tanh λ tanh η)`, in
terms of the weights `w₊, w₋` and `N = e^η`, `M = e^{-η}`. -/
theorem siteField_mobius_real {wp wm N M : ℝ} (hp : 0 < wp) (hm : 0 < wm) (hN : 0 < N)
    (hM : 0 < M) :
    (N * wp - M * wm) / (N * wp + M * wm) =
      ((wp - wm) / (wp + wm) + (N - M) / (N + M)) /
        (1 + (wp - wm) / (wp + wm) * ((N - M) / (N + M))) := by
  have h1 : 0 < wp + wm := add_pos hp hm
  have h2 : 0 < N + M := add_pos hN hM
  have h3 : 0 < N * wp + M * wm := add_pos (mul_pos hN hp) (mul_pos hM hm)
  have e1 : (wp - wm) / (wp + wm) + (N - M) / (N + M) =
      2 * (N * wp - M * wm) / ((wp + wm) * (N + M)) := by
    field_simp
    ring
  have e2 : 1 + (wp - wm) / (wp + wm) * ((N - M) / (N + M)) =
      2 * (N * wp + M * wm) / ((wp + wm) * (N + M)) := by
    field_simp
    ring
  rw [e1, e2, div_div_div_cancel_right₀ (mul_pos h1 h2).ne', mul_div_mul_left _ _ two_ne_zero]

/-- `⟨σ_v⟩ = (w₊ - w₋) / (w₊ + w₋)`. -/
theorem siteField_mag_self_eq_weights (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) {v : V}
    (hv : v ∈ Vs) :
    siteField_mag Vs J g v =
      (siteField_plusWeight Vs J g v - siteField_minusWeight Vs J g v) /
        (siteField_plusWeight Vs J g v + siteField_minusWeight Vs J g v) := by
  have h1 := siteField_plusWeight_pos Vs J g v
  have h2 := siteField_minusWeight_pos Vs J g v
  rw [siteField_mag_self_eq Vs J g hv, siteField_plusProb, eq_div_iff (add_pos h1 h2).ne',
    sub_mul, mul_assoc, div_mul_cancel₀ _ (add_pos h1 h2).ne']
  ring

/-- **Field shift at `v`**: if `g'` is `g` with the field at `v` raised by `η`, then
`⟨σ_v⟩_{g'} = (m + tanh η) / (1 + m tanh η)` with `m = ⟨σ_v⟩_g`. -/
theorem siteField_mag_self_shift (Vs : Finset V) (J : V → V → ℝ) {g g' : V → ℝ} {v : V}
    {η : ℝ} (hv : v ∈ Vs) (hoff : ∀ x ∈ Vs, x ≠ v → g' x = g x) (hv' : g' v = g v + η) :
    siteField_mag Vs J g' v =
      (siteField_mag Vs J g v + Real.tanh η) / (1 + siteField_mag Vs J g v * Real.tanh η) := by
  rw [siteField_mag_self_eq_weights Vs J g' hv, siteField_mag_self_eq_weights Vs J g hv,
    siteField_plusWeight_shift Vs J hoff hv', siteField_minusWeight_shift Vs J hoff hv',
    Real.tanh_eq]
  exact siteField_mobius_real (siteField_plusWeight_pos Vs J g v)
    (siteField_minusWeight_pos Vs J g v) (Real.exp_pos _) (Real.exp_pos _)

/-- **The decomposition (2.12) of Ding–Song–Sun with a field shift at `v`**: for `o ≠ v`, if
`g'` is `g` with the field at `v` raised by `η`, then `⟨σ_o⟩_{g'}` is an affine function of
`⟨σ_v⟩_{g'} = (m + tanh η) / (1 + m tanh η)` whose coefficients are those of `g`. -/
theorem siteField_mag_shift (Vs : Finset V) (J : V → V → ℝ) {g g' : V → ℝ} {v o : V}
    {η : ℝ} (hv : v ∈ Vs) (hov : o ≠ v) (hoff : ∀ x ∈ Vs, x ≠ v → g' x = g x)
    (hv' : g' v = g v + η) :
    siteField_mag Vs J g' o =
      (siteField_mag (Vs.erase v) J (g + siteField_link J v) o +
          siteField_mag (Vs.erase v) J (g - siteField_link J v) o) / 2 +
        (siteField_mag (Vs.erase v) J (g + siteField_link J v) o -
            siteField_mag (Vs.erase v) J (g - siteField_link J v) o) / 2 *
          ((siteField_mag Vs J g v + Real.tanh η) /
            (1 + siteField_mag Vs J g v * Real.tanh η)) := by
  rw [← siteField_mag_self_shift Vs J hv hoff hv', siteField_mag_removal Vs J g' hv hov,
    siteField_mag_plus_congr Vs J hoff, siteField_mag_minus_congr Vs J hoff,
    siteField_mag_self_eq Vs J g' hv]
  ring

/-- The decomposition (2.12) without shift. -/
theorem siteField_mag_decomp (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) {v o : V}
    (hv : v ∈ Vs) (hov : o ≠ v) :
    siteField_mag Vs J g o =
      (siteField_mag (Vs.erase v) J (g + siteField_link J v) o +
          siteField_mag (Vs.erase v) J (g - siteField_link J v) o) / 2 +
        (siteField_mag (Vs.erase v) J (g + siteField_link J v) o -
            siteField_mag (Vs.erase v) J (g - siteField_link J v) o) / 2 *
          siteField_mag Vs J g v := by
  rw [siteField_mag_removal Vs J g hv hov, siteField_mag_self_eq Vs J g hv]
  ring

/-! ### Zero field -/

/-- At zero field the spin at `v` is `±` with probability `1/2`. -/
theorem siteField_plusProb_zero (Vs : Finset V) (J : V → V → ℝ) (v : V) :
    siteField_plusProb Vs J 0 v = 1 / 2 := by
  have h : siteField_minusWeight Vs J 0 v = siteField_plusWeight Vs J 0 v := by
    rw [siteField_minusWeight, siteField_plusWeight, zero_sub, zero_add, siteField_partition_neg]
    simp
  have h1 := siteField_plusWeight_pos Vs J 0 v
  rw [siteField_plusProb, h, div_eq_iff (add_pos h1 h1).ne']
  ring

/-- **Zero-field two-point function by vertex removal**: `⟨σ_o σ_v⟩_0` on `Vs` is the
magnetisation `⟨σ_o⟩` on `Vs.erase v` in the field `J_v` exerted by a plus spin at `v`. -/
theorem siteField_two_point_zero (Vs : Finset V) (J : V → V → ℝ) {v o : V} (hv : v ∈ Vs)
    (ho : o ∈ Vs) (hov : o ≠ v) :
    siteField_gibbs Vs J 0 (fun S ↦ spin S o * spin S v) =
      siteField_mag (Vs.erase v) J (siteField_link J v) o := by
  rw [siteField_two_point_removal Vs J 0 hv hov, siteField_plusProb_zero, zero_sub, zero_add,
    siteField_mag_neg _ J _ (Finset.mem_erase.2 ⟨hov, ho⟩)]
  ring

end

end Ising3D
