import Ising.Shared.Lattice.SiteFields.Induction
import Ising.Shared.Lattice.SiteFields.Cond
import Ising.Shared.Lattice.SiteFields.Lattice
import Ising.Shared.Lattice.GibbsStates.GibbsInfLimit
import Ising.Shared.Pressure.Convergence.PressureBetaDeriv

/-!
# The Ding–Song–Sun correlation inequality and its corollaries

Final statements of stage A (J. Ding, J. Song, R. Sun, "A new correlation inequality for Ising
models with external fields", PTRF 2023), for the site-field model of `SiteFieldDefs` with
nonnegative couplings and finite real fields.

* `dss_site_field_inequality` (**A3**, their Theorem 1.1):
  `⟨σ_o⟩_{g+h} - ⟨σ_o⟩_{g-h} ≤ ⟨σ_o⟩_h - ⟨σ_o⟩_{-h}` for `h ≥ 0` on `Vs`.
* `dss_boundary_influence` (their (3.3)): flipping a boundary spin `y ∉ Vs` changes `⟨σ_x⟩` by
  at most `2 ⟨σ_x σ_y⟩_0`, the zero-field two-point function on `insert y Vs`, for every field;
  `dss_boundary_influence_sum` is the version for a finite set of boundary spins.
* `dss_truncated_two_point_le` (**A4**, their Corollary 1.3):
  `⟨σ_u σ_v⟩_g - ⟨σ_u⟩_g ⟨σ_v⟩_g ≤ ⟨σ_u σ_v⟩_0`.
* Lattice versions, through the bridge `siteField_latticeCoupling_gibbs` and the GKS comparison
  `gibbs_le_gibbsInf_of_subset_cube`: `dss_lattice_boundary_influence`,
  `dss_lattice_boundary_influence_sum` and `dss_lattice_truncated_two_point_le` bound the same
  quantities for the nearest-neighbour model on a finite `Λ ⊆ ℤ³` by the infinite-volume
  `twoPoint β`.
-/

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- **A3: the Ding–Song–Sun inequality (Theorem 1.1, real fields).** For nonnegative couplings,
any real field `g`, any field `h` that is nonnegative on `Vs`, and `o ∈ Vs`:
`⟨σ_o⟩_{g+h} - ⟨σ_o⟩_{g-h} ≤ ⟨σ_o⟩_h - ⟨σ_o⟩_{-h}`. -/
theorem dss_site_field_inequality (Vs : Finset V) (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (g h : V → ℝ) (hh : ∀ x ∈ Vs, 0 ≤ h x) {o : V} (ho : o ∈ Vs) :
    siteField_gibbs Vs J (g + h) (fun S ↦ spin S o) -
        siteField_gibbs Vs J (g - h) (fun S ↦ spin S o) ≤
      siteField_gibbs Vs J h (fun S ↦ spin S o) - siteField_gibbs Vs J (-h) fun S ↦ spin S o :=
  dss_induction J hJ _ _ Vs g h o rfl rfl hh ho

/-- The Ding–Song–Sun inequality with the right-hand side `2 ⟨σ_o⟩_h` (spin flip symmetry), in
terms of `siteField_mag`. -/
theorem dss_mag_sub_le_two_mul (Vs : Finset V) (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (g h : V → ℝ) (hh : ∀ x ∈ Vs, 0 ≤ h x) {o : V} (ho : o ∈ Vs) :
    siteField_mag Vs J (g + h) o - siteField_mag Vs J (g - h) o ≤
      2 * siteField_mag Vs J h o := by
  have key := dss_induction J hJ _ _ Vs g h o rfl rfl hh ho
  rw [siteField_mag_neg Vs J h ho] at key
  linarith

/-- **Boundary influence, (3.3) of Ding–Song–Sun.** Let `y ∉ Vs` be a boundary vertex whose
spin acts on `Vs` through the field `± siteField_link J y`. For every field `g` and `x ∈ Vs`,
flipping the spin at `y` from `-` to `+` raises `⟨σ_x⟩` by at most `2 ⟨σ_x σ_y⟩_0`, twice the
zero-field two-point function of the model on `insert y Vs`. -/
theorem dss_boundary_influence (Vs : Finset V) (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (g : V → ℝ) {x y : V} (hx : x ∈ Vs) (hy : y ∉ Vs) :
    siteField_gibbs Vs J (g + siteField_link J y) (fun S ↦ spin S x) -
        siteField_gibbs Vs J (g - siteField_link J y) (fun S ↦ spin S x) ≤
      2 * siteField_gibbs (insert y Vs) J 0 fun S ↦ spin S x * spin S y := by
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  rw [siteField_two_point_zero (insert y Vs) J (Finset.mem_insert_self y Vs)
    (Finset.mem_insert_of_mem hx) hxy, Finset.erase_insert hy]
  exact dss_mag_sub_le_two_mul Vs J hJ g _ (fun u _ ↦ siteField_link_nonneg hJ y u) hx

/-- **Boundary influence of a set of boundary spins.** Flipping all the boundary spins of a
finite set `A` disjoint from `Vs` from `-` to `+` (the others being part of the field `g`)
raises `⟨σ_x⟩` by at most `2 Σ_{y ∈ A} ⟨σ_x σ_y⟩_0`, each two-point function being the zero-field
one on `insert y Vs`. -/
theorem dss_boundary_influence_sum (Vs : Finset V) (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (A : Finset V) (hA : ∀ y ∈ A, y ∉ Vs) (g : V → ℝ) {x : V} (hx : x ∈ Vs) :
    siteField_gibbs Vs J (g + ∑ y ∈ A, siteField_link J y) (fun S ↦ spin S x) -
        siteField_gibbs Vs J (g - ∑ y ∈ A, siteField_link J y) (fun S ↦ spin S x) ≤
      2 * ∑ y ∈ A, siteField_gibbs (insert y Vs) J 0 fun S ↦ spin S x * spin S y := by
  induction A using Finset.induction_on generalizing g with
  | empty => simp
  | insert y A hyA ih =>
    have h1 := dss_boundary_influence Vs J hJ (g + ∑ z ∈ A, siteField_link J z) hx
      (hA y (Finset.mem_insert_self y A))
    have h2 := ih (fun z hz ↦ hA z (Finset.mem_insert_of_mem hz)) (g - siteField_link J y)
    have e1 : g + (siteField_link J y + ∑ z ∈ A, siteField_link J z) =
        g + ∑ z ∈ A, siteField_link J z + siteField_link J y := by abel
    have e2 : g - (siteField_link J y + ∑ z ∈ A, siteField_link J z) =
        g - siteField_link J y - ∑ z ∈ A, siteField_link J z := by abel
    have e3 : g + ∑ z ∈ A, siteField_link J z - siteField_link J y =
        g - siteField_link J y + ∑ z ∈ A, siteField_link J z := by abel
    rw [Finset.sum_insert hyA, Finset.sum_insert hyA, e1, e2]
    rw [e3] at h1
    linarith

/-- A spin squares to `1`. -/
theorem siteField_spin_mul_self (S : Finset V) (x : V) : spin S x * spin S x = 1 := by
  by_cases h : x ∈ S <;> simp [spin, h]

/-- **A4: Corollary 1.3 of Ding–Song–Sun.** For nonnegative couplings and every real field `g`,
the truncated two-point function is at most the zero-field two-point function:
`⟨σ_u σ_v⟩_g - ⟨σ_u⟩_g ⟨σ_v⟩_g ≤ ⟨σ_u σ_v⟩_0`. -/
theorem dss_truncated_two_point_le (Vs : Finset V) (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (g : V → ℝ) {u v : V} (hu : u ∈ Vs) (hv : v ∈ Vs) :
    siteField_gibbs Vs J g (fun S ↦ spin S u * spin S v) -
        siteField_gibbs Vs J g (fun S ↦ spin S u) * siteField_gibbs Vs J g (fun S ↦ spin S v) ≤
      siteField_gibbs Vs J 0 fun S ↦ spin S u * spin S v := by
  by_cases huv : u = v
  · subst huv
    simp only [siteField_spin_mul_self, siteField_gibbs_const]
    nlinarith [mul_self_nonneg (siteField_gibbs Vs J g fun S ↦ spin S u)]
  · have hcov := siteField_covariance_eq Vs J g hv huv
    rw [siteField_mag, siteField_mag] at hcov
    rw [hcov, siteField_two_point_zero Vs J hv hu huv]
    have hp := siteField_plusProb_pos Vs J g v
    have hp' := siteField_plusProb_lt_one Vs J g v
    have hfkg := siteField_mag_sub_link_le (Vs.erase v) J hJ g v u
    have hdss := dss_mag_sub_le_two_mul (Vs.erase v) J hJ g (siteField_link J v)
      (fun x _ ↦ siteField_link_nonneg hJ v x) (Finset.mem_erase.2 ⟨huv, hu⟩)
    generalize siteField_plusProb Vs J g v = p at hp hp' ⊢
    generalize siteField_mag (Vs.erase v) J (g + siteField_link J v) u = Ep at hfkg hdss ⊢
    generalize siteField_mag (Vs.erase v) J (g - siteField_link J v) u = Em at hfkg hdss ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 hfkg)
      (show (0 : ℝ) ≤ 1 / 2 - 2 * p * (1 - p) by nlinarith [sq_nonneg (2 * p - 1)])]

/-! ### The nearest-neighbour model on `ℤ³` -/

/-- **GKS comparison through the bridge.** The zero-field two-point function of the lattice
site-field model on a finite `Λ` inside a centred cube is at most the infinite-volume
`twoPoint β (y - x)`. -/
theorem siteField_lattice_two_point_le {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {n : ℕ}
    (hΛ : Λ ⊆ cube n) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) :
    siteField_gibbs Λ (siteField_latticeCoupling β) 0 (fun S ↦ spin S x * spin S y) ≤
      twoPoint β (y - x) := by
  have e : (fun S : Finset Site ↦ spin S x * spin S y) =
      fun S ↦ ∏ z ∈ ({x, y} : Finset Site), spin S z := by
    funext S
    rw [Finset.prod_pair hxy]
  have h0 : (0 : Site) ≠ y - x := fun h ↦ hxy (sub_eq_zero.1 h.symm).symm
  have e0 : (fun S : Finset Site ↦ spin S 0 * spin S (y - x)) =
      fun S ↦ ∏ z ∈ ({0, y - x} : Finset Site), spin S z := by
    funext S
    rw [Finset.prod_pair h0]
  have himg : ({0, y - x} : Finset Site).image (· + x) = {x, y} := by
    rw [Finset.image_insert, Finset.image_singleton, zero_add, sub_add_cancel]
  have hsub : ({x, y} : Finset Site) ⊆ Λ := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hx
    · rw [Finset.mem_singleton.1 hz]
      exact hy
  rw [← siteField_latticeCoupling_gibbs, twoPoint, e, e0,
    ← gibbsInf_image_add β hβ {0, y - x} x, himg]
  exact gibbs_le_gibbsInf_of_subset_cube hβ hΛ hsub

/-- **Boundary influence on the lattice.** For the nearest-neighbour model with coupling
`β ≥ 0` on a finite `Λ ⊆ ℤ³` with an arbitrary real field `g`, flipping a boundary spin at
`y ∉ Λ` (which acts through the field `± siteField_link (siteField_latticeCoupling β) y`, that
is `± β` on the neighbours of `y`) changes `⟨σ_x⟩` by at most `2 twoPoint β (y - x)`. -/
theorem dss_lattice_boundary_influence {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {n : ℕ}
    (g : Site → ℝ) {x y : Site} (hx : x ∈ Λ) (hy : y ∉ Λ) (hΛ : insert y Λ ⊆ cube n) :
    siteField_gibbs Λ (siteField_latticeCoupling β)
          (g + siteField_link (siteField_latticeCoupling β) y) (fun S ↦ spin S x) -
        siteField_gibbs Λ (siteField_latticeCoupling β)
          (g - siteField_link (siteField_latticeCoupling β) y) (fun S ↦ spin S x) ≤
      2 * twoPoint β (y - x) := by
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  have h1 := dss_boundary_influence Λ (siteField_latticeCoupling β)
    (siteField_latticeCoupling_nonneg hβ) g hx hy
  have h2 := siteField_lattice_two_point_le hβ hΛ (Finset.mem_insert_of_mem hx)
    (Finset.mem_insert_self y Λ) hxy
  linarith

/-- **A4 on the lattice.** For the nearest-neighbour model with coupling `β ≥ 0` on a finite
`Λ ⊆ ℤ³` and every real field `g`, the truncated two-point function of distinct sites is at
most the infinite-volume zero-field `twoPoint β (v - u)`. -/
theorem dss_lattice_truncated_two_point_le {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {n : ℕ}
    (hΛ : Λ ⊆ cube n) (g : Site → ℝ) {u v : Site} (hu : u ∈ Λ) (hv : v ∈ Λ) (huv : u ≠ v) :
    siteField_gibbs Λ (siteField_latticeCoupling β) g (fun S ↦ spin S u * spin S v) -
        siteField_gibbs Λ (siteField_latticeCoupling β) g (fun S ↦ spin S u) *
          siteField_gibbs Λ (siteField_latticeCoupling β) g (fun S ↦ spin S v) ≤
      twoPoint β (v - u) :=
  (dss_truncated_two_point_le Λ (siteField_latticeCoupling β)
    (siteField_latticeCoupling_nonneg hβ) g hu hv).trans
    (siteField_lattice_two_point_le hβ hΛ hu hv huv)

/-- **Boundary influence of a set of boundary spins on the lattice**: for the nearest-neighbour
model on a finite `Λ ⊆ ℤ³` with an arbitrary real field `g`, flipping the boundary spins of a
finite set `A` disjoint from `Λ` changes `⟨σ_x⟩` by at most `2 Σ_{y ∈ A} twoPoint β (y - x)`. -/
theorem dss_lattice_boundary_influence_sum {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {n : ℕ}
    (hΛ : Λ ⊆ cube n) (A : Finset Site) (hA : ∀ y ∈ A, y ∉ Λ) (hAn : A ⊆ cube n)
    (g : Site → ℝ) {x : Site} (hx : x ∈ Λ) :
    siteField_gibbs Λ (siteField_latticeCoupling β)
          (g + ∑ y ∈ A, siteField_link (siteField_latticeCoupling β) y) (fun S ↦ spin S x) -
        siteField_gibbs Λ (siteField_latticeCoupling β)
          (g - ∑ y ∈ A, siteField_link (siteField_latticeCoupling β) y) (fun S ↦ spin S x) ≤
      2 * ∑ y ∈ A, twoPoint β (y - x) := by
  refine (dss_boundary_influence_sum Λ _ (siteField_latticeCoupling_nonneg hβ) A hA g hx).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy ↦ ?_) zero_le_two)
  exact siteField_lattice_two_point_le hβ (Finset.insert_subset (hAn hy) hΛ)
    (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self y Λ) fun h ↦ hA y hy (h ▸ hx)

end

end Ising3D
