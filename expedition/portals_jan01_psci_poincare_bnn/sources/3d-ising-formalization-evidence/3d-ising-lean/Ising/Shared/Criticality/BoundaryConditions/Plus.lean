import Ising.Shared.Criticality.BoundaryConditions.Lattice
import Ising.Shared.Lattice.SiteFields.DSS

/-!
# FV-ADCS, lattice layer: plus states (ghost graph = boundary field), monotonicity, translation

The interface S3 of the notes ((P1) monotonicity in the region, (P2) translation covariance),
proved inside this development with the site-field library (`SiteFieldDefs`,
`SiteFieldSingle`, `SiteFieldFKG`, `SiteFieldLattice`). Nothing in this file is left open.

The plus state of a finite `Λ ⊆ ℤ³` has two descriptions:

* **ghost graph**: `adcsPlus β Λ g (σ_y σ_g)`, the correlation of `y` with the ghost `g ∉ Λ` in
  the graph `adcsEdges Λ g` with couplings `adcsCoupling β Λ g` (used by the random currents);
* **boundary field**: `siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ) y`, the
  magnetization at `y` of the nearest-neighbour model on `Λ` in the field `β · adcsNExt Λ x`
  (all the spins outside `Λ` frozen to `+`).

Main statements:

* `adcsPlus_eq_siteField_mag`: the two descriptions agree (through
  `adcsPlus_eq_siteField_gibbs`: the ghost graph is a site-field model at zero field, and
  `siteField_two_point_zero`: removal of the ghost);
* `adcs_siteField_mag_anti` (P1): `⟨σ_y⟩⁺_{Λ'} ≤ ⟨σ_y⟩⁺_Λ` for `Λ ⊆ Λ'`, `β ≥ 0` (FKG);
* `adcs_siteField_mag_translate` (P2): `⟨σ_{y+a}⟩⁺_{Λ+a} = ⟨σ_y⟩⁺_Λ`;
* `adcsPlusMag_two_mul_le`, the only fact about plus states used by the main statement:
  `⟨σ_0⟩⁺_{cube 2M} ≤ ⟨σ_y⟩⁺_{cube M}` for every `y ∈ cube M`.
-/

open Finset

namespace Ising3D

/-- The ghost graph of `Λ` as an ordered coupling of the site-field library: the ghost `g`
acts on `z ≠ g` with the coupling `β · adcsNExt Λ z`, and the other pairs carry the lattice
coupling (the lattice bonds of `g` itself are switched off). -/
def adcsGhostCoupling (β : ℝ) (Λ : Finset Site) (g : Site) (x z : Site) : ℝ :=
  if x = g then (if z = g then 0 else β * adcsNExt Λ z)
  else if z = g then 0 else siteField_latticeCoupling β x z

/-- The pair energy of the lattice coupling on `Λ` as a sum over the lattice bonds. -/
theorem adcs_lattice_energy_eq (Λ : Finset Site) (β : ℝ) (S : Finset Site) :
    ∑ x ∈ Λ, ∑ z ∈ Λ, siteField_latticeCoupling β x z * (spin S x * spin S z) =
      ∑ e ∈ latticeEdges Λ, β * pairSpin S e := by
  have h1 := siteField_latticeCoupling_energy Λ β S
  unfold siteField_energy at h1
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h1
  rw [h1, latticeEdges, Finset.sum_image fun b _ c _ h ↦ bond_sym2_injective h]
  simp [pairSpin, mul_assoc]

/-- The energy of the ghost graph of `Λ` in the format of the site-field library. -/
theorem adcs_ghost_energy_eq (β : ℝ) {Λ : Finset Site} {g : Site} (hg : g ∉ Λ)
    (S : Finset Site) :
    siteField_energy (insert g Λ) (adcsGhostCoupling β Λ g) 0 S =
      ∑ e ∈ adcsEdges Λ g, adcsCoupling β Λ g e * pairSpin S e := by
  have hne : ∀ x ∈ Λ, x ≠ g := fun x hx h ↦ hg (h ▸ hx)
  have hL : siteField_energy (insert g Λ) (adcsGhostCoupling β Λ g) 0 S =
      ∑ z ∈ Λ, β * adcsNExt Λ z * (spin S g * spin S z) +
        ∑ x ∈ Λ, ∑ z ∈ Λ, siteField_latticeCoupling β x z * (spin S x * spin S z) := by
    unfold siteField_energy
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_insert hg, Finset.sum_insert hg]
    congr 1
    · simp only [adcsGhostCoupling, ↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      simp only [hne z hz, ↓reduceIte]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.sum_insert hg]
      simp only [adcsGhostCoupling, hne x hx, ↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      simp only [hne z hz, ↓reduceIte]
  have hdisj : Disjoint (latticeEdges Λ) (adcsGhostEdges Λ g) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨x, -, rfl⟩ := adcsGhostEdges_mem_iff.1 he'
    exact hg ((latticeEdges_valid Λ _ he).2 g (Sym2.mem_mk_right x g))
  have hinj : Set.InjOn (fun x : Site ↦ s(x, g)) (adcsBdry Λ : Set Site) := by
    intro x hx x' _ h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 (hne x (adcsBdry_subset Λ hx))
  have hR : ∑ e ∈ adcsEdges Λ g, adcsCoupling β Λ g e * pairSpin S e =
      ∑ e ∈ latticeEdges Λ, β * pairSpin S e +
        ∑ x ∈ adcsBdry Λ, β * adcsNExt Λ x * (spin S x * spin S g) := by
    rw [adcsEdges, Finset.sum_union hdisj]
    congr 1
    · exact Finset.sum_congr rfl fun e he ↦ by rw [adcsCoupling_of_mem_latticeEdges β hg he]
    · rw [adcsGhostEdges, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [adcsCoupling_mk_ghost β Λ (hne x (adcsBdry_subset Λ hx))]
      rfl
  have hB : ∑ x ∈ adcsBdry Λ, β * adcsNExt Λ x * (spin S x * spin S g) =
      ∑ z ∈ Λ, β * adcsNExt Λ z * (spin S g * spin S z) := by
    rw [adcsBdry, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with h
    · ring
    · have h0 : adcsNExt Λ z = 0 := by omega
      rw [h0]
      simp
  rw [hL, hR, hB, adcs_lattice_energy_eq]
  ring

/-- The ghost graph of `Λ` is the site-field model on `insert g Λ` with the coupling
`adcsGhostCoupling β Λ g` at zero field. -/
theorem adcsPlus_eq_siteField_gibbs (β : ℝ) {Λ : Finset Site} {g : Site} (hg : g ∉ Λ)
    (A : Finset Site → ℝ) :
    adcsPlus β Λ g A = siteField_gibbs (insert g Λ) (adcsGhostCoupling β Λ g) 0 A := by
  simp only [adcsPlus, graphGibbs, siteField_gibbs, siteField_sum, siteField_partition,
    siteField_weight, adcs_ghost_energy_eq β hg]

/-- The site-field magnetization only depends on the couplings between the vertices of the
model. -/
theorem adcs_siteField_mag_congr_coupling {V : Type*} [DecidableEq V] (Vs : Finset V)
    {J J' : V → V → ℝ} (h : ∀ x ∈ Vs, ∀ z ∈ Vs, J x z = J' x z) (g : V → ℝ) (o : V) :
    siteField_mag Vs J g o = siteField_mag Vs J' g o := by
  have hE : ∀ S, siteField_energy Vs J g S = siteField_energy Vs J' g S := by
    intro S
    unfold siteField_energy
    congr 1
    exact Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun z hz ↦ by rw [h x hx z hz]
  simp only [siteField_mag, siteField_gibbs, siteField_sum, siteField_partition,
    siteField_weight, hE]

/-- **Ghost graph = boundary field.** For a ghost `g ∉ Λ` and `y ∈ Λ`, the correlation
`⟨σ_y σ_g⟩` of the ghost graph of `Λ` is the magnetization at `y` of the nearest-neighbour
model on `Λ` in the boundary field `β · adcsNExt Λ x`. (An identity of finite sums, valid for
every real `β`.)

Proof: the ghost graph is the site-field model on `insert g Λ` at zero field with the ordered
coupling `adcsGhostCoupling β Λ g` (`adcsPlus_eq_siteField_gibbs`); then
`siteField_two_point_zero` removes the ghost: `⟨σ_y σ_g⟩_0` is the magnetization on `Λ` in the
field `siteField_link _ g = adcsPlusField β Λ` (on `Λ`). -/
theorem adcsPlus_eq_siteField_mag (β : ℝ) (Λ : Finset Site) {g y : Site} (hg : g ∉ Λ)
    (hy : y ∈ Λ) :
    adcsPlus β Λ g (fun S ↦ spin S y * spin S g) =
      siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ) y := by
  have hne : ∀ x ∈ Λ, x ≠ g := fun x hx h ↦ hg (h ▸ hx)
  rw [adcsPlus_eq_siteField_gibbs β hg,
    siteField_two_point_zero (insert g Λ) (adcsGhostCoupling β Λ g) (Finset.mem_insert_self g Λ)
      (Finset.mem_insert_of_mem hy) (hne y hy), Finset.erase_insert hg,
    adcs_siteField_mag_congr_coupling Λ (J' := siteField_latticeCoupling β)
      (fun x hx z hz ↦ by simp only [adcsGhostCoupling, hne x hx, hne z hz, ↓reduceIte])]
  refine siteField_mag_congr Λ _ (fun x hx ↦ ?_) y
  simp only [siteField_link, adcsGhostCoupling, hne x hx, ↓reduceIte, add_zero, adcsPlusField]

/-- Moving a site `v ∉ Λ` into the region: `v` is no longer an outside neighbour. -/
theorem adcsNExt_insert {Λ : Finset Site} {v : Site} (hv : v ∉ Λ) (x : Site) :
    adcsNExt Λ x = adcsNExt (insert v Λ) x + if v ∈ bubbleNbrs x then 1 else 0 := by
  unfold adcsNExt
  rw [Finset.sdiff_insert]
  split_ifs with h
  · have hmem : v ∈ bubbleNbrs x \ Λ := Finset.mem_sdiff.2 ⟨h, hv⟩
    rw [Finset.card_erase_of_mem hmem]
    have hpos : 0 < #(bubbleNbrs x \ Λ) := Finset.card_pos.2 ⟨v, hmem⟩
    omega
  · rw [Finset.erase_eq_of_notMem (fun h' ↦ h (Finset.mem_sdiff.1 h').1), add_zero]

/-- Freezing the spin at `v ∉ Λ` to `+` turns the plus field of `insert v Λ` into the plus
field of `Λ`. -/
theorem adcsPlusField_insert (β : ℝ) {Λ : Finset Site} {v : Site} (hv : v ∉ Λ) (x : Site) :
    (adcsPlusField β (insert v Λ) + siteField_link (siteField_latticeCoupling β) v) x =
      adcsPlusField β Λ x := by
  have hiff : ((∃ d : Fin 3, x = v + unitVec d) ∨ ∃ d : Fin 3, v = x + unitVec d) ↔
      v ∈ bubbleNbrs x := by
    rw [mem_bubbleNbrs]
    constructor
    · rintro (⟨d, h⟩ | ⟨d, h⟩)
      · exact ⟨d, Or.inr (by rw [h]; abel)⟩
      · exact ⟨d, Or.inl h⟩
    · rintro ⟨d, h | h⟩
      · exact Or.inr ⟨d, h⟩
      · exact Or.inl ⟨d, by rw [h]; abel⟩
  rw [Pi.add_apply, siteField_link_latticeCoupling, adcsPlusField, adcsPlusField,
    adcsNExt_insert hv x]
  by_cases h : v ∈ bubbleNbrs x
  · simp only [hiff.2 h, h, ↓reduceIte]
    push_cast
    ring
  · have h' := (not_congr hiff).2 h
    simp only [h', h, ↓reduceIte]
    push_cast
    ring

/-- One step of (P1): adding a site to the region decreases the plus state. -/
theorem adcs_siteField_mag_insert_le {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {v y : Site}
    (hv : v ∉ Λ) (hy : y ∈ Λ) :
    siteField_mag (insert v Λ) (siteField_latticeCoupling β) (adcsPlusField β (insert v Λ)) y ≤
      siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ) y := by
  have hJ : ∀ x z, 0 ≤ siteField_latticeCoupling β x z :=
    fun x z ↦ siteField_latticeCoupling_nonneg hβ x z
  have hyv : y ≠ v := fun h ↦ hv (h ▸ hy)
  have hrem := siteField_mag_removal (insert v Λ) (siteField_latticeCoupling β)
    (adcsPlusField β (insert v Λ)) (Finset.mem_insert_self v Λ) hyv
  rw [Finset.erase_insert hv] at hrem
  have hp0 := siteField_plusProb_pos (insert v Λ) (siteField_latticeCoupling β)
    (adcsPlusField β (insert v Λ)) v
  have hp1 := siteField_plusProb_lt_one (insert v Λ) (siteField_latticeCoupling β)
    (adcsPlusField β (insert v Λ)) v
  have hle := siteField_mag_sub_link_le Λ (siteField_latticeCoupling β) hJ
    (adcsPlusField β (insert v Λ)) v y
  have hcongr : siteField_mag Λ (siteField_latticeCoupling β)
      (adcsPlusField β (insert v Λ) + siteField_link (siteField_latticeCoupling β) v) y =
      siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ) y :=
    siteField_mag_congr Λ _ (fun x _ ↦ adcsPlusField_insert β hv x) y
  rw [hrem, ← hcongr]
  nlinarith [mul_nonneg (sub_nonneg.2 hp1.le) (sub_nonneg.2 hle)]

/-- **(P1) Plus states decrease with the region.** For `β ≥ 0`, `Λ ⊆ Λ'` and `y ∈ Λ`,
`⟨σ_y⟩⁺_{Λ'} ≤ ⟨σ_y⟩⁺_Λ` (boundary-field form).

Proof: induction on `Λ' \ Λ`, adding one site `v` at a time. By `siteField_mag_removal` the
magnetization on `insert v Λ` is a convex combination of the magnetizations on `Λ` in the
fields `adcsPlusField β (insert v Λ) ± siteField_link _ v`, the one with `-` is at most the one
with `+` (`siteField_mag_sub_link_le`, FKG), and the field with `+` is `adcsPlusField β Λ` on
`Λ` (the site `v` becomes one more neighbour outside). -/
theorem adcs_siteField_mag_anti {β : ℝ} (hβ : 0 ≤ β) {Λ Λ' : Finset Site} (h : Λ ⊆ Λ')
    {y : Site} (hy : y ∈ Λ) :
    siteField_mag Λ' (siteField_latticeCoupling β) (adcsPlusField β Λ') y ≤
      siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ) y := by
  have key : ∀ U : Finset Site, Disjoint U Λ →
      siteField_mag (Λ ∪ U) (siteField_latticeCoupling β) (adcsPlusField β (Λ ∪ U)) y ≤
        siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ) y := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.union_empty]
    | insert v U hvU ih =>
      intro hd
      rw [Finset.disjoint_insert_left] at hd
      have hvn : v ∉ Λ ∪ U := fun h ↦ (Finset.mem_union.1 h).elim hd.1 hvU
      rw [Finset.union_insert]
      exact (adcs_siteField_mag_insert_le hβ hvn (Finset.mem_union_left _ hy)).trans (ih hd.2)
  have h' := key (Λ' \ Λ) Finset.sdiff_disjoint
  rwa [Finset.union_sdiff_of_subset h] at h'

/-- Transport of a site-field Gibbs state along an injective relabelling of the vertices. -/
theorem adcs_siteField_gibbs_image {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V → W)
    (hf : Function.Injective f) (Vs : Finset V) (J : V → V → ℝ) (J' : W → W → ℝ) (g : V → ℝ)
    (g' : W → ℝ) (hJ : ∀ x ∈ Vs, ∀ y ∈ Vs, J' (f x) (f y) = J x y)
    (hg : ∀ x ∈ Vs, g' (f x) = g x) (B : Finset W → ℝ) :
    siteField_gibbs (Vs.image f) J' g' B = siteField_gibbs Vs J g (fun S ↦ B (S.image f)) := by
  have hspin : ∀ (S : Finset V) (x : V), spin (S.image f) (f x) = spin S x := fun S x ↦ by
    simp only [spin, hf.mem_finset_image]
  have hE : ∀ S : Finset V,
      siteField_energy (Vs.image f) J' g' (S.image f) = siteField_energy Vs J g S := by
    intro S
    unfold siteField_energy
    rw [Finset.sum_image fun a _ b _ h ↦ hf h, Finset.sum_image fun a _ b _ h ↦ hf h]
    congr 1
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.sum_image fun a _ b _ h ↦ hf h]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [hJ x hx y hy, hspin, hspin]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hg x hx, hspin]
  simp only [siteField_gibbs, siteField_sum, siteField_partition, siteField_weight]
  rw [Finset.powerset_image, Finset.sum_image fun a _ b _ h ↦ Finset.image_injective hf h,
    Finset.sum_image fun a _ b _ h ↦ Finset.image_injective hf h]
  simp only [hE]

/-- The nearest neighbours of a translated site. -/
theorem adcs_bubbleNbrs_image_add (x a : Site) :
    (bubbleNbrs x).image (· + a) = bubbleNbrs (x + a) := by
  ext y
  simp only [Finset.mem_image, mem_bubbleNbrs]
  constructor
  · rintro ⟨z, ⟨d, hz | hz⟩, rfl⟩
    · exact ⟨d, Or.inl (by rw [hz]; abel)⟩
    · exact ⟨d, Or.inr (by rw [hz]; abel)⟩
  · rintro ⟨d, hy | hy⟩
    · exact ⟨x + unitVec d, ⟨d, Or.inl rfl⟩, by rw [hy]; abel⟩
    · exact ⟨x - unitVec d, ⟨d, Or.inr rfl⟩, by rw [hy]; abel⟩

/-- The number of outside neighbours is translation covariant. -/
theorem adcsNExt_image_add (Λ : Finset Site) (a x : Site) :
    adcsNExt (Λ.image (· + a)) (x + a) = adcsNExt Λ x := by
  unfold adcsNExt
  rw [← adcs_bubbleNbrs_image_add, ← Finset.image_sdiff _ _ (add_left_injective a),
    Finset.card_image_of_injective _ (add_left_injective a)]

/-- **(P2) Translation covariance of plus states** (boundary-field form):
`⟨σ_{y+a}⟩⁺_{Λ+a} = ⟨σ_y⟩⁺_Λ`. (A relabelling of finite sums, valid for every real `β`.)

Proof: the bijection `S ↦ S.image (· + a)` of the configurations; the lattice coupling is
translation invariant, and `adcsNExt (Λ.image (· + a)) (x + a) = adcsNExt Λ x`. -/
theorem adcs_siteField_mag_translate (β : ℝ) (Λ : Finset Site) (a y : Site) :
    siteField_mag (Λ.image (· + a)) (siteField_latticeCoupling β)
        (adcsPlusField β (Λ.image (· + a))) (y + a) =
      siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ) y := by
  have hJ : ∀ x ∈ Λ, ∀ z ∈ Λ, siteField_latticeCoupling β (x + a) (z + a) =
      siteField_latticeCoupling β x z := by
    intro x _ z _
    unfold siteField_latticeCoupling
    have hiff : (∃ d : Fin 3, z + a = x + a + unitVec d) ↔ ∃ d : Fin 3, z = x + unitVec d :=
      exists_congr fun d ↦ by rw [add_right_comm, add_left_inj]
    simp only [hiff]
  have hg : ∀ x ∈ Λ, adcsPlusField β (Λ.image (· + a)) (x + a) = adcsPlusField β Λ x := by
    intro x _
    rw [adcsPlusField, adcsPlusField, adcsNExt_image_add]
  unfold siteField_mag
  rw [adcs_siteField_gibbs_image (· + a) (add_left_injective a) Λ (siteField_latticeCoupling β)
    (siteField_latticeCoupling β) (adcsPlusField β Λ) (adcsPlusField β (Λ.image (· + a))) hJ hg]
  simp only [spin_image_add]

/-- **Uniform lower bound for the plus state of a box.** For `β ≥ 0` and every `y ∈ cube M`,
`⟨σ_0⟩⁺_{cube 2M} ≤ ⟨σ_y⟩⁺_{cube M}`: translate `cube 2M` by `y` (P2) and shrink it to
`cube M ⊆ y + cube 2M` (P1). -/
theorem adcsPlusMag_two_mul_le {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) {y : Site} (hy : y ∈ cube M) :
    adcsPlusMag β (2 * M) ≤
      adcsPlus β (cube M) (adcsGhost M) (fun S ↦ spin S y * spin S (adcsGhost M)) := by
  have h0 : (0 : Site) ∈ cube (2 * M) := lebowitzProd_zero_mem_cube _
  have hsub : cube M ⊆ (cube (2 * M)).image (· + y) := by
    intro z hz
    refine Finset.mem_image.2 ⟨z - y, ?_, sub_add_cancel z y⟩
    rw [mem_cube_iff_abs_le] at hy hz ⊢
    intro i
    have h1 := abs_le.1 (hy i)
    have h2 := abs_le.1 (hz i)
    rw [Pi.sub_apply, abs_le]
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [adcsPlusMag, adcsPlus_eq_siteField_mag β _ (adcsGhost_notMem_cube _) h0,
    adcsPlus_eq_siteField_mag β _ (adcsGhost_notMem_cube _) hy,
    ← adcs_siteField_mag_translate β (cube (2 * M)) y 0, zero_add]
  exact adcs_siteField_mag_anti hβ hsub hy

end Ising3D
