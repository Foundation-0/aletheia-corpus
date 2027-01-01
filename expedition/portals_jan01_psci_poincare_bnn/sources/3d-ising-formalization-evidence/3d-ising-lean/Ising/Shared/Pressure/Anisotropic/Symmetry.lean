import Ising.Shared.Pressure.Anisotropic.Lattice
import Ising.Shared.Lattice.Series.HtFreeEnergySymm

/-!
# Permutation symmetry of the anisotropic Mayer coefficients and pressure (stage B9)

A permutation `σ` of the three coordinate axes maps a region `Λ` onto `permSite σ '' Λ`, bonds
of direction `d` onto bonds of direction `σ d`, and the box with sides `L` onto the box with
sides `L ∘ σ⁻¹`. Hence

`Ξ_{σ Λ}(K) = Ξ_Λ(K ∘ σ)` and `Z_{σ Λ}(K, h) = Z_Λ(K ∘ σ, h)`

(`anisoBS_gasPoly_image_permSite`, `anisoBS_partitionFn_image_permSite`), and, since reindexing
the sides is an order isomorphism of `Fin 3 → ℕ`, the box limits agree:

* **B9** `anisoBS_symmetry`: `J_n(K ∘ σ) = J_n(K)` and `Ψ(K ∘ σ, h) = Ψ(K, h)`, for all real
  couplings (no sign condition, and whether or not the limits exist).
-/

open Filter Topology

namespace Ising3D

/-- Permuting the axes maps the bonds of a region onto the bonds of the permuted region. -/
theorem anisoBS_bonds_image_permSite (σ : Equiv.Perm (Fin 3)) (Λ : Finset Site) :
    bonds (Λ.image (permSite σ)) = (bonds Λ).image (permBond σ) := by
  have hmem : ∀ x : Site, permSite σ x ∈ Λ.image (permSite σ) ↔ x ∈ Λ := fun x ↦
    (permSite_injective σ).mem_finset_image
  ext b'
  rw [Finset.mem_image]
  constructor
  · intro hb'
    refine ⟨permBond σ.symm b', ?_, permBond_permBond_symm σ b'⟩
    rw [mem_bonds_iff] at hb' ⊢
    rw [← hmem, ← hmem, ← (permBond_endpoints σ _).1, ← (permBond_endpoints σ _).2]
    simpa only [permBond_permBond_symm] using hb'
  · rintro ⟨b, hb, rfl⟩
    rw [mem_bonds_iff] at hb ⊢
    rw [(permBond_endpoints σ b).2, (permBond_endpoints σ b).1, hmem, hmem]
    exact hb

/-- A sum over the bonds of the permuted region is a sum over the bonds of the region. -/
theorem anisoBS_sum_bonds_image_permSite (σ : Equiv.Perm (Fin 3)) (Λ : Finset Site)
    (g : Bond → ℝ) :
    ∑ b ∈ bonds (Λ.image (permSite σ)), g b = ∑ b ∈ bonds Λ, g (permBond σ b) := by
  rw [anisoBS_bonds_image_permSite, Finset.sum_image
    ((Function.LeftInverse.injective (permBond_symm_permBond σ)).injOn)]

/-- The cut energy of the permuted set in the permuted region with couplings `K` is the cut
energy of the set with couplings `K ∘ σ`. -/
theorem anisoBS_cutEnergy_image_permSite (σ : Equiv.Perm (Fin 3)) (Λ : Finset Site)
    (K : Fin 3 → ℝ) (S : Finset Site) :
    anisoBS_cutEnergy (Λ.image (permSite σ)) K (S.image (permSite σ)) =
      anisoBS_cutEnergy Λ (K ∘ σ) S := by
  have hmem : ∀ x : Site, permSite σ x ∈ S.image (permSite σ) ↔ x ∈ S := fun x ↦
    (permSite_injective σ).mem_finset_image
  rw [anisoBS_cutEnergy, anisoBS_cutEnergy, anisoBS_bonds_image_permSite, Finset.filter_image,
    Finset.sum_image ((Function.LeftInverse.injective (permBond_symm_permBond σ)).injOn)]
  refine Finset.sum_congr (Finset.filter_congr fun b _ ↦ ?_) fun b _ ↦ rfl
  rw [(permBond_endpoints σ b).2, (permBond_endpoints σ b).1, hmem, hmem]

/-- `Ξ_{σ Λ}(K) = Ξ_Λ(K ∘ σ)`: the anisotropic lattice-gas polynomial of the permuted region. -/
theorem anisoBS_gasPoly_image_permSite (σ : Equiv.Perm (Fin 3)) (Λ : Finset Site)
    (K : Fin 3 → ℝ) :
    anisoBS_gasPoly (Λ.image (permSite σ)) K = anisoBS_gasPoly Λ (K ∘ σ) := by
  have hinj := permSite_injective σ
  rw [anisoBS_gasPoly, anisoBS_gasPoly, Finset.powerset_image,
    Finset.sum_image (Finset.image_injective hinj).injOn]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.card_image_of_injective _ hinj, anisoBS_cutEnergy_image_permSite]

/-- `Z_{σ Λ}(K, h) = Z_Λ(K ∘ σ, h)`: the partition function of the permuted region. -/
theorem anisoBS_partitionFn_image_permSite (σ : Equiv.Perm (Fin 3)) (Λ : Finset Site)
    (K : Fin 3 → ℝ) (h : ℝ) :
    partitionFn (Λ.image (permSite σ)) K h = partitionFn Λ (K ∘ σ) h := by
  rw [anisoBS_partitionFn_eq_gasPoly, anisoBS_partitionFn_eq_gasPoly,
    anisoBS_gasPoly_image_permSite, anisoBS_sum_bonds_image_permSite,
    Finset.card_image_of_injective _ (permSite_injective σ)]
  rfl

/-- Permuting the axes maps a box onto the box with permuted sides. -/
theorem anisoBS_box_image_permSite (σ : Equiv.Perm (Fin 3)) (L : Fin 3 → ℕ) :
    (box L).image (permSite σ) = box fun d ↦ L (σ.symm d) := by
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_box] at hx ⊢
    exact fun d ↦ hx _
  · intro hy
    refine ⟨permSite σ.symm y, ?_, ?_⟩
    · rw [mem_box] at hy ⊢
      intro d
      simpa [permSite] using hy (σ d)
    · simpa only [Equiv.symm_symm] using permSite_symm_permSite σ.symm y

/-- Reindexing the sides of a box by a permutation of the axes, as an order isomorphism of
`Fin 3 → ℕ`: `L ↦ L ∘ σ⁻¹`. -/
def anisoBS_permSides (σ : Equiv.Perm (Fin 3)) : (Fin 3 → ℕ) ≃o (Fin 3 → ℕ) where
  toFun L := fun d ↦ L (σ.symm d)
  invFun L := fun d ↦ L (σ d)
  left_inv L := by
    funext d
    simp
  right_inv L := by
    funext d
    simp
  map_rel_iff' := by
    intro L M
    constructor
    · intro h d
      simpa using h (σ d)
    · intro h d
      exact h _

/-- The reindexed sides are `L ∘ σ⁻¹`. -/
theorem anisoBS_permSides_apply (σ : Equiv.Perm (Fin 3)) (L : Fin 3 → ℕ) :
    anisoBS_permSides σ L = fun d ↦ L (σ.symm d) := rfl

/-- A permutation of the sides does not change the number of sites of a box. -/
theorem anisoBS_permSides_prod (σ : Equiv.Perm (Fin 3)) (L : Fin 3 → ℕ) :
    anisoBS_permSides σ L 0 * anisoBS_permSides σ L 1 * anisoBS_permSides σ L 2 =
      L 0 * L 1 * L 2 := by
  rw [← Fin.prod_univ_three, ← Fin.prod_univ_three]
  exact Equiv.prod_comp σ.symm L

/-- A box limit is unchanged by a permutation of the sides. -/
theorem anisoBS_limUnder_permSides (σ : Equiv.Perm (Fin 3)) (g : (Fin 3 → ℕ) → ℝ) :
    limUnder atTop (fun L : Fin 3 → ℕ ↦ g (anisoBS_permSides σ L)) = limUnder atTop g := by
  have h : Filter.map (fun L : Fin 3 → ℕ ↦ g (anisoBS_permSides σ L)) atTop =
      Filter.map g atTop := by
    rw [show (fun L : Fin 3 → ℕ ↦ g (anisoBS_permSides σ L)) = g ∘ (anisoBS_permSides σ) from rfl,
      ← Filter.map_map, (anisoBS_permSides σ).map_atTop]
  unfold limUnder
  rw [h]

/-- The anisotropic Mayer coefficients are invariant under permutations of the couplings. -/
theorem anisoBS_mayerCoeff_perm (σ : Equiv.Perm (Fin 3)) (K : Fin 3 → ℝ) (n : ℕ) :
    anisoBS_mayerCoeff n (K ∘ σ) = anisoBS_mayerCoeff n K := by
  rw [anisoBS_mayerCoeff, anisoBS_mayerCoeff,
    ← anisoBS_limUnder_permSides σ fun L : Fin 3 → ℕ ↦
      anisoBS_gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)]
  refine congrArg (limUnder atTop) (funext fun L ↦ ?_)
  rw [anisoBS_permSides_prod, anisoBS_permSides_apply, ← anisoBS_box_image_permSite,
    anisoBS_gasLogCoeff, anisoBS_gasLogCoeff, anisoBS_gasPoly_image_permSite]

/-- The pressure is invariant under permutations of the couplings. -/
theorem anisoBS_pressure_perm (σ : Equiv.Perm (Fin 3)) (K : Fin 3 → ℝ) (h : ℝ) :
    pressure (K ∘ σ) h = pressure K h := by
  rw [pressure, pressure,
    ← anisoBS_limUnder_permSides σ fun L : Fin 3 → ℕ ↦
      Real.log (partitionFn (box L) K h) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)]
  refine congrArg (limUnder atTop) (funext fun L ↦ ?_)
  rw [anisoBS_permSides_prod, anisoBS_permSides_apply, ← anisoBS_box_image_permSite,
    anisoBS_partitionFn_image_permSite]

/-- **Stage B9 (SC-v1 G2, permutation symmetry).** `J_n(K ∘ σ) = J_n(K)` and
`Ψ(K ∘ σ, h) = Ψ(K, h)`. -/
theorem anisoBS_symmetry (σ : Equiv.Perm (Fin 3)) (K : Fin 3 → ℝ) :
    (∀ n, anisoBS_mayerCoeff n (K ∘ σ) = anisoBS_mayerCoeff n K) ∧
      ∀ h : ℝ, pressure (K ∘ σ) h = pressure K h :=
  ⟨fun n ↦ anisoBS_mayerCoeff_perm σ K n, fun h ↦ anisoBS_pressure_perm σ K h⟩

end Ising3D
