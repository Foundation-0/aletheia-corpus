import Ising.Shared.Lattice.SiteFields.Definitions
import Ising.Shared.Foundations.CriticalPoint

/-!
# Bridge: the nearest-neighbour model on `ℤ³` as a site-field model

`siteField_latticeCoupling β` is the nearest-neighbour coupling of `ℤ³` as a function on ordered
pairs: `β` on the pairs `(x, x + e_d)` and `0` elsewhere, so each bond is counted once and the
field exerted by a spin at `y` is `β` on the six neighbours of `y`
(`siteField_link_latticeCoupling`).

* `siteField_latticeCoupling_gibbs` (**bridge**): for every finite `Λ ⊆ ℤ³` and every observable,
  the library's zero-field free-boundary expectation `gibbs Λ (fun _ ↦ β) 0 A` equals
  `siteField_gibbs Λ (siteField_latticeCoupling β) 0 A`.
-/

namespace Ising3D

noncomputable section

/-- The nearest-neighbour coupling `β` of `ℤ³` on ordered pairs: `β` at `(x, x + e_d)`. -/
def siteField_latticeCoupling (β : ℝ) (x y : Site) : ℝ :=
  if ∃ d : Fin 3, y = x + unitVec d then β else 0

/-- The lattice coupling is nonnegative for `β ≥ 0`. -/
theorem siteField_latticeCoupling_nonneg {β : ℝ} (hβ : 0 ≤ β) (x y : Site) :
    0 ≤ siteField_latticeCoupling β x y := by
  unfold siteField_latticeCoupling
  split_ifs
  · exact hβ
  · exact le_rfl

/-- The unit vectors are distinct: `d ↦ x + e_d` is injective. -/
theorem siteField_add_unitVec_injective (x : Site) :
    Function.Injective fun d : Fin 3 ↦ x + unitVec d := by
  intro d d' h
  by_contra hne
  have h' := congrFun (add_left_cancel h) d
  simp [unitVec, hne] at h'

/-- No site is both a forward and a backward neighbour of another one. -/
theorem siteField_not_forward_and_backward {x y : Site} (h1 : ∃ d : Fin 3, x = y + unitVec d)
    (h2 : ∃ d : Fin 3, y = x + unitVec d) : False := by
  obtain ⟨d, hd⟩ := h1
  obtain ⟨d', hd'⟩ := h2
  have h := congrFun hd d
  have h' := congrFun hd' d
  by_cases hdd : d = d'
  · subst hdd
    simp only [unitVec, Pi.add_apply, Pi.single_eq_same] at h h'
    omega
  · simp only [unitVec, Pi.add_apply, Pi.single_eq_same, Pi.single_apply, hdd, ↓reduceIte,
      add_zero] at h h'
    omega

/-- The field exerted by a spin at `y` in the lattice model: `β` on the nearest neighbours of
`y` and `0` elsewhere. -/
theorem siteField_link_latticeCoupling (β : ℝ) (y x : Site) :
    siteField_link (siteField_latticeCoupling β) y x =
      if (∃ d : Fin 3, x = y + unitVec d) ∨ ∃ d : Fin 3, y = x + unitVec d then β else 0 := by
  unfold siteField_link siteField_latticeCoupling
  by_cases h1 : ∃ d : Fin 3, x = y + unitVec d
  · have h2 : ¬ ∃ d : Fin 3, y = x + unitVec d := fun h2 ↦
      siteField_not_forward_and_backward h1 h2
    simp [h1, h2]
  · by_cases h2 : ∃ d : Fin 3, y = x + unitVec d <;> simp [h1, h2]

/-- The pair energy of the lattice coupling at a fixed first site is a sum over directions. -/
theorem siteField_latticeCoupling_sum (Λ : Finset Site) (β : ℝ) (S : Finset Site) (x : Site) :
    ∑ y ∈ Λ, siteField_latticeCoupling β x y * (spin S x * spin S y) =
      ∑ d : Fin 3,
        if x + unitVec d ∈ Λ then β * spin S x * spin S (x + unitVec d) else 0 := by
  simp only [siteField_latticeCoupling, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun d _ ↦ x + unitVec d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hd).2, d, rfl⟩
  · intro d _ d' _ h
    exact siteField_add_unitVec_injective x h
  · intro y hy
    obtain ⟨hyΛ, d, rfl⟩ := Finset.mem_filter.1 hy
    exact ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, hyΛ⟩, rfl⟩
  · intro d _
    ring

/-- At zero field the site-field energy of the lattice coupling is the bond energy of the
library's Boltzmann weight. -/
theorem siteField_latticeCoupling_energy (Λ : Finset Site) (β : ℝ) (S : Finset Site) :
    siteField_energy Λ (siteField_latticeCoupling β) 0 S =
      ∑ b ∈ bonds Λ, β * spin S b.1 * spin S (b.1 + unitVec b.2) := by
  unfold siteField_energy bonds
  rw [Finset.sum_filter, Finset.sum_product]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun x _ ↦ siteField_latticeCoupling_sum Λ β S x

/-- At zero field the site-field weight of the lattice coupling is the library's Boltzmann
weight. -/
theorem siteField_latticeCoupling_weight (Λ : Finset Site) (β : ℝ) (S : Finset Site) :
    siteField_weight Λ (siteField_latticeCoupling β) 0 S = boltzmann Λ (fun _ ↦ β) 0 S := by
  rw [siteField_weight, siteField_latticeCoupling_energy, boltzmann, zero_mul, add_zero]

/-- **Bridge.** The zero-field, free-boundary, isotropic Gibbs state of the library on a finite
region `Λ ⊆ ℤ³` is the site-field Gibbs state of the lattice coupling at zero field. -/
theorem siteField_latticeCoupling_gibbs (Λ : Finset Site) (β : ℝ) (A : Finset Site → ℝ) :
    gibbs Λ (fun _ ↦ β) 0 A = siteField_gibbs Λ (siteField_latticeCoupling β) 0 A := by
  simp only [gibbs, partitionFn, siteField_gibbs, siteField_sum, siteField_partition,
    siteField_latticeCoupling_weight]

end

end Ising3D
