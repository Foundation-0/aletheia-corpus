import Ising.Shared.Lattice.Series.EvenEnergyCoeff

/-!
# `6 ∣ n a_n`

The three bond directions are exchanged by the cyclic permutation of the coordinates, so the
bond-occupation coefficient at the centre of the symmetric cube does not depend on the direction
of the bond; with the divisibility by four this gives `n a_n ∈ 6ℤ`.
-/

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

/-- Cyclic permutation of the coordinates, `(cycSite x) c = x (c + 2)`; it maps the unit
vector `e_d` to `e_{d+1}`. -/
def cycSite (x : Site) : Site := fun c ↦ x (c + 2)

/-- The action of the cyclic permutation of the coordinates on bonds. -/
def cycBond (b : Bond) : Bond := (cycSite b.1, b.2 + 1)

/-- The cyclic permutation of the coordinates is additive. -/
theorem cycSite_add (x y : Site) : cycSite (x + y) = cycSite x + cycSite y := rfl

/-- The cyclic permutation of the coordinates maps `e_d` to `e_{d+1}`. -/
theorem cycSite_unitVec (d : Fin 3) : cycSite (unitVec d) = unitVec (d + 1) := by
  fin_cases d <;> funext c <;> fin_cases c <;> simp [cycSite, unitVec]

/-- The cyclic permutation of the coordinates has order three on sites. -/
theorem cycSite_three (x : Site) : cycSite (cycSite (cycSite x)) = x := by
  funext c
  fin_cases c <;> rfl

/-- The cyclic permutation of the coordinates is injective on sites. -/
theorem cycSite_injective : Function.Injective cycSite := by
  intro x y h
  rw [← cycSite_three x, ← cycSite_three y, h]

/-- The cyclic permutation of the coordinates is injective on bonds. -/
theorem cycBond_injective : Function.Injective cycBond := by
  rintro ⟨s, d⟩ ⟨t, e⟩ h
  simp only [cycBond, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext (cycSite_injective h.1) h.2

/-- The cyclic permutation of the coordinates is surjective on bonds. -/
theorem cycBond_surjective : Function.Surjective cycBond := by
  rintro ⟨s, d⟩
  refine ⟨(cycSite (cycSite s), d + 2), Prod.ext (cycSite_three s) ?_⟩
  fin_cases d <;> rfl

/-- `cycBond b` meets `cycSite x` if and only if `b` meets `x`. -/
theorem cycBond_meets_iff (b : Bond) (x : Site) :
    ((cycBond b).1 = cycSite x ∨ (cycBond b).1 + unitVec (cycBond b).2 = cycSite x) ↔
      (b.1 = x ∨ b.1 + unitVec b.2 = x) := by
  rw [cycBond, ← cycSite_unitVec, ← cycSite_add, cycSite_injective.eq_iff,
    cycSite_injective.eq_iff]

/-- The degree of `cycSite x` in the permuted bond set is the degree of `x`. -/
theorem bondDegree_image_cycBond (E : Finset Bond) (x : Site) :
    bondDegree (E.image cycBond) (cycSite x) = bondDegree E x := by
  unfold bondDegree
  rw [Finset.filter_image, Finset.card_image_of_injective _ cycBond_injective]
  exact congrArg Finset.card (Finset.filter_congr fun b _ ↦ cycBond_meets_iff b x)

/-- The cyclic permutation of the coordinates preserves evenness of bond sets. -/
theorem isEvenSet_image_cycBond (E : Finset Bond) :
    IsEvenSet (E.image cycBond) ↔ IsEvenSet E := by
  constructor
  · intro h x
    rw [← bondDegree_image_cycBond E x]
    exact h _
  · intro h y
    rw [← cycSite_three y, bondDegree_image_cycBond]
    exact h _

/-- `isoPoly` is invariant under the cyclic permutation of the coordinates. -/
theorem isoPoly_image_cycBond (G : Finset Bond) : isoPoly (G.image cycBond) = isoPoly G := by
  classical
  have hE : evenSubsets (G.image cycBond) = (evenSubsets G).image (Finset.image cycBond) := by
    unfold evenSubsets
    rw [Finset.powerset_image, Finset.filter_image]
    congr 1
    exact Finset.filter_congr fun E _ ↦ isEvenSet_image_cycBond E
  unfold isoPoly
  rw [hE, Finset.sum_image fun E _ F _ h ↦ Finset.image_injective cycBond_injective h]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [Finset.card_image_of_injective _ cycBond_injective]

/-- Invariance of the bond-occupation series under the cyclic permutation of the
coordinates. -/
theorem occSeries_image_cycBond (G : Finset Bond) (e : Bond) :
    occSeries (G.image cycBond) (cycBond e) = occSeries G e := by
  unfold occSeries
  rw [← Finset.image_erase cycBond_injective, isoPoly_image_cycBond, isoPoly_image_cycBond]

/-- The cyclic permutation of the coordinates moves the long side of the cube from the
coordinate `k` to `k + 1`. -/
theorem cycSite_mem_axisCube_iff {k : Fin 3} {R : ℕ} {x : Site} :
    cycSite x ∈ axisCube (k + 1) R ↔ x ∈ axisCube k R := by
  simp only [axisCube, Fintype.mem_piFinset, cycSite]
  constructor
  · intro h c
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    clear h
    fin_cases k <;> fin_cases c <;> simp_all
  · intro h c
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    clear h
    fin_cases k <;> fin_cases c <;> simp_all

/-- The cyclic permutation of the coordinates maps the bonds of `axisCube k R` onto those of
`axisCube (k + 1) R`. -/
theorem image_cycBond_bonds_axisCube (k : Fin 3) (R : ℕ) :
    (bonds (axisCube k R)).image cycBond = bonds (axisCube (k + 1) R) := by
  ext b
  obtain ⟨b, rfl⟩ := cycBond_surjective b
  rw [cycBond_injective.mem_finset_image, mem_bonds_iff, mem_bonds_iff, cycBond,
    ← cycSite_unitVec, ← cycSite_add, cycSite_mem_axisCube_iff, cycSite_mem_axisCube_iff]

/-- The cyclic permutation of the coordinates maps the bond `(0, k)` to `(0, k + 1)`. -/
theorem cycBond_origin (k : Fin 3) : cycBond ((0 : Site), k) = ((0 : Site), k + 1) := rfl

/-- The bond-occupation series at the centre of the symmetric cube does not depend on the
direction of the axis. -/
theorem occSeries_axisCube_add_one (k : Fin 3) (R : ℕ) :
    occSeries (bonds (axisCube (k + 1) R)) ((0 : Site), k + 1) =
      occSeries (bonds (axisCube k R)) ((0 : Site), k) := by
  rw [← image_cycBond_bonds_axisCube, ← cycBond_origin k, occSeries_image_cycBond]

/-- `n a_n` is divisible by `6` for every `n`. -/
theorem exists_int_natCast_mul_coeff_isotropicSeries_eq_six_mul (n : ℕ) :
    ∃ k : ℤ, (n : ℚ) * PowerSeries.coeff n isotropicSeries = 6 * k := by
  have key := two_mul_natCast_mul_coeff_isotropicSeries_eq_sum n
  have h1 : occSeries (bonds (axisCube 1 (2 * n + 2))) ((0 : Site), 1) =
      occSeries (bonds (axisCube 0 (2 * n + 2))) ((0 : Site), 0) :=
    occSeries_axisCube_add_one 0 _
  have h2 : occSeries (bonds (axisCube 2 (2 * n + 2))) ((0 : Site), 2) =
      occSeries (bonds (axisCube 1 (2 * n + 2))) ((0 : Site), 1) :=
    occSeries_axisCube_add_one 1 _
  rw [Fin.sum_univ_three, h2, h1] at key
  obtain ⟨m, hm⟩ := four_dvd_coeff_occSeries_axisCube 0 (2 * n + 2) n
  refine ⟨m, ?_⟩
  rw [hm] at key
  push_cast at key
  linarith

end Ising3D
