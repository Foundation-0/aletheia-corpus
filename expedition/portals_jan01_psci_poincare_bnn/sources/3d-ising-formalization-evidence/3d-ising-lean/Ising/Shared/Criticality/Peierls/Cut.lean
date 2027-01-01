import Ising.Shared.Lattice.GibbsStates.GibbsBetaMono

/-!
# Peierls argument, part 1: edge boundaries and the flip bound

For a region `Λ` and a set `A` of sites, `peierlsCut Λ A` is the edge boundary of `A` inside `Λ`:
the bonds of `Λ` with exactly one end in `A`. The set of *disagreeing* bonds of a configuration
(given by its set `S` of minus spins) is `peierlsCut Λ S`, and the zero-field isotropic Boltzmann
weight is `exp (β (|bonds Λ| - 2 |peierlsCut Λ S|))` (`peierls_boltzmann_eq`).

Flipping the spins of `A` replaces the disagreement set by its symmetric difference with
`peierlsCut Λ A` (`peierlsCut_symmDiff`); hence the configurations in which every bond of
`peierlsCut Λ A` disagrees have total weight at most `exp (-2 β |peierlsCut Λ A|)` times the
partition function (`peierls_flip_bound`).
-/

namespace Ising3D

/-- The edge boundary of `A` inside `Λ`: the bonds of `Λ` with exactly one end in `A`. -/
def peierlsCut (Λ A : Finset Site) : Finset (Site × Fin 3) :=
  (bonds Λ).filter fun b ↦ ¬ (b.1 ∈ A ↔ b.1 + unitVec b.2 ∈ A)

/-- Membership in an edge boundary. -/
theorem mem_peierlsCut {Λ A : Finset Site} {b : Site × Fin 3} :
    b ∈ peierlsCut Λ A ↔ b ∈ bonds Λ ∧ ¬ (b.1 ∈ A ↔ b.1 + unitVec b.2 ∈ A) := by
  simp [peierlsCut]

/-- An edge boundary inside `Λ` consists of bonds of `Λ`. -/
theorem peierlsCut_subset_bonds (Λ A : Finset Site) : peierlsCut Λ A ⊆ bonds Λ :=
  Finset.filter_subset _ _

/-- The edge boundary of a symmetric difference is the symmetric difference of the edge
boundaries. -/
theorem peierlsCut_symmDiff (Λ S A : Finset Site) :
    peierlsCut Λ (symmDiff S A) = symmDiff (peierlsCut Λ S) (peierlsCut Λ A) := by
  ext b
  simp only [mem_peierlsCut, Finset.mem_symmDiff]
  tauto

/-- If the edge boundary of `A` is contained in that of `S`, flipping `A` removes it. -/
theorem peierlsCut_symmDiff_of_subset {Λ S A : Finset Site}
    (h : peierlsCut Λ A ⊆ peierlsCut Λ S) :
    peierlsCut Λ (symmDiff S A) = peierlsCut Λ S \ peierlsCut Λ A := by
  rw [peierlsCut_symmDiff]
  ext b
  simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
  constructor
  · rintro (h1 | h1)
    · exact h1
    · exact absurd (h h1.1) h1.2
  · exact fun h1 ↦ Or.inl h1

/-- The zero-field isotropic Boltzmann weight in terms of the number of disagreeing bonds. -/
theorem peierls_boltzmann_eq (Λ : Finset Site) (β : ℝ) (S : Finset Site) :
    boltzmann Λ (fun _ ↦ β) 0 S =
      Real.exp (β * ((bonds Λ).card - 2 * (peierlsCut Λ S).card)) := by
  have hterm : ∀ b : Site × Fin 3, β * spin S b.1 * spin S (b.1 + unitVec b.2) =
      β - 2 * β * (if ¬ (b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S) then 1 else 0) := by
    intro b
    by_cases h1 : b.1 ∈ S <;> by_cases h2 : b.1 + unitVec b.2 ∈ S <;>
      simp [spin, h1, h2] <;> ring
  unfold boltzmann
  congr 1
  simp only [hterm, zero_mul, add_zero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_boole, peierlsCut]
  ring

/-- **Energy gain of a flip.** If every bond of the edge boundary of `A` disagrees in the
configuration `S`, flipping `A` multiplies the weight by `exp (2 β |∂A|)`. -/
theorem peierls_boltzmann_symmDiff {Λ S A : Finset Site} (β : ℝ)
    (h : peierlsCut Λ A ⊆ peierlsCut Λ S) :
    boltzmann Λ (fun _ ↦ β) 0 S = Real.exp (-2 * β * (peierlsCut Λ A).card) *
      boltzmann Λ (fun _ ↦ β) 0 (symmDiff S A) := by
  rw [peierls_boltzmann_eq, peierls_boltzmann_eq, peierlsCut_symmDiff_of_subset h,
    Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h), ← Real.exp_add]
  congr 1
  ring

/-- **The flip bound.** For a set `A ⊆ Λ` of sites, the configurations in which every bond of
the edge boundary of `A` disagrees have total weight at most `exp (-2 β |∂A|)` times the
partition function. -/
theorem peierls_flip_bound (Λ A : Finset Site) (hA : A ⊆ Λ) (β : ℝ) :
    ∑ S ∈ Λ.powerset.filter (fun S ↦ peierlsCut Λ A ⊆ peierlsCut Λ S),
        boltzmann Λ (fun _ ↦ β) 0 S ≤
      Real.exp (-2 * β * (peierlsCut Λ A).card) * partitionFn Λ (fun _ ↦ β) 0 := by
  have hpos : ∀ T : Finset Site, 0 ≤ boltzmann Λ (fun _ ↦ β) 0 T := fun T ↦
    (Real.exp_pos _).le
  calc ∑ S ∈ Λ.powerset.filter (fun S ↦ peierlsCut Λ A ⊆ peierlsCut Λ S),
        boltzmann Λ (fun _ ↦ β) 0 S
      = ∑ S ∈ Λ.powerset.filter (fun S ↦ peierlsCut Λ A ⊆ peierlsCut Λ S),
          Real.exp (-2 * β * (peierlsCut Λ A).card) *
            boltzmann Λ (fun _ ↦ β) 0 (symmDiff S A) :=
        Finset.sum_congr rfl fun S hS ↦
          peierls_boltzmann_symmDiff β (Finset.mem_filter.1 hS).2
    _ = Real.exp (-2 * β * (peierlsCut Λ A).card) *
          ∑ S ∈ Λ.powerset.filter (fun S ↦ peierlsCut Λ A ⊆ peierlsCut Λ S),
            boltzmann Λ (fun _ ↦ β) 0 (symmDiff S A) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-2 * β * (peierlsCut Λ A).card) * partitionFn Λ (fun _ ↦ β) 0 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        unfold partitionFn
        refine Finset.sum_le_sum_of_injOn (fun S ↦ symmDiff S A) ?_ ?_ (fun _ _ ↦ le_rfl)
          fun T _ _ ↦ hpos T
        · intro S _ S' _ h
          exact symmDiff_left_injective A h
        · intro T hT
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hT
          rw [Finset.mem_powerset]
          exact Finset.symmDiff_subset_union.trans
            (Finset.union_subset (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1) hA)

end Ising3D
