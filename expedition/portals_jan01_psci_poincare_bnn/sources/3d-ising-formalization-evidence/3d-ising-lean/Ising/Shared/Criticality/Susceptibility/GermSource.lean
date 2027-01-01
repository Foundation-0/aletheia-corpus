import Ising.Shared.Lattice.Currents.SourceRecursion
import Ising.Shared.Lattice.Series.HTIdentity
import Ising.Shared.Foundations.CriticalPoint

/-!
# The high-temperature identity with sources

For a finite region `Λ` with free boundary, zero field and isotropic coupling `β`, the Gibbs
expectation of a spin product `σ_A = ∏_{x ∈ A} σ_x`, `A ⊆ Λ`, is the ratio

`⟨σ_A⟩_{Λ,β} = W^A_{bonds Λ}(tanh β) / W^∅_{bonds Λ}(tanh β)`

of the source sums of `SourceDefs.lean` (`W_G^A(v) = Σ v^{|E|}` over the `E ⊆ G` whose set of
odd-degree sites is `A`). This is the high-temperature expansion with sources; the case `A = ∅`
of the numerator is `partitionFn_zero_eq_htPolynomial`.
-/

namespace Ising3D

/-- The sites of a sub-bond-set of `bonds Λ` have their odd sites in `Λ`. -/
theorem suscGerm_oddSites_subset (Λ : Finset Site) (E : Finset Bond) (hE : E ⊆ bonds Λ) :
    oddSites E ⊆ Λ := by
  intro x hx
  have hsub : oddSites E ⊆ sitesOf E := Finset.filter_subset _ _
  have hx' := hsub hx
  simp only [sitesOf, Finset.mem_union, Finset.mem_image] at hx'
  rcases hx' with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;>
    · have hb' := hE hb
      simp only [bonds, Finset.mem_filter, Finset.mem_product] at hb'
      simp [hb'.1.1, hb'.2]

/-- For `E ⊆ bonds Λ` and `A ⊆ Λ`: all the exponents `deg_E x + [x ∈ A]`, `x ∈ Λ`, are even iff
the set of odd sites of `E` is `A`. -/
theorem suscGerm_even_iff_oddSites (Λ A : Finset Site) (hA : A ⊆ Λ) (E : Finset Bond)
    (hE : E ⊆ bonds Λ) :
    (∀ x ∈ Λ, Even (bondDegree E x + if x ∈ A then 1 else 0)) ↔ oddSites E = A := by
  have key : ∀ x : Site, Even (bondDegree E x + if x ∈ A then 1 else 0) ↔
      (x ∈ oddSites E ↔ x ∈ A) := by
    intro x
    rw [mem_oddSites]
    by_cases hxA : x ∈ A
    · simp only [hxA, ↓reduceIte, iff_true, Nat.even_add_one, Nat.not_even_iff_odd]
    · simp only [hxA, ↓reduceIte, add_zero, iff_false, Nat.not_odd_iff_even]
  constructor
  · intro h
    ext x
    by_cases hx : x ∈ Λ
    · exact (key x).mp (h x hx)
    · have h1 : x ∉ A := fun h ↦ hx (hA h)
      have h2 : x ∉ oddSites E := fun h ↦ hx (suscGerm_oddSites_subset Λ E hE h)
      simp only [h1, h2]
  · rintro rfl x _
    exact (key x).mpr Iff.rfl

/-- The unnormalised high-temperature expansion with sources: for `A ⊆ Λ`,
`Σ_S σ_A(S) e^{-H(S)} = 2^{|Λ|} (cosh β)^{|bonds Λ|} Σ_{E ⊆ bonds Λ, ∂E = A} (tanh β)^{|E|}`. -/
theorem suscGerm_sum_prod_spin_boltzmann (Λ A : Finset Site) (hA : A ⊆ Λ) (β : ℝ) :
    ∑ S ∈ Λ.powerset, (∏ x ∈ A, spin S x) * boltzmann Λ (fun _ ↦ β) 0 S =
      2 ^ Λ.card * Real.cosh β ^ (bonds Λ).card *
        ∑ E ∈ (bonds Λ).powerset.filter (fun E ↦ oddSites E = A), Real.tanh β ^ E.card := by
  have hB : ∀ S : Finset Site, boltzmann Λ (fun _ ↦ β) 0 S =
      Real.cosh β ^ (bonds Λ).card * ∑ E ∈ (bonds Λ).powerset,
        ∏ b ∈ E, (Real.tanh β * (spin S b.1 * spin S (b.1 + unitVec b.2))) := by
    intro S
    rw [boltzmann, zero_mul, add_zero, Real.exp_sum, ← Finset.prod_one_add,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [mul_assoc, exp_mul_sign]
    rcases spin_eq_one_or_neg_one S b.1 with h1 | h1 <;>
      rcases spin_eq_one_or_neg_one S (b.1 + unitVec b.2) with h2 | h2 <;> simp [h1, h2]
  have hSA : ∀ S : Finset Site,
      ∏ x ∈ A, spin S x = ∏ x ∈ Λ, spin S x ^ (if x ∈ A then 1 else 0) := by
    intro S
    rw [← Finset.prod_subset hA fun x _ hx ↦ by simp only [hx, ↓reduceIte, pow_zero]]
    exact Finset.prod_congr rfl fun x hx ↦ by simp only [hx, ↓reduceIte, pow_one]
  have hE : ∀ E ∈ (bonds Λ).powerset, ∑ S ∈ Λ.powerset, (∏ x ∈ A, spin S x) *
      ∏ b ∈ E, (Real.tanh β * (spin S b.1 * spin S (b.1 + unitVec b.2))) =
        if oddSites E = A then 2 ^ Λ.card * Real.tanh β ^ E.card else 0 := by
    intro E hE
    rw [Finset.mem_powerset] at hE
    have hS : ∀ S : Finset Site, (∏ x ∈ A, spin S x) *
        ∏ b ∈ E, (Real.tanh β * (spin S b.1 * spin S (b.1 + unitVec b.2))) =
          Real.tanh β ^ E.card *
            ∏ x ∈ Λ, spin S x ^ (bondDegree E x + if x ∈ A then 1 else 0) := fun S ↦ by
      rw [Finset.prod_mul_distrib, prod_bond_spins_eq Λ E hE, Finset.prod_const, hSA S]
      simp_rw [pow_add, Finset.prod_mul_distrib]
      ring
    simp_rw [hS, ← Finset.mul_sum, sum_powerset_prod_spin_pow,
      suscGerm_even_iff_oddSites Λ A hA E hE]
    split_ifs <;> ring
  simp_rw [hB, mul_left_comm _ (Real.cosh β ^ (bonds Λ).card), Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun E hE' ↦ by rw [hE E hE'], ← Finset.sum_filter]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **High-temperature identity with sources.** For `A ⊆ Λ`,
`⟨σ_A⟩_{Λ,β} = W^A_{bonds Λ}(tanh β) / W^∅_{bonds Λ}(tanh β)`. -/
theorem suscGerm_gibbs_eq_sourceSum (Λ A : Finset Site) (hA : A ⊆ Λ) (β : ℝ) :
    ((gibbs Λ (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A, spin S x) : ℝ) : ℂ) =
      sourceSum (bonds Λ) A (Real.tanh β : ℂ) / sourceSum (bonds Λ) ∅ (Real.tanh β : ℂ) := by
  have hZ : partitionFn Λ (fun _ ↦ β) 0 =
      ∑ S ∈ Λ.powerset, (∏ x ∈ (∅ : Finset Site), spin S x) * boltzmann Λ (fun _ ↦ β) 0 S := by
    simp only [partitionFn, Finset.prod_empty, one_mul]
  have hc : (2 : ℝ) ^ Λ.card * Real.cosh β ^ (bonds Λ).card ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (Real.cosh_pos β).ne')
  rw [gibbs, hZ, suscGerm_sum_prod_spin_boltzmann Λ A hA β,
    suscGerm_sum_prod_spin_boltzmann Λ ∅ (Finset.empty_subset Λ) β, mul_div_mul_left _ _ hc,
    sourceSum, sourceSum]
  push_cast
  rfl

end Ising3D
