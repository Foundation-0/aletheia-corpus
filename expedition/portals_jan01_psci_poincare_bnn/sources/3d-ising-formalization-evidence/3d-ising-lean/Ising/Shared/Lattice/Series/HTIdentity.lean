import Ising.Shared.Foundations.GibbsModel

/-!
# The high-temperature identity `Z = 2^N ∏ cosh K · Z^{HT}` (C1 of `Challenge_full.lean`)
-/

namespace Ising3D

/-- A spin is `1` or `-1`. -/
theorem spin_eq_one_or_neg_one {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    spin S x = 1 ∨ spin S x = -1 := by
  unfold spin
  split_ifs <;> simp

/-- For a sign `s = ±1`, `exp (k s) = cosh k · (1 + tanh k · s)`. -/
theorem exp_mul_sign (k s : ℝ) (hs : s = 1 ∨ s = -1) :
    Real.exp (k * s) = Real.cosh k * (1 + Real.tanh k * s) := by
  have hc : Real.cosh k ≠ 0 := (Real.cosh_pos k).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  rcases hs with rfl | rfl
  · field_simp
    rw [Real.cosh_add_sinh]
  · field_simp
    rw [← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- A unit lattice vector is nonzero. -/
theorem unitVec_ne_zero_site (d : Fin 3) : unitVec d ≠ 0 := by
  intro h
  have := congrFun h d
  simp [unitVec] at this

/-- Regrouping the bond product of spins by sites: each bond of `E ⊆ bonds Λ` contributes one
spin factor to each of its two ends. -/
theorem prod_bond_spins_eq (Λ : Finset Site) (E : Finset (Site × Fin 3)) (hE : E ⊆ bonds Λ)
    (S : Finset Site) :
    ∏ b ∈ E, (spin S b.1 * spin S (b.1 + unitVec b.2)) =
      ∏ x ∈ Λ, spin S x ^ bondDegree E x := by
  have key : ∀ x : Site, spin S x ^ bondDegree E x =
      ∏ b ∈ E, ((if b.1 = x then spin S x else 1) *
        (if b.1 + unitVec b.2 = x then spin S x else 1)) := by
    intro x
    rw [bondDegree, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    by_cases h1 : b.1 = x
    · subst h1
      simp [unitVec_ne_zero_site]
    · by_cases h2 : b.1 + unitVec b.2 = x <;> simp [h1, h2]
  simp_rw [key]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  have hb' := hE hb
  simp only [bonds, Finset.mem_filter, Finset.mem_product] at hb'
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.prod_ite_eq]
  simp [hb'.1.1, hb'.2]

/-- Summing a product of spin powers over all configurations. -/
theorem sum_powerset_prod_spin_pow (Λ : Finset Site) (n : Site → ℕ) :
    ∑ S ∈ Λ.powerset, ∏ x ∈ Λ, spin S x ^ n x =
      if ∀ x ∈ Λ, Even (n x) then 2 ^ Λ.card else 0 := by
  have h1 : ∑ S ∈ Λ.powerset, ∏ x ∈ Λ, spin S x ^ n x = ∏ x ∈ Λ, ((-1 : ℝ) ^ n x + 1) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    rw [← Finset.prod_sdiff hS, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun x hx ↦ ?_
      simp [spin, hx]
    · refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_sdiff] at hx
      simp [spin, hx.2]
  rw [h1]
  split_ifs with h
  · have h2 : ∀ x ∈ Λ, (-1 : ℝ) ^ n x + 1 = 2 := fun x hx ↦ by
      rw [(h x hx).neg_one_pow]
      norm_num
    rw [Finset.prod_congr rfl h2, Finset.prod_const]
  · push Not at h
    obtain ⟨x, hx, hodd⟩ := h
    exact Finset.prod_eq_zero hx (by rw [hodd.neg_one_pow]; norm_num)

/-- The high-temperature identity at zero field for an arbitrary finite region `Λ`. -/
theorem partitionFn_zero_eq_htPolynomial (Λ : Finset Site) (K : Fin 3 → ℝ) :
    partitionFn Λ K 0 =
      2 ^ Λ.card * (∏ b ∈ bonds Λ, Real.cosh (K b.2)) *
        MvPolynomial.aeval (fun d ↦ Real.tanh (K d)) (htPolynomial Λ) := by
  have hB : ∀ S : Finset Site, boltzmann Λ K 0 S = (∏ b ∈ bonds Λ, Real.cosh (K b.2)) *
      ∑ E ∈ (bonds Λ).powerset,
        ∏ b ∈ E, (Real.tanh (K b.2) * (spin S b.1 * spin S (b.1 + unitVec b.2))) := by
    intro S
    rw [boltzmann, zero_mul, add_zero, Real.exp_sum, ← Finset.prod_one_add,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [mul_assoc, exp_mul_sign]
    rcases spin_eq_one_or_neg_one S b.1 with h1 | h1 <;>
      rcases spin_eq_one_or_neg_one S (b.1 + unitVec b.2) with h2 | h2 <;> simp [h1, h2]
  have hA : MvPolynomial.aeval (fun d ↦ Real.tanh (K d)) (htPolynomial Λ) =
      ∑ E ∈ evenSubgraphs Λ, ∏ b ∈ E, Real.tanh (K b.2) := by
    simp [htPolynomial, map_sum, map_prod, MvPolynomial.aeval_X]
  have hE : ∀ E ∈ (bonds Λ).powerset, ∑ S ∈ Λ.powerset,
      ∏ b ∈ E, (Real.tanh (K b.2) * (spin S b.1 * spin S (b.1 + unitVec b.2))) =
        if ∀ x ∈ Λ, Even (bondDegree E x) then 2 ^ Λ.card * ∏ b ∈ E, Real.tanh (K b.2)
        else 0 := by
    intro E hE
    rw [Finset.mem_powerset] at hE
    have hS : ∀ S : Finset Site,
        ∏ b ∈ E, (Real.tanh (K b.2) * (spin S b.1 * spin S (b.1 + unitVec b.2))) =
          (∏ b ∈ E, Real.tanh (K b.2)) * ∏ x ∈ Λ, spin S x ^ bondDegree E x := fun S ↦ by
      rw [Finset.prod_mul_distrib, prod_bond_spins_eq Λ E hE]
    simp_rw [hS, ← Finset.mul_sum, sum_powerset_prod_spin_pow]
    split_ifs <;> ring
  rw [hA, partitionFn, Finset.sum_congr rfl fun S _ ↦ hB S, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl hE, ← Finset.sum_filter, ← Finset.mul_sum]
  rw [evenSubgraphs]
  ring

/-- **C1.** `Z_B^{Ising} = 2^N ∏_e cosh K_e · Z_B^{HT}(tanh K)` for the open box `B`. -/
theorem partitionFn_eq_htPolynomial (L : Fin 3 → ℕ) (K : Fin 3 → ℝ) :
    partitionFn (box L) K 0 =
      2 ^ (box L).card * (∏ b ∈ bonds (box L), Real.cosh (K b.2)) *
        MvPolynomial.aeval (fun d ↦ Real.tanh (K d)) (htPolynomial (box L)) :=
  partitionFn_zero_eq_htPolynomial (box L) K

end Ising3D
