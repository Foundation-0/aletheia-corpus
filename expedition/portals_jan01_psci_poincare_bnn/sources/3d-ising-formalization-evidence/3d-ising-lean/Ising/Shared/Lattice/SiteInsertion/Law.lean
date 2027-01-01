import Ising.Shared.Lattice.SiteInsertion.Definitions

/-!
# Site insertion, stage S7: the law of the three marked spins (claim 4)

At zero field the global spin flip preserves the Gibbs weight, so the expectation of a product
of an odd number of spins vanishes. Expanding the indicator of an assignment
`(σ_a, σ_b, σ_c) = (s₁, s₂, s₃)` as `∏ (1 + s_i σ_i) / 8` gives the marginal law of the three
marked spins in `P_R`,

`P(σ_a = s₁, σ_b = s₂, σ_c = s₃) = (1 + r₁₂ s₁s₂ + r₂₃ s₂s₃ + r₃₁ s₃s₁) / 8`

(`siteIns_triple_law`), and `P(σ_a = σ_b = σ_c) = (1 + S_R) / 4` (`siteIns_all_equal`), because
`σ_aσ_b + σ_bσ_c + σ_cσ_a` is `3` when the three spins agree and `-1` otherwise.
-/

open Filter Topology

namespace Ising3D

/-- The Gibbs expectation is additive. -/
theorem siteIns_gibbs_add (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) (A B : Finset Site → ℝ) :
    gibbs Λ K h (fun S ↦ A S + B S) = gibbs Λ K h A + gibbs Λ K h B := by
  simp only [gibbs, add_mul, Finset.sum_add_distrib, add_div]

/-- The Gibbs expectation is homogeneous. -/
theorem siteIns_gibbs_const_mul (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) (c : ℝ)
    (A : Finset Site → ℝ) : gibbs Λ K h (fun S ↦ c * A S) = c * gibbs Λ K h A := by
  simp only [gibbs, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

/-- The Gibbs expectation of the constant `1` is `1`. -/
theorem siteIns_gibbs_one (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) :
    gibbs Λ K h (fun _ ↦ 1) = 1 := by
  simp only [gibbs, one_mul]
  exact div_self (partitionFn_pos Λ K h).ne'

/-- Flipping all the spins of `Λ`: `σ_x(Λ \ S) = -σ_x(S)` for `x ∈ Λ`. -/
theorem siteIns_spin_sdiff (Λ S : Finset Site) {x : Site} (hx : x ∈ Λ) :
    spin (Λ \ S) x = -spin S x := by
  by_cases hS : x ∈ S <;> simp [spin, hS, hx]

/-- At zero field the global spin flip preserves the Boltzmann weight. -/
theorem siteIns_boltzmann_sdiff (Λ : Finset Site) (K : ℝ) (S : Finset Site) :
    boltzmann Λ (fun _ ↦ K) 0 (Λ \ S) = boltzmann Λ (fun _ ↦ K) 0 S := by
  simp only [boltzmann, zero_mul, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [mem_bonds_iff] at hb
  rw [siteIns_spin_sdiff Λ S hb.1, siteIns_spin_sdiff Λ S hb.2]
  ring

/-- **Odd moments vanish.** At zero field the expectation of a product of an odd number of
spins of the region is `0` (global spin flip). -/
theorem siteIns_gibbs_prod_spin_odd (Λ : Finset Site) (K : ℝ) {A : Finset Site} (hA : A ⊆ Λ)
    (hodd : Odd A.card) : gibbs Λ (fun _ ↦ K) 0 (fun S ↦ ∏ x ∈ A, spin S x) = 0 := by
  have hflip : ∑ S ∈ Λ.powerset, (∏ x ∈ A, spin S x) * boltzmann Λ (fun _ ↦ K) 0 S =
      ∑ S ∈ Λ.powerset, (∏ x ∈ A, spin (Λ \ S) x) * boltzmann Λ (fun _ ↦ K) 0 (Λ \ S) := by
    refine Finset.sum_nbij' (fun S ↦ Λ \ S) (fun S ↦ Λ \ S) ?_ ?_ ?_ ?_ ?_
    · intro S _
      exact Finset.mem_powerset.2 Finset.sdiff_subset
    · intro S _
      exact Finset.mem_powerset.2 Finset.sdiff_subset
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
    · intro S hS
      simp only [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)]
  have hneg : ∀ S ∈ Λ.powerset,
      (∏ x ∈ A, spin (Λ \ S) x) * boltzmann Λ (fun _ ↦ K) 0 (Λ \ S) =
        -((∏ x ∈ A, spin S x) * boltzmann Λ (fun _ ↦ K) 0 S) := by
    intro S _
    rw [siteIns_boltzmann_sdiff, Finset.prod_congr rfl fun x hx ↦ siteIns_spin_sdiff Λ S (hA hx),
      Finset.prod_neg, hodd.neg_one_pow]
    ring
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hflip
  have hzero : ∑ S ∈ Λ.powerset, (∏ x ∈ A, spin S x) * boltzmann Λ (fun _ ↦ K) 0 S = 0 := by
    linarith
  rw [gibbs, hzero, zero_div]

/-- A marked spin has zero expectation in `P_R`, `R ≥ 1`. -/
theorem siteIns_gibbs_mark (R : ℕ) (hR : 1 ≤ R) (K : ℝ) (i : Fin 3) :
    gibbs (siteIns_pred R) (fun _ ↦ K) 0 (fun S ↦ spin S (siteIns_mark i)) = 0 := by
  have h := siteIns_gibbs_prod_spin_odd (siteIns_pred R) K
    (A := {siteIns_mark i}) (Finset.singleton_subset_iff.2 (siteIns_mark_mem_pred hR i))
    (by simp)
  simpa only [Finset.prod_singleton] using h

/-- The product of the three marked spins has zero expectation in `P_R`, `R ≥ 1`. -/
theorem siteIns_gibbs_mark_triple (R : ℕ) (hR : 1 ≤ R) (K : ℝ) :
    gibbs (siteIns_pred R) (fun _ ↦ K) 0
      (fun S ↦ spin S (siteIns_mark 0) * spin S (siteIns_mark 1) * spin S (siteIns_mark 2)) =
      0 := by
  have himg : (Finset.univ : Finset (Fin 3)).image siteIns_mark ⊆ siteIns_pred R :=
    siteIns_image_mark_subset_pred hR _
  have hcard : ((Finset.univ : Finset (Fin 3)).image siteIns_mark).card = 3 := by
    rw [Finset.card_image_of_injective _ siteIns_mark_injective]
    simp
  have h := siteIns_gibbs_prod_spin_odd (siteIns_pred R) K himg (by rw [hcard]; decide)
  simpa only [Finset.prod_image fun a _ b _ hab ↦ siteIns_mark_injective hab,
    Fin.prod_univ_three] using h

/-- The expectation of the product of two distinct marked spins is the marked pair
correlation. -/
theorem siteIns_gibbs_mark_pair (R : ℕ) (K : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    gibbs (siteIns_pred R) (fun _ ↦ K) 0
      (fun S ↦ spin S (siteIns_mark i) * spin S (siteIns_mark j)) = siteIns_pairCorr R K i j := by
  unfold siteIns_pairCorr
  congr 1
  funext S
  rw [Finset.prod_pair fun h ↦ hij (siteIns_mark_injective h)]

/-- The indicator of an assignment of three signs is `∏ (1 + s_i σ_i) / 8`. -/
theorem siteIns_indicator_eq (s σ : Fin 3 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    (if ∀ i, σ i = s i then (1 : ℝ) else 0) =
      (1 + s 0 * σ 0) * (1 + s 1 * σ 1) * (1 + s 2 * σ 2) / 8 := by
  have hall : (∀ i, σ i = s i) ↔ σ 0 = s 0 ∧ σ 1 = s 1 ∧ σ 2 = s 2 := by
    constructor
    · exact fun h ↦ ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      exacts [h0, h1, h2]
  simp only [hall]
  rcases hs 0 with a0 | a0 <;> rcases hs 1 with a1 | a1 <;> rcases hs 2 with a2 | a2 <;>
    rcases hσ 0 with b0 | b0 <;> rcases hσ 1 with b1 | b1 <;> rcases hσ 2 with b2 | b2 <;>
    simp only [a0, a1, a2, b0, b1, b2] <;> norm_num

/-- **The marked-triple law (claim 4), finite radius.** For signs `s₁, s₂, s₃ ∈ {±1}`, the
probability in `P_R` that `(σ_a, σ_b, σ_c) = (s₁, s₂, s₃)` is
`(1 + r₁₂ s₁s₂ + r₂₃ s₂s₃ + r₃₁ s₃s₁)/8`. -/
theorem siteIns_triple_law (R : ℕ) (hR : 1 ≤ R) (K : ℝ) (s : Fin 3 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    gibbs (siteIns_pred R) (fun _ ↦ K) 0
        (fun S ↦ if ∀ i, spin S (siteIns_mark i) = s i then 1 else 0) =
      (1 + siteIns_pairCorr R K 0 1 * (s 0 * s 1) + siteIns_pairCorr R K 1 2 * (s 1 * s 2) +
        siteIns_pairCorr R K 2 0 * (s 2 * s 0)) / 8 := by
  have hobs : (fun S : Finset Site ↦
        if ∀ i, spin S (siteIns_mark i) = s i then (1 : ℝ) else 0) =
      fun S ↦ 1 / 8 * 1 + (s 0 / 8 * spin S (siteIns_mark 0) +
        (s 1 / 8 * spin S (siteIns_mark 1) + (s 2 / 8 * spin S (siteIns_mark 2) +
        (s 0 * s 1 / 8 * (spin S (siteIns_mark 0) * spin S (siteIns_mark 1)) +
        (s 1 * s 2 / 8 * (spin S (siteIns_mark 1) * spin S (siteIns_mark 2)) +
        (s 2 * s 0 / 8 * (spin S (siteIns_mark 2) * spin S (siteIns_mark 0)) +
        s 0 * s 1 * s 2 / 8 * (spin S (siteIns_mark 0) * spin S (siteIns_mark 1) *
          spin S (siteIns_mark 2)))))))) := by
    funext S
    rw [siteIns_indicator_eq s (fun i ↦ spin S (siteIns_mark i)) hs fun i ↦
      siteIns_spin_eq_one_or_neg_one S _]
    ring
  rw [hobs]
  simp only [siteIns_gibbs_add, siteIns_gibbs_const_mul, siteIns_gibbs_one,
    siteIns_gibbs_mark R hR, siteIns_gibbs_mark_triple R hR,
    siteIns_gibbs_mark_pair R K (show (0 : Fin 3) ≠ 1 by decide),
    siteIns_gibbs_mark_pair R K (show (1 : Fin 3) ≠ 2 by decide),
    siteIns_gibbs_mark_pair R K (show (2 : Fin 3) ≠ 0 by decide)]
  ring

set_option linter.unusedVariables false in
/-- **Claim 4, the symmetric statistic.** In `P_R`, the probability that the three marked spins
agree is `(1 + S_R)/4`; in the limit, `S = 4 P(all equal) - 1`. (The hypothesis `R ≥ 1` of the
locked statement is not needed for this identity.) -/
theorem siteIns_all_equal (R : ℕ) (hR : 1 ≤ R) (K : ℝ) :
    gibbs (siteIns_pred R) (fun _ ↦ K) 0
        (fun S ↦ if spin S (siteIns_mark 0) = spin S (siteIns_mark 1) ∧
          spin S (siteIns_mark 1) = spin S (siteIns_mark 2) then 1 else 0) =
      (1 + siteIns_S R K) / 4 := by
  have hobs : (fun S : Finset Site ↦
        if spin S (siteIns_mark 0) = spin S (siteIns_mark 1) ∧
          spin S (siteIns_mark 1) = spin S (siteIns_mark 2) then (1 : ℝ) else 0) =
      fun S ↦ 1 / 4 * 1 + (1 / 4 * (spin S (siteIns_mark 0) * spin S (siteIns_mark 1)) +
        (1 / 4 * (spin S (siteIns_mark 1) * spin S (siteIns_mark 2)) +
        1 / 4 * (spin S (siteIns_mark 2) * spin S (siteIns_mark 0)))) := by
    funext S
    rcases siteIns_spin_eq_one_or_neg_one S (siteIns_mark 0) with b0 | b0 <;>
      rcases siteIns_spin_eq_one_or_neg_one S (siteIns_mark 1) with b1 | b1 <;>
      rcases siteIns_spin_eq_one_or_neg_one S (siteIns_mark 2) with b2 | b2 <;>
      simp only [b0, b1, b2] <;> norm_num
  rw [hobs]
  simp only [siteIns_gibbs_add, siteIns_gibbs_const_mul, siteIns_gibbs_one,
    siteIns_gibbs_mark_pair R K (show (0 : Fin 3) ≠ 1 by decide),
    siteIns_gibbs_mark_pair R K (show (1 : Fin 3) ≠ 2 by decide),
    siteIns_gibbs_mark_pair R K (show (2 : Fin 3) ≠ 0 by decide)]
  unfold siteIns_S
  ring

/-- The statistic `T = σ_aσ_b + σ_bσ_c + σ_cσ_a` of three signs takes only the values `3`
(all equal) and `-1` (otherwise). -/
theorem siteIns_pair_statistic (σ : Fin 3 → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    σ 0 * σ 1 + σ 1 * σ 2 + σ 2 * σ 0 = if σ 0 = σ 1 ∧ σ 1 = σ 2 then 3 else -1 := by
  rcases hσ 0 with b0 | b0 <;> rcases hσ 1 with b1 | b1 <;> rcases hσ 2 with b2 | b2 <;>
    simp only [b0, b1, b2] <;> norm_num

end Ising3D
