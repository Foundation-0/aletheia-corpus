import Ising.Shared.Pressure.Convergence.PressureExists
import Ising.Shared.Foundations.BondsDensity
import Ising.Shared.Lattice.Series.HTIdentity

/-!
# Elementary two-sided bounds on the isotropic pressure

`3K ≤ ψ(K) ≤ 3K + log (1 + e^{-6K})`: the lower bound from the all-plus configuration, the upper
bound from convexity of `exp` (one direction at a time) and the exactly solvable model with
bonds in a single direction.
-/

open Filter Topology

namespace Ising3D

/-- The all-plus configuration bounds the isotropic zero-field partition function from below. -/
theorem exp_mul_card_bonds_le_partitionFn (Λ : Finset Site) (K : ℝ) :
    Real.exp (K * (bonds Λ).card) ≤ partitionFn Λ (fun _ ↦ K) 0 := by
  have h : boltzmann Λ (fun _ ↦ K) 0 ∅ = Real.exp (K * (bonds Λ).card) := by
    simp [boltzmann, spin, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← h, partitionFn]
  exact Finset.single_le_sum (fun S _ ↦ (Real.exp_pos _).le) (Finset.empty_mem_powerset Λ)

/-- Convexity of `exp`: the isotropic Boltzmann weight is at most the average of the weights of
the three one-directional models with coupling `3K`. -/
theorem boltzmann_le_sum_dir (Λ : Finset Site) (K : ℝ) (S : Finset Site) :
    boltzmann Λ (fun _ ↦ K) 0 S ≤
      ∑ d : Fin 3, (1 / 3 : ℝ) • boltzmann Λ (fun e ↦ if e = d then 3 * K else 0) 0 S := by
  have hx : ∑ b ∈ bonds Λ, K * spin S b.1 * spin S (b.1 + unitVec b.2) =
      ∑ d : Fin 3, (1 / 3 : ℝ) • ∑ b ∈ bonds Λ,
        (if b.2 = d then 3 * K else 0) * spin S b.1 * spin S (b.1 + unitVec b.2) := by
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    obtain ⟨y, e⟩ := b
    fin_cases e <;> simp <;> ring
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin 3 ↦ (1 / 3 : ℝ))
    (p := fun d ↦ ∑ b ∈ bonds Λ,
      (if b.2 = d then 3 * K else 0) * spin S b.1 * spin S (b.1 + unitVec b.2))
    (fun _ _ ↦ by norm_num) (by norm_num) (fun _ _ ↦ Set.mem_univ _)
  unfold boltzmann
  simp only [zero_mul, add_zero]
  rw [hx]
  exact hJ

/-- A nonempty set of bonds all in direction `d` is not even: the bond maximising the
`d`-coordinate has an endpoint of degree one. -/
theorem exists_odd_bondDegree_of_dir (Λ : Finset Site) (E : Finset (Site × Fin 3))
    (hE : E ⊆ bonds Λ) (hne : E.Nonempty) (d : Fin 3) (hd : ∀ b ∈ E, b.2 = d) :
    ∃ x ∈ Λ, ¬ Even (bondDegree E x) := by
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image E (fun c ↦ c.1 d) hne
  have hbd := hd b hb
  have hbΛ := hE hb
  simp only [bonds, Finset.mem_filter, Finset.mem_product] at hbΛ
  refine ⟨b.1 + unitVec d, by rw [← hbd]; exact hbΛ.2, ?_⟩
  have h1 : bondDegree E (b.1 + unitVec d) = 1 := by
    rw [bondDegree, Finset.card_eq_one]
    refine ⟨b, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
    · simp [hb, hbd]
    · intro c hc
      rw [Finset.mem_filter] at hc
      obtain ⟨hcE, hc | hc⟩ := hc
      · have := hmax c hcE
        rw [hc] at this
        simp [unitVec] at this
      · rw [hd c hcE] at hc
        exact Prod.ext (add_right_cancel hc) ((hd c hcE).trans hbd.symm)
  rw [h1]
  exact Nat.not_even_one

/-- In a one-directional model only the empty even subgraph contributes to the
high-temperature polynomial. -/
theorem aeval_htPolynomial_dir (Λ : Finset Site) (k : ℝ) (d : Fin 3) :
    MvPolynomial.aeval (fun e ↦ Real.tanh (if e = d then k else 0)) (htPolynomial Λ) = 1 := by
  simp only [htPolynomial, map_sum, map_prod, MvPolynomial.aeval_X]
  rw [Finset.sum_eq_single (∅ : Finset (Site × Fin 3))]
  · simp
  · intro E hE hne
    rw [evenSubgraphs, Finset.mem_filter, Finset.mem_powerset] at hE
    by_cases hd : ∀ b ∈ E, b.2 = d
    · obtain ⟨x, hx, hodd⟩ := exists_odd_bondDegree_of_dir Λ E hE.1
        (Finset.nonempty_of_ne_empty hne) d hd
      exact absurd (hE.2 x hx) hodd
    · push Not at hd
      obtain ⟨b, hb, hbd⟩ := hd
      exact Finset.prod_eq_zero hb (by simp [hbd])
  · intro h
    exfalso
    apply h
    rw [evenSubgraphs, Finset.mem_filter]
    exact ⟨Finset.empty_mem_powerset _, fun x _ ↦ by simp [bondDegree]⟩

/-- A region has at most as many bonds in a fixed direction as sites. -/
theorem card_filter_bonds_le (Λ : Finset Site) (d : Fin 3) :
    ((bonds Λ).filter fun b ↦ b.2 = d).card ≤ Λ.card := by
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro b hb
    simp only [Finset.mem_coe, Finset.mem_filter, bonds, Finset.mem_product] at hb
    exact hb.1.1.1
  · intro b hb c hc h
    simp only [Finset.mem_coe, Finset.mem_filter] at hb hc
    exact Prod.ext h (hb.2.trans hc.2.symm)

/-- The one-directional model with coupling `3K` on a box: `Z ≤ (2 cosh 3K)^N`. -/
theorem partitionFn_dir_le (L : Fin 3 → ℕ) (K : ℝ) (d : Fin 3) :
    partitionFn (box L) (fun e ↦ if e = d then 3 * K else 0) 0 ≤
      (2 * Real.cosh (3 * K)) ^ (box L).card := by
  rw [partitionFn_eq_htPolynomial, aeval_htPolynomial_dir, mul_one, mul_pow]
  have hprod : ∏ b ∈ bonds (box L), Real.cosh (if b.2 = d then 3 * K else 0) =
      Real.cosh (3 * K) ^ ((bonds (box L)).filter fun b ↦ b.2 = d).card := by
    rw [← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  rw [hprod]
  gcongr
  · exact Real.one_le_cosh _
  · exact card_filter_bonds_le _ d

/-- The isotropic zero-field partition function of a box is at most `(2 cosh 3K)^N`. -/
theorem partitionFn_le_two_cosh_pow (L : Fin 3 → ℕ) (K : ℝ) :
    partitionFn (box L) (fun _ ↦ K) 0 ≤ (2 * Real.cosh (3 * K)) ^ (box L).card := by
  calc partitionFn (box L) (fun _ ↦ K) 0
      ≤ ∑ S ∈ (box L).powerset, ∑ d : Fin 3,
          (1 / 3 : ℝ) • boltzmann (box L) (fun e ↦ if e = d then 3 * K else 0) 0 S :=
        Finset.sum_le_sum fun S _ ↦ boltzmann_le_sum_dir _ K S
    _ = ∑ d : Fin 3,
          (1 / 3 : ℝ) • partitionFn (box L) (fun e ↦ if e = d then 3 * K else 0) 0 := by
        rw [Finset.sum_comm]
        simp only [partitionFn, Finset.smul_sum]
    _ ≤ ∑ _d : Fin 3, (1 / 3 : ℝ) • (2 * Real.cosh (3 * K)) ^ (box L).card := by
        gcongr with d
        exact partitionFn_dir_le L K d
    _ = (2 * Real.cosh (3 * K)) ^ (box L).card := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          nsmul_eq_mul]
        ring

/-- `log (2 cosh 3K) = 3K + log (1 + e^{-6K})`. -/
theorem log_two_cosh_three_mul (K : ℝ) :
    Real.log (2 * Real.cosh (3 * K)) = 3 * K + Real.log (1 + Real.exp (-6 * K)) := by
  have e : 3 * K + -6 * K = -(3 * K) := by ring
  have h : 2 * Real.cosh (3 * K) = Real.exp (3 * K) * (1 + Real.exp (-6 * K)) := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add, e]
    ring
  rw [h, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]

/-- Ground-state lower bound for the pressure. -/
theorem three_mul_le_isoPressure (K : ℝ) : 3 * K ≤ isoPressure K := by
  have hlim := tendsto_pressure (fun _ ↦ K) 0
  have hB := tendsto_card_bonds_box_div.const_mul K
  rw [mul_comm]
  refine le_of_tendsto_of_tendsto' hB hlim fun L ↦ ?_
  rw [mul_div_assoc']
  gcongr
  rw [← Real.log_exp (K * _)]
  exact Real.log_le_log (Real.exp_pos _) (exp_mul_card_bonds_le_partitionFn _ K)

/-- Upper bound for the pressure from the one-directional models. -/
theorem isoPressure_le (K : ℝ) : isoPressure K ≤ 3 * K + Real.log (1 + Real.exp (-6 * K)) := by
  rw [← log_two_cosh_three_mul]
  refine le_of_tendsto (tendsto_pressure (fun _ ↦ K) 0) ?_
  filter_upwards [eventually_ge_atTop (fun _ ↦ 1 : Fin 3 → ℕ)] with L hL
  have hN : 0 < ((L 0 * L 1 * L 2 : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.mul_pos (hL 0) (hL 1)) (hL 2))
  have hZ : 0 < partitionFn (box L) (fun _ ↦ K) 0 :=
    (Real.exp_pos _).trans_le (exp_mul_card_bonds_le_partitionFn _ K)
  rw [div_le_iff₀ hN, ← card_box L, mul_comm, ← Real.log_pow]
  exact Real.log_le_log hZ (partitionFn_le_two_cosh_pow L K)

end Ising3D
