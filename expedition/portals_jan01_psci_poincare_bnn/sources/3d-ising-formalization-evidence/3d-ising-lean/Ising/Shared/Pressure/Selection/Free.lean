import Ising.Shared.Pressure.Selection.Geometry

/-!
# The finite structural selector, stage F3: the free-state witness

The marginal on `Ω_R` of the free infinite-volume state is a feasible witness with energy
`U(K)` (`fss_freeMarginal_mem`).

* `fss_free_indicator`: the indicator of `S' ∩ Ω = S` is the normalised sum over `A ⊆ Ω` of
  the spin products `σ_A(S) σ_A(S')`; hence the cube expectations of the indicator converge
  (`fss_free_tendsto`) and `fss_freeMarginal` is a genuine limit.
* `fss_free_sum_gibbs`, `fss_free_tendsto_sum`: the mixture `Σ_S μ(S) c(S)` is the limit of the
  cube expectations of `c(S' ∩ Ω)`; total mass (`fss_free_sum_eq_one`) and the bond means
  (`fss_free_mean`) follow, the latter with translation invariance of the free state.
* `fss_free_balance_fin`, `fss_free_balance`: the local Ising balance, exact in every cube
  containing `Ω_R`, passes to the limit.
-/

open Filter Topology MeasureTheory

namespace Ising3D

/-! ### Finite-volume expectations: elementary linearity -/

/-- Constants factor out of finite-volume expectations. -/
theorem fss_free_gibbs_const_mul (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) (c : ℝ)
    (A : Finset Site → ℝ) : gibbs Λ K h (fun S ↦ c * A S) = c * gibbs Λ K h A := by
  simp only [gibbs, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

/-- The finite-volume expectation of a nonnegative observable is nonnegative. -/
theorem fss_free_gibbs_nonneg (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) {A : Finset Site → ℝ}
    (hA : ∀ S, 0 ≤ A S) : 0 ≤ gibbs Λ K h A :=
  div_nonneg (Finset.sum_nonneg fun S _ ↦ mul_nonneg (hA S) (Real.exp_pos _).le)
    (partitionFn_pos Λ K h).le

/-- The finite-volume expectation of the constant `1` is `1`. -/
theorem fss_free_gibbs_one (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) :
    gibbs Λ K h (fun _ ↦ 1) = 1 := by
  simp only [gibbs, one_mul]
  exact div_self (partitionFn_pos Λ K h).ne'

/-! ### The indicator of a configuration on `Ω` -/

/-- If `T ∩ Ω = S`, the spins of `T` and `S` agree on `Ω`. -/
theorem fss_free_spin_eq {Ω S T : Finset Site} (h : T ∩ Ω = S) {y : Site} (hy : y ∈ Ω) :
    spin T y = spin S y := by
  subst h
  simp [spin, hy]

/-- **Indicator expansion.** For `S ⊆ Ω`, the indicator of `S' ∩ Ω = S` is
`2^{-|Ω|} Σ_{A ⊆ Ω} σ_A(S) σ_A(S')`. -/
theorem fss_free_indicator (Ω S S' : Finset Site) (hS : S ⊆ Ω) :
    (if S' ∩ Ω = S then (1 : ℝ) else 0) =
      1 / 2 ^ Ω.card * ∑ A ∈ Ω.powerset, (∏ x ∈ A, spin S x) * ∏ x ∈ A, spin S' x := by
  have hexp : ∑ A ∈ Ω.powerset, (∏ x ∈ A, spin S x) * ∏ x ∈ A, spin S' x =
      ∏ x ∈ Ω, (1 + spin S x * spin S' x) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun A _ ↦ Finset.prod_mul_distrib.symm
  rw [hexp]
  split_ifs with h
  · have h2 : ∀ x ∈ Ω, 1 + spin S x * spin S' x = 2 := by
      intro x hx
      rw [← fss_free_spin_eq h hx]
      rcases spin_eq_one_or_neg_one S' x with h1 | h1 <;> rw [h1] <;> norm_num
    rw [Finset.prod_congr rfl h2, Finset.prod_const]
    field_simp
  · have hex : ∃ x ∈ Ω, ¬ (x ∈ S ↔ x ∈ S') := by
      by_contra hcon
      push Not at hcon
      apply h
      ext x
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hx', hxΩ⟩
        exact (hcon x hxΩ).2 hx'
      · intro hx
        exact ⟨(hcon x (hS hx)).1 hx, hS hx⟩
    obtain ⟨x, hxΩ, hx⟩ := hex
    have hz : 1 + spin S x * spin S' x = 0 := by
      by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ S' <;> simp [spin, h1, h2] at hx ⊢
    rw [Finset.prod_eq_zero hxΩ hz, mul_zero]

/-- Summing an observable of `S ⊆ Ω` against the indicators of `S' ∩ Ω = S` evaluates it at
`S' ∩ Ω`. -/
theorem fss_free_sum_indicator (Ω : Finset Site) (c : Finset Site → ℝ) (S' : Finset Site) :
    ∑ S ∈ Ω.powerset, (if S' ∩ Ω = S then (1 : ℝ) else 0) * c S = c (S' ∩ Ω) := by
  rw [Finset.sum_eq_single (S' ∩ Ω)]
  · simp
  · intro S _ hne
    simp [Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_powerset.2 Finset.inter_subset_right) h

/-- The mixture of the finite-volume probabilities of the configurations of `Ω` against an
observable `c` is the expectation of `c (S' ∩ Ω)`. -/
theorem fss_free_sum_gibbs (Λ Ω : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) (c : Finset Site → ℝ) :
    ∑ S ∈ Ω.powerset, gibbs Λ K h (fun S' ↦ if S' ∩ Ω = S then 1 else 0) * c S =
      gibbs Λ K h (fun S' ↦ c (S' ∩ Ω)) := by
  have hfun : (fun S' : Finset Site ↦ c (S' ∩ Ω)) =
      fun S' ↦ ∑ S ∈ Ω.powerset, c S * (if S' ∩ Ω = S then (1 : ℝ) else 0) := by
    funext S'
    rw [← fss_free_sum_indicator Ω c S']
    exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
  rw [hfun, gibbs_finset_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fss_free_gibbs_const_mul, mul_comm]

/-! ### The free-state marginal as a limit -/

/-- For `K ≥ 0` and `S ⊆ Ω_R`, the probabilities in the centred cubes that the minus set meets
`Ω_R` in `S` converge to `fss_freeMarginal R K S`. -/
theorem fss_free_tendsto {R : ℕ} {K : ℝ} (hK : 0 ≤ K) {S : Finset Site}
    (hS : S ⊆ fss_omega R) :
    Tendsto (fun n : ℕ ↦ gibbs (cube n) (fun _ ↦ K) 0
        (fun S' ↦ if S' ∩ fss_omega R = S then 1 else 0)) atTop
      (𝓝 (fss_freeMarginal R K S)) := by
  have hfun : (fun S' : Finset Site ↦ if S' ∩ fss_omega R = S then (1 : ℝ) else 0) =
      fun S' ↦ ∑ A ∈ (fss_omega R).powerset,
        1 / 2 ^ (fss_omega R).card * (∏ x ∈ A, spin S x) * ∏ x ∈ A, spin S' x := by
    funext S'
    rw [fss_free_indicator _ _ _ hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by ring
  have hlim := tendsto_gibbs_cube_finset_sum K (fss_omega R).powerset
    (fun A S' ↦ 1 / 2 ^ (fss_omega R).card * (∏ x ∈ A, spin S x) * ∏ x ∈ A, spin S' x)
    (fun A ↦ 1 / 2 ^ (fss_omega R).card * (∏ x ∈ A, spin S x) *
      gibbsInf K (fun S' ↦ ∏ x ∈ A, spin S' x))
    (fun A _ ↦ by
      simp only [fss_free_gibbs_const_mul]
      exact (tendsto_gibbs_cube K hK A).const_mul _)
  rw [← hfun] at hlim
  have hval : fss_freeMarginal R K S = ∑ A ∈ (fss_omega R).powerset,
      1 / 2 ^ (fss_omega R).card * (∏ x ∈ A, spin S x) *
        gibbsInf K (fun S' ↦ ∏ x ∈ A, spin S' x) := by
    unfold fss_freeMarginal
    simp only [hS, ↓reduceIte]
    exact hlim.limUnder_eq
  rw [hval]
  exact hlim

/-- The free-state marginal vanishes off the configurations of `Ω_R`. -/
theorem fss_free_eq_zero {R : ℕ} (K : ℝ) {S : Finset Site} (hS : ¬ S ⊆ fss_omega R) :
    fss_freeMarginal R K S = 0 := by
  unfold fss_freeMarginal
  simp only [hS, ↓reduceIte]

/-- The free-state marginal is nonnegative. -/
theorem fss_free_nonneg {R : ℕ} {K : ℝ} (hK : 0 ≤ K) (S : Finset Site) :
    0 ≤ fss_freeMarginal R K S := by
  by_cases hS : S ⊆ fss_omega R
  · refine ge_of_tendsto' (fss_free_tendsto hK hS) fun n ↦ fss_free_gibbs_nonneg _ _ _ fun S' ↦ ?_
    split_ifs <;> norm_num
  · rw [fss_free_eq_zero K hS]

/-- The mixture `Σ_S μ(S) c(S)` of the free-state marginal against an observable `c` is the
limit of the cube expectations of `c (S' ∩ Ω_R)`. -/
theorem fss_free_tendsto_sum {R : ℕ} {K : ℝ} (hK : 0 ≤ K) (c : Finset Site → ℝ) :
    Tendsto (fun n : ℕ ↦ gibbs (cube n) (fun _ ↦ K) 0 (fun S' ↦ c (S' ∩ fss_omega R))) atTop
      (𝓝 (∑ S ∈ (fss_omega R).powerset, fss_freeMarginal R K S * c S)) := by
  have h := tendsto_finsetSum (fss_omega R).powerset fun S hS ↦
    (fss_free_tendsto hK (Finset.mem_powerset.1 hS)).mul_const (c S)
  exact h.congr fun n ↦ fss_free_sum_gibbs _ _ _ _ c

/-- The free-state marginal has total mass `1`. -/
theorem fss_free_sum_eq_one {R : ℕ} {K : ℝ} (hK : 0 ≤ K) :
    ∑ S ∈ (fss_omega R).powerset, fss_freeMarginal R K S = 1 := by
  have h := fss_free_tendsto_sum (R := R) hK (fun _ ↦ 1)
  simp only [fss_free_gibbs_one, mul_one] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The bond means of the free-state marginal are the nearest-neighbour correlations of the free
infinite-volume state (translation invariant, so independent of the position of the bond). -/
theorem fss_free_mean {R : ℕ} {K : ℝ} (hK : 0 ≤ K) {b : Bond} (hb : b ∈ fss_bonds R) :
    fss_mean R (fss_freeMarginal R K) b =
      gibbsInf K (fun S ↦ ∏ y ∈ ({0, unitVec b.2} : Finset Site), spin S y) := by
  obtain ⟨h1, h2⟩ := fss_bonds_ends hb
  have hc : (fun S' : Finset Site ↦ bondSpin b (S' ∩ fss_omega R)) = bondSpin b := by
    funext S'
    exact fss_bondSpin_congr (by simp [h1]) (by simp [h2])
  have h := fss_free_tendsto_sum (R := R) hK (bondSpin b)
  rw [hc] at h
  have h' : Tendsto (fun n : ℕ ↦ gibbs (cube n) (fun _ ↦ K) 0 (bondSpin b)) atTop
      (𝓝 (gibbsInf K (fun S ↦ ∏ y ∈ ({0, unitVec b.2} : Finset Site), spin S y))) := by
    rw [← gibbsInf_image_add K hK _ b.1, show b = (b.1, b.2) from rfl, bondSpin_eq_prod_image]
    exact tendsto_gibbs_cube K hK _
  exact tendsto_nhds_unique h h'

/-! ### The local Ising balance -/

/-- Flipping an interior site commutes with the restriction to `Ω`. -/
theorem fss_free_symmDiff_inter (T Ω : Finset Site) {x : Site} (hx : x ∈ Ω) :
    symmDiff T {x} ∩ Ω = symmDiff (T ∩ Ω) {x} := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_singleton]
  by_cases hy : y = x
  · subst hy
    tauto
  · tauto

/-- **Balance at finite volume.** In a cube containing `Ω_R`, flipping an interior site `x`
multiplies the probability of a configuration `S` of `Ω_R` by the local Ising factor. -/
theorem fss_free_balance_fin {R : ℕ} (K : ℝ) {n : ℕ} (hn : fss_omega R ⊆ cube n) {x : Site}
    (hx : x ∈ cube (R - 1)) (S : Finset Site) :
    gibbs (cube n) (fun _ ↦ K) 0
        (fun S' ↦ if S' ∩ fss_omega R = symmDiff S {x} then 1 else 0) =
      Real.exp (-2 * K * spin S x *
          ∑ d : Fin 3, (spin S (x + unitVec d) + spin S (x - unitVec d))) *
        gibbs (cube n) (fun _ ↦ K) 0 (fun S' ↦ if S' ∩ fss_omega R = S then 1 else 0) := by
  have hxΩ : x ∈ fss_omega R := fss_cube_subset_omega R hx
  have hE : ∀ d : Fin 3, (x, d) ∈ bonds (cube n) ∧ (x - unitVec d, d) ∈ bonds (cube n) := by
    intro d
    constructor
    · exact mem_bonds_iff.2 ⟨hn hxΩ, hn (fss_add_mem_omega hx d)⟩
    · exact mem_bonds_iff.2 ⟨hn (fss_sub_mem_omega hx d), by simpa using hn hxΩ⟩
  unfold gibbs
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_nbij' (fun T ↦ symmDiff T {x}) (fun T ↦ symmDiff T {x}) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    exact Finset.symmDiff_subset_union.trans
      (Finset.union_subset hT (Finset.singleton_subset_iff.2 (hn hxΩ)))
  · intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    exact Finset.symmDiff_subset_union.trans
      (Finset.union_subset hT (Finset.singleton_subset_iff.2 (hn hxΩ)))
  · intro T _
    exact symmDiff_symmDiff_cancel_right _ _
  · intro T _
    exact symmDiff_symmDiff_cancel_right _ _
  · intro T _
    beta_reduce
    rw [fss_free_symmDiff_inter T _ hxΩ]
    by_cases hT : T ∩ fss_omega R = S
    · simp only [hT, ↓reduceIte, one_mul]
      rw [boltzmann_iso_zero_field_eq_exp, boltzmann_iso_zero_field_eq_exp,
        fss_sum_bondSpin_flip _ x hE T, ← Real.exp_add]
      simp only [fss_free_spin_eq hT hxΩ, fss_free_spin_eq hT (fss_add_mem_omega hx _),
        fss_free_spin_eq hT (fss_sub_mem_omega hx _)]
      congr 1
      ring
    · have hT' : ¬ symmDiff (T ∩ fss_omega R) {x} = symmDiff S {x} := fun h ↦
        hT (symmDiff_left_inj.1 h)
      simp only [hT, hT', ↓reduceIte, zero_mul, mul_zero]

/-- **Balance in infinite volume.** The free-state marginal satisfies the local Ising balance at
every interior site (`Ω_R` lies in some centred cube, here `cube m`). -/
theorem fss_free_balance {R m : ℕ} (hm : fss_omega R ⊆ cube m) {K : ℝ} (hK : 0 ≤ K) {x : Site}
    (hx : x ∈ cube (R - 1)) {S : Finset Site} (hS : S ⊆ fss_omega R) :
    fss_freeMarginal R K (symmDiff S {x}) =
      Real.exp (-2 * K * spin S x *
          ∑ d : Fin 3, (spin S (x + unitVec d) + spin S (x - unitVec d))) *
        fss_freeMarginal R K S := by
  have hS' : symmDiff S {x} ⊆ fss_omega R :=
    Finset.symmDiff_subset_union.trans
      (Finset.union_subset hS (Finset.singleton_subset_iff.2 (fss_cube_subset_omega R hx)))
  refine tendsto_nhds_unique_of_eventuallyEq (fss_free_tendsto hK hS')
    ((fss_free_tendsto hK hS).const_mul _) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact fss_free_balance_fin K (hm.trans (cube_subset_cube hn)) hx S

/-! ### The free-state witness -/

/-- **(B) The free-state witness.** For `R ≥ 1` and `K ≥ 0` the free-state marginal is feasible
and its energy is the infinite-volume energy density `U(K)`. -/
theorem fss_freeMarginal_mem {R : ℕ} (hR : 1 ≤ R) {K : ℝ} (hK : 0 ≤ K) :
    fss_freeMarginal R K ∈ fss_feasible R K ∧
      fss_obj R (fss_freeMarginal R K) = zeroField_U K := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro S hS
    exact fss_free_eq_zero K fun h ↦ hS (Finset.mem_powerset.2 h)
  · intro S _
    exact fss_free_nonneg hK S
  · exact fss_free_sum_eq_one hK
  · intro x hx S hS
    exact fss_free_balance (fss_omega_subset_cube hR) hK hx (Finset.mem_powerset.1 hS)
  · intro b hb
    rw [fss_free_mean hK hb, fss_free_mean hK (fss_zero_bond_mem R b.2)]
  · unfold fss_obj
    rw [zeroField_U, gibbsInf_energyAt_zero_eq_sum hK]
    exact Finset.sum_congr rfl fun d _ ↦ fss_free_mean hK (fss_zero_bond_mem R d)

end Ising3D
