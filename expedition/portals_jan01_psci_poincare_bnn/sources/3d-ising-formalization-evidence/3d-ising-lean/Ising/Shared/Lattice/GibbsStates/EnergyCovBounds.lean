import Ising.Shared.Consequences.Correlations.GKSComparison
import Ising.Shared.Foundations.EnergyShells

/-!
# The energy–energy correlation dominates the bond covariance
-/

open Filter Topology

namespace Ising3D

/-- The finite-volume Gibbs expectation is additive over finite sums of observables. -/
theorem gibbs_finset_sum {ι : Type*} (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) (s : Finset ι)
    (f : ι → Finset Site → ℝ) :
    gibbs Λ K h (fun S ↦ ∑ j ∈ s, f j S) = ∑ j ∈ s, gibbs Λ K h (f j) := by
  simp only [gibbs, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- If the cube expectations of finitely many observables converge, so do those of their sum. -/
theorem tendsto_gibbs_cube_finset_sum {ι : Type*} (β : ℝ) (s : Finset ι)
    (f : ι → Finset Site → ℝ) (ℓ : ι → ℝ)
    (hf : ∀ j ∈ s, Tendsto (fun n : ℕ ↦ gibbs (cube n) (fun _ ↦ β) 0 (f j)) atTop (𝓝 (ℓ j))) :
    Tendsto (fun n : ℕ ↦ gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ ∑ j ∈ s, f j S)) atTop
      (𝓝 (∑ j ∈ s, ℓ j)) := by
  simp only [gibbs_finset_sum]
  exact tendsto_finsetSum s hf

/-- If the cube expectations of an observable converge, `gibbsInf` is their limit. -/
theorem gibbsInf_eq_of_tendsto {β ℓ : ℝ} {A : Finset Site → ℝ}
    (h : Tendsto (fun n : ℕ ↦ gibbs (cube n) (fun _ ↦ β) 0 A) atTop (𝓝 ℓ)) :
    gibbsInf β A = ℓ :=
  h.limUnder_eq

/-- The cube expectations of a spin product (over any finite set) converge to `gibbsInf`. -/
theorem tendsto_gibbs_cube_of_eq_prod (β : ℝ) (hβ : 0 ≤ β) {A : Finset Site → ℝ}
    (hA : ∃ T : Finset Site, ∀ S, A S = ∏ y ∈ T, spin S y) :
    Tendsto (fun n : ℕ ↦ gibbs (cube n) (fun _ ↦ β) 0 A) atTop (𝓝 (gibbsInf β A)) := by
  obtain ⟨T, hT⟩ := hA
  have hA : A = fun S ↦ ∏ y ∈ T, spin S y := funext hT
  subst hA
  exact tendsto_gibbs_cube β hβ T

/-- A product of two spins is a spin product over a finite set. -/
theorem exists_prod_spin_pair (p q : Site) :
    ∃ T : Finset Site, ∀ S, spin S p * spin S q = ∏ y ∈ T, spin S y :=
  ⟨symmDiff {p} {q}, fun S ↦ by rw [← prod_spin_mul_prod_spin]; simp⟩

/-- A product of four spins is a spin product over a finite set. -/
theorem exists_prod_spin_pair_mul_pair (p q c c' : Site) :
    ∃ T : Finset Site, ∀ S,
      spin S p * spin S q * (spin S c * spin S c') = ∏ y ∈ T, spin S y :=
  ⟨symmDiff (symmDiff {p} {q}) (symmDiff {c} {c'}), fun S ↦ by
    rw [← prod_spin_mul_prod_spin, ← prod_spin_mul_prod_spin, ← prod_spin_mul_prod_spin]
    simp⟩

/-- Second Griffiths inequality in infinite volume for two pairs of spins. -/
theorem gibbsInf_pair_mul_pair_le (β : ℝ) (hβ : 0 ≤ β) {p q c c' : Site} (hpq : p ≠ q)
    (hcc : c ≠ c') :
    gibbsInf β (fun S ↦ spin S p * spin S q) * gibbsInf β (fun S ↦ spin S c * spin S c') ≤
      gibbsInf β (fun S ↦ spin S p * spin S q * (spin S c * spin S c')) := by
  obtain ⟨n₀, hn₀⟩ := exists_subset_cube {p, q, c, c'}
  have t1 := tendsto_gibbs_cube_of_eq_prod β hβ (exists_prod_spin_pair p q)
  have t2 := tendsto_gibbs_cube_of_eq_prod β hβ (exists_prod_spin_pair c c')
  have t3 := tendsto_gibbs_cube_of_eq_prod β hβ (exists_prod_spin_pair_mul_pair p q c c')
  refine le_of_tendsto_of_tendsto (t1.mul t2) t3 ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hsub : ∀ y ∈ ({p, q, c, c'} : Finset Site), y ∈ cube n := fun y hy ↦
    cube_subset_cube hn (hn₀ hy)
  have hpq' : ({p, q} : Finset Site) ⊆ cube n := fun y hy ↦ hsub y (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    tauto)
  have key := graphGibbs_prod_spin_mul_le (cube n) (latticeEdges (cube n)) (fun _ ↦ β)
    (latticeEdges_valid _) (fun _ _ ↦ hβ) {p, q} hpq' c c' (hsub c (by simp))
    (hsub c' (by simp)) hcc
  simp only [Finset.prod_pair hpq] at key
  simp only [gibbs_eq_graphGibbs]
  exact key

/-- The truncated energy correlation of `0` and `x` is the sum of the nine pair covariances. -/
theorem energyCov_zero_eq_sum (β : ℝ) (hβ : 0 ≤ β) (x : Site) :
    energyCov β 0 x = ∑ d : Fin 3, ∑ d' : Fin 3,
      (gibbsInf β (fun S ↦ spin S 0 * spin S (unitVec d) *
          (spin S x * spin S (x + unitVec d'))) -
        gibbsInf β (fun S ↦ spin S 0 * spin S (unitVec d)) *
          gibbsInf β (fun S ↦ spin S x * spin S (x + unitVec d'))) := by
  have e0 : energyAt 0 = fun S ↦ ∑ d : Fin 3, spin S 0 * spin S (unitVec d) := by
    funext S
    simp [energyAt]
  have ex : energyAt x = fun S ↦ ∑ d' : Fin 3, spin S x * spin S (x + unitVec d') := rfl
  have e0x : (fun S ↦ energyAt 0 S * energyAt x S) = fun S ↦ ∑ d : Fin 3, ∑ d' : Fin 3,
      spin S 0 * spin S (unitVec d) * (spin S x * spin S (x + unitVec d')) := by
    funext S
    rw [e0, ex, Finset.sum_mul_sum]
  have h0 := tendsto_gibbs_cube_finset_sum β Finset.univ _ _
    fun d _ ↦ tendsto_gibbs_cube_of_eq_prod β hβ (exists_prod_spin_pair 0 (unitVec d))
  have hx := tendsto_gibbs_cube_finset_sum β Finset.univ _ _
    fun d' _ ↦ tendsto_gibbs_cube_of_eq_prod β hβ (exists_prod_spin_pair x (x + unitVec d'))
  have h0x := tendsto_gibbs_cube_finset_sum β Finset.univ _ _ fun d _ ↦
    tendsto_gibbs_cube_finset_sum β Finset.univ _ _ fun d' _ ↦
      tendsto_gibbs_cube_of_eq_prod β hβ
        (exists_prod_spin_pair_mul_pair 0 (unitVec d) x (x + unitVec d'))
  rw [energyCov, e0x, e0, ex, gibbsInf_eq_of_tendsto h0, gibbsInf_eq_of_tendsto hx,
    gibbsInf_eq_of_tendsto h0x, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_sub_distrib]

/-- Each of the nine pair covariances in the energy correlation is nonnegative. -/
theorem pairCov_nonneg (β : ℝ) (hβ : 0 ≤ β) (x : Site) (d d' : Fin 3) :
    0 ≤ gibbsInf β (fun S ↦ spin S 0 * spin S (unitVec d) *
          (spin S x * spin S (x + unitVec d'))) -
        gibbsInf β (fun S ↦ spin S 0 * spin S (unitVec d)) *
          gibbsInf β (fun S ↦ spin S x * spin S (x + unitVec d')) := by
  have h1 : (0 : Site) ≠ unitVec d := by
    intro h
    have := congrFun h d
    simp [unitVec] at this
  have h2 : x ≠ x + unitVec d' := by
    intro h
    have := congrFun (left_eq_add.mp h) d'
    simp [unitVec] at this
  exact sub_nonneg.2 (gibbsInf_pair_mul_pair_le β hβ h1 h2)

/-- The truncated energy correlation is nonnegative (second Griffiths inequality). -/
theorem energyCov_zero_nonneg (β : ℝ) (hβ : 0 ≤ β) (x : Site) : 0 ≤ energyCov β 0 x := by
  rw [energyCov_zero_eq_sum β hβ]
  exact Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun d' _ ↦ pairCov_nonneg β hβ x d d'

/-- The bond covariance is one of the nine nonnegative terms of the energy correlation. -/
theorem bondCov_le_energyCov (β : ℝ) (hβ : 0 ≤ β) (x : Site) :
    bondCov β x ≤ energyCov β 0 x := by
  rw [energyCov_zero_eq_sum β hβ]
  set F : Fin 3 → Fin 3 → ℝ := fun d d' ↦
    gibbsInf β (fun S ↦ spin S 0 * spin S (unitVec d) * (spin S x * spin S (x + unitVec d'))) -
      gibbsInf β (fun S ↦ spin S 0 * spin S (unitVec d)) *
        gibbsInf β (fun S ↦ spin S x * spin S (x + unitVec d'))
  calc bondCov β x = F 0 0 := rfl
    _ ≤ ∑ d' : Fin 3, F 0 d' :=
      Finset.single_le_sum (fun d' _ ↦ pairCov_nonneg β hβ x 0 d') (Finset.mem_univ _)
    _ ≤ ∑ d : Fin 3, ∑ d' : Fin 3, F d d' :=
      Finset.single_le_sum (f := fun d ↦ ∑ d' : Fin 3, F d d')
        (fun d _ ↦ Finset.sum_nonneg fun d' _ ↦ pairCov_nonneg β hβ x d d')
        (Finset.mem_univ _)

/-- The avoidance probability is nonnegative. -/
theorem avoidanceProb_nonneg (β : ℝ) (hβ : 0 ≤ β) (x : Site) : 0 ≤ avoidanceProb β x := by
  have hP := fun n : ℕ ↦ doubleCurrentProb_mem_Icc (latticeEdges (cube n)) (fun _ ↦ β)
    (fun _ _ ↦ hβ) {0, x} {unitVec 0, x + unitVec 0} (fun G ↦ ¬ G.Reachable 0 (unitVec 0))
  exact le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun n ↦ (hP n).2)
    (Eventually.of_forall fun n ↦ (hP n).1)

/-- The avoidance probability is at most `1`. -/
theorem avoidanceProb_le_one (β : ℝ) (hβ : 0 ≤ β) (x : Site) : avoidanceProb β x ≤ 1 := by
  have hP := fun n : ℕ ↦ doubleCurrentProb_mem_Icc (latticeEdges (cube n)) (fun _ ↦ β)
    (fun _ _ ↦ hβ) {0, x} {unitVec 0, x + unitVec 0} (fun G ↦ ¬ G.Reachable 0 (unitVec 0))
  refine liminf_le_of_le (isBoundedUnder_of ⟨0, fun n ↦ (hP n).1⟩) fun b hb ↦ ?_
  obtain ⟨n, hn⟩ := hb.exists
  exact hn.trans (hP n).2

end Ising3D
