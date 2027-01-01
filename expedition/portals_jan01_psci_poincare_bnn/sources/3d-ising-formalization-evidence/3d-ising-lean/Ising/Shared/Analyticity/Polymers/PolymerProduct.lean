import Ising.Shared.Foundations.Prelude

/-!
# Product weights: functions of disjoint sets of coordinates factorise

For a finite index set `I`, finite types `Ω i` and weights `p i : Ω i → R` with `Σ_a p i a = 1`,
the expectation of a function `F : (∀ i, Ω i) → R` under the product weight is the finite sum
`Σ_ω (∏_i p i (ω i)) · F ω`. The main result `ottPolymer_expect_prod` states that the expectation
of a product of functions depending on pairwise disjoint sets of coordinates is the product of
the expectations. No positivity is needed, and `R` is any commutative semiring.

The proof resamples the coordinates outside a set `J` (`ottPolymer_sum_merge`): the map
`(ω, ω') ↦ (merge ω ω', merge ω' ω)` (`ottPolymer_swap`) is an involution preserving the
product weight.
-/

namespace Ising3D

variable {I : Type*} [DecidableEq I] {Ω : I → Type*} {R : Type*} [CommSemiring R]

/-- The configuration equal to `ω` on the coordinates of `J` and to `ω'` elsewhere. -/
def ottPolymer_merge (J : Finset I) (ω ω' : ∀ i, Ω i) : ∀ i, Ω i :=
  fun i ↦ if i ∈ J then ω i else ω' i

/-- Exchange of the coordinates outside `J` between two configurations. -/
def ottPolymer_swap (J : Finset I) (x : (∀ i, Ω i) × (∀ i, Ω i)) : (∀ i, Ω i) × (∀ i, Ω i) :=
  (ottPolymer_merge J x.1 x.2, ottPolymer_merge J x.2 x.1)

/-- Exchanging the coordinates outside `J` twice gives back the two configurations. -/
theorem ottPolymer_swap_involutive (J : Finset I) :
    Function.Involutive (ottPolymer_swap (Ω := Ω) J) := by
  rintro ⟨ω, ω'⟩
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [ottPolymer_swap, ottPolymer_merge]
    split_ifs <;> rfl
  · simp only [ottPolymer_swap, ottPolymer_merge]
    split_ifs <;> rfl

/-- Exchanging the coordinates outside `J` preserves the product weight of a pair. -/
theorem ottPolymer_swap_weight [Fintype I] (p : ∀ i, Ω i → R) (J : Finset I)
    (x : (∀ i, Ω i) × (∀ i, Ω i)) :
    (∏ i, p i ((ottPolymer_swap J x).1 i)) * ∏ i, p i ((ottPolymer_swap J x).2 i) =
      (∏ i, p i (x.1 i)) * ∏ i, p i (x.2 i) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [ottPolymer_swap, ottPolymer_merge]
  split_ifs
  · rfl
  · exact mul_comm _ _

variable [Fintype I] [∀ i, Fintype (Ω i)]

/-- A product of normalised weights is normalised. -/
theorem ottPolymer_sum_prodWeight (p : ∀ i, Ω i → R) (hp : ∀ i, ∑ a, p i a = 1) :
    ∑ ω : ∀ i, Ω i, ∏ i, p i (ω i) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ hp i

/-- **Resampling.** Replacing the coordinates outside `J` by an independent copy does not change
an expectation under a product weight. -/
theorem ottPolymer_sum_merge (p : ∀ i, Ω i → R) (hp : ∀ i, ∑ a, p i a = 1) (J : Finset I)
    (Φ : (∀ i, Ω i) → R) :
    ∑ ω : ∀ i, Ω i, ∑ ω' : ∀ i, Ω i,
        (∏ i, p i (ω i)) * (∏ i, p i (ω' i)) * Φ (ottPolymer_merge J ω ω') =
      ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * Φ ω := by
  have h1 := Equiv.sum_comp (ottPolymer_swap_involutive (Ω := Ω) J).toPerm
    fun x ↦ (∏ i, p i (x.1 i)) * (∏ i, p i (x.2 i)) * Φ x.1
  simp only [Function.Involutive.coe_toPerm, ottPolymer_swap_weight] at h1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  simp only [ottPolymer_swap] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ottPolymer_sum_prodWeight p hp, mul_one]

/-- **Two-factor factorisation.** If `F` depends only on the coordinates in `J` and `H` only on
the coordinates outside `J`, then the expectation of `F · H` under a product weight is the
product of the expectations. -/
theorem ottPolymer_expect_mul (p : ∀ i, Ω i → R) (hp : ∀ i, ∑ a, p i a = 1) (J : Finset I)
    (F H : (∀ i, Ω i) → R) (hF : ∀ ω ω', (∀ i ∈ J, ω i = ω' i) → F ω = F ω')
    (hH : ∀ ω ω', (∀ i, i ∉ J → ω i = ω' i) → H ω = H ω') :
    ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * (F ω * H ω) =
      (∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * F ω) * ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * H ω := by
  rw [← ottPolymer_sum_merge p hp J fun ω ↦ F ω * H ω, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun ω' _ ↦ ?_
  rw [hF (ottPolymer_merge J ω ω') ω fun i hi ↦ by simp [ottPolymer_merge, hi],
    hH (ottPolymer_merge J ω ω') ω' fun i hi ↦ by simp [ottPolymer_merge, hi]]
  ring

/-- **Product-measure factorisation.** Let `p i` be weights on the finite types `Ω i` with
`Σ_a p i a = 1`, and let `F k`, `k ∈ s`, be functions on `∀ i, Ω i` such that `F k` depends only
on the coordinates in `J k`, the sets `J k` being pairwise disjoint. Then
`Σ_ω (∏_i p i (ω i)) ∏_{k ∈ s} F k ω = ∏_{k ∈ s} Σ_ω (∏_i p i (ω i)) F k ω`. -/
theorem ottPolymer_expect_prod (p : ∀ i, Ω i → R) (hp : ∀ i, ∑ a, p i a = 1) {K : Type*}
    (s : Finset K) (J : K → Finset I) (hJ : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → Disjoint (J k) (J l))
    (F : K → (∀ i, Ω i) → R)
    (hF : ∀ k ∈ s, ∀ ω ω', (∀ i ∈ J k, ω i = ω' i) → F k ω = F k ω') :
    ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * ∏ k ∈ s, F k ω =
      ∏ k ∈ s, ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * F k ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ottPolymer_sum_prodWeight p hp]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [ottPolymer_expect_mul p hp (J a) (F a) (fun ω ↦ ∏ k ∈ s, F k ω)
      (hF a (Finset.mem_insert_self a s)) ?_,
      ih (fun k hk l hl ↦ hJ k (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl))
        fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]
    intro ω ω' h
    refine Finset.prod_congr rfl fun k hk ↦ hF k (Finset.mem_insert_of_mem hk) ω ω' fun i hi ↦
      h i ?_
    exact Finset.disjoint_left.1 (hJ k (Finset.mem_insert_of_mem hk) a
      (Finset.mem_insert_self a s) (ne_of_mem_of_not_mem hk ha)) hi

/-- **Product-measure factorisation**, real weights and complex observables: the form of
`ottPolymer_expect_prod` for a product probability weight `p` and complex-valued functions. -/
theorem ottPolymer_expect_prod_real (p : ∀ i, Ω i → ℝ) (hp : ∀ i, ∑ a, p i a = 1) {K : Type*}
    (s : Finset K) (J : K → Finset I) (hJ : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → Disjoint (J k) (J l))
    (F : K → (∀ i, Ω i) → ℂ)
    (hF : ∀ k ∈ s, ∀ ω ω', (∀ i ∈ J k, ω i = ω' i) → F k ω = F k ω') :
    ∑ ω : ∀ i, Ω i, ((∏ i, p i (ω i) : ℝ) : ℂ) * ∏ k ∈ s, F k ω =
      ∏ k ∈ s, ∑ ω : ∀ i, Ω i, ((∏ i, p i (ω i) : ℝ) : ℂ) * F k ω := by
  have h := ottPolymer_expect_prod (fun i a ↦ (p i a : ℂ))
    (fun i ↦ by rw [← Complex.ofReal_sum, hp i, Complex.ofReal_one]) s J hJ F hF
  simpa only [Complex.ofReal_prod] using h

end Ising3D
