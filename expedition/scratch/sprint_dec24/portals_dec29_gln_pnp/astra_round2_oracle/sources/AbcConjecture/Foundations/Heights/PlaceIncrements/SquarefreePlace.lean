module

public import AbcConjecture.Foundations.Heights.PlaceIncrements.Limits

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
namespace Setup

theorem mem_supp_iff {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ supp m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem supp_prime (ℓ : Nat.Primes) : supp ℓ = {ℓ} := by
  ext ℓ'
  rw [mem_supp_iff, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm

theorem sum_log_supp {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ supp m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree h]

theorem squarefree_prod_primes {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree

variable {R : Regime} (S : Setup R)

abbrev nuPts (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.Pts :=
  fun i ℓ => (S.A.pl ℓ).nu (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendsto_weightedSqDist_nuPts {u : ℕ → ℕ} (h : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) {x z : S.X} {y y'} (hy : S.Rep y x.1)
    (hy' : S.Rep y' z.1) : Tendsto (S.weightedDistSq u (S.nuPts u y) (S.nuPts u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.place (.fin u)).ν x) ((S.place (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.finLink h).ν_pt x y hy
  obtain ⟨b', e'⟩ := (S.finLink h).ν_pt z y' hy'
  rw [e, e']
  exact (S.finLink h).dist_pt _ _ b b'

theorem weightedSqDist_eq_of_squarefree {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.weightedDistSq u (S.nuPts u y) (S.nuPts u y') i =
      (∑ ℓ ∈ supp (u i), Real.log ℓ * dist ((S.A.pl ℓ).nu (y i)) ((S.A.pl ℓ).nu (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [weightedDistSq]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [nuPts, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (mem_supp_iff.1 hℓ)),
    Nat.cast_one, div_one, one_smul]

theorem weightedSqDist_le_at_worst_prime {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {ℓ₀ : Nat.Primes} (hP : P i = ℓ₀) (worst : ∀ ℓ ∈ supp (u i),
      dist ((S.A.pl ℓ).nu (y i)) ((S.A.pl ℓ).nu (y' i)) ≤ dist ((S.A.pl ℓ₀).nu (y i)) ((S.A.pl ℓ₀).nu (y' i))) :
    S.weightedDistSq u (S.nuPts u y) (S.nuPts u y') i ≤ S.weightedDistSq P (S.nuPts P y) (S.nuPts P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log ℓ₀ := Real.log_pos (by exact_mod_cast ℓ₀.2.one_lt)
  rw [S.weightedSqDist_eq_of_squarefree h, S.weightedSqDist_eq_of_squarefree (hP ▸ ℓ₀.2.squarefree), hP, supp_prime, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← sum_log_supp h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (worst ℓ hℓ) 2) (Real.log_natCast_nonneg _)

theorem admissible_of_mem_supp {u : ℕ → ℕ} (h : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ supp (u i)) : (LimitPlaceIndex.fin fun i => (ℓ i : ℕ)).IsAdmissiblePlace R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [LimitPlaceIndex.u, cst, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (mem_supp_iff.1 mem)

theorem exists_worst_prime {u : ℕ → ℕ} (h : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.place (.fin u)).ν x) ((S.place (.fin u)).ν z) ≤
        dist ((S.place (.fin P)).ν x) ((S.place (.fin P)).ν z) := by
  have pick : ∀ i, ∃ ℓ₀ : Nat.Primes, 2 ≤ u i → ℓ₀ ∈ supp (u i) ∧ ∀ ℓ ∈ supp (u i),
      dist ((S.A.pl ℓ).nu (S.rep x i)) ((S.A.pl ℓ).nu (S.rep z i)) ≤
        dist ((S.A.pl ℓ₀).nu (S.rep x i)) ((S.A.pl ℓ₀).nu (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨ℓ₀, h₀⟩ := (supp (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).nu (S.rep x i)) ((S.A.pl ℓ).nu (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, mem_supp_iff.2 hp⟩
      exact ⟨ℓ₀, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ supp (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => mem_supp_iff.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.tendsto_weightedSqDist_nuPts h (S.rep_rep x) (S.rep_rep z))
    (S.tendsto_weightedSqDist_nuPts (admissible_of_mem_supp h mem) (S.rep_rep x) (S.rep_rep z)) ?_)
  exact h.1.mono fun i hi => S.weightedSqDist_le_at_worst_prime (sq i) hi rfl (hℓ i hi).2

end Setup
end AbcFoundations.Heights
