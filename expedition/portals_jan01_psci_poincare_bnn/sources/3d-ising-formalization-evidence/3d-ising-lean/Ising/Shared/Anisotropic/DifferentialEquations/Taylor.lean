import Ising.Shared.Foundations.Prelude

/-!
# First-order Taylor expansion of polynomial relations, and relations of minimal degree

Generic commutative algebra used to linearise an algebraic differential equation:

* `mvPolynomial_aeval_add_sub_aeval_mem`, `mvPolynomial_aeval_add_sub_linear_mem_sq` — for a
  polynomial `P` in the variables `y_i` and two points `Y`, `Y + Z` with all `Z_i` in an ideal `I`:
  `P(Y + Z) ≡ P(Y) (mod I)` and `P(Y + Z) ≡ P(Y) + Σ_i (∂P/∂y_i)(Y) Z_i (mod I²)`;
* `exists_relation_with_nonzero_separants` — in characteristic `0`, a family satisfying a
  non-trivial polynomial relation satisfies one, `P`, such that some formal partial derivative
  `∂P/∂y_i` is non-zero and no non-zero `∂P/∂y_i` vanishes on the family (take `P` of minimal
  total degree).

Part of the scaffold for statement C23 of `Challenge_full.lean`; see `ADETransverse.lean`.
-/

namespace Ising3D

variable {σ R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Zeroth-order Taylor expansion: moving the point by elements of an ideal `I` changes the value
of a polynomial by an element of `I`. -/
theorem mvPolynomial_aeval_add_sub_aeval_mem (I : Ideal A) (Y Z : σ → A)
    (hZ : ∀ i, Z i ∈ I) (P : MvPolynomial σ R) :
    MvPolynomial.aeval (Y + Z) P - MvPolynomial.aeval Y P ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Pi.add_apply]
    have : MvPolynomial.aeval (Y + Z) p * (Y i + Z i) - MvPolynomial.aeval Y p * Y i =
        (MvPolynomial.aeval (Y + Z) p - MvPolynomial.aeval Y p) * Y i +
          MvPolynomial.aeval (Y + Z) p * Z i := by
      ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hZ i))

/-- The linear term of `P * X j`: `Σ_{i ∈ s} (∂(P y_j)/∂y_i)(Y) Z_i` is
`(Σ_{i ∈ s} (∂P/∂y_i)(Y) Z_i) Y_j + P(Y) (1_s Z)_j`. -/
theorem mvPolynomial_taylor_linear_mul_X (Y Z : σ → A) (P : MvPolynomial σ R) (j : σ)
    (s : Finset σ) :
    ∑ i ∈ s, MvPolynomial.aeval Y (MvPolynomial.pderiv i (P * MvPolynomial.X j)) * Z i =
      (∑ i ∈ s, MvPolynomial.aeval Y (MvPolynomial.pderiv i P) * Z i) * Y j +
        MvPolynomial.aeval Y P * (s : Set σ).indicator Z j := by
  simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.aeval_X, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · by_cases hj : j ∈ s
    · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hj), Finset.sum_eq_single_of_mem j hj]
      · simp
      · intro i _ hij
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hij), map_zero, mul_zero, zero_mul]
    · rw [Set.indicator_of_notMem (by simpa using hj), mul_zero]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
      rw [MvPolynomial.pderiv_X_of_ne hij, map_zero, mul_zero, zero_mul]

/-- First-order Taylor expansion with the displacement `Z` restricted to a finite set `s` of
variables: `P(Y + 1_s Z) - P(Y) - Σ_{i ∈ s} (∂P/∂y_i)(Y) Z_i ∈ I²`, for every polynomial `P`. -/
theorem mvPolynomial_aeval_add_indicator_sub_linear_mem_sq (I : Ideal A) (Y Z : σ → A)
    (hZ : ∀ i, Z i ∈ I) (P : MvPolynomial σ R) (s : Finset σ) :
    MvPolynomial.aeval (Y + (s : Set σ).indicator Z) P - MvPolynomial.aeval Y P
      - ∑ i ∈ s, MvPolynomial.aeval Y (MvPolynomial.pderiv i P) * Z i ∈ I ^ 2 := by
  have hZs : ∀ i, (s : Set σ).indicator Z i ∈ I := by
    intro i
    by_cases hi : i ∈ (s : Set σ)
    · rw [Set.indicator_of_mem hi]
      exact hZ i
    · rw [Set.indicator_of_notMem hi]
      exact I.zero_mem
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    convert (I ^ 2).add_mem hp hq using 1
    ring
  | mul_X p j hp =>
    rw [mvPolynomial_taylor_linear_mul_X, map_mul, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, Pi.add_apply]
    have h1 := mvPolynomial_aeval_add_sub_aeval_mem I Y _ hZs p
    set A' := MvPolynomial.aeval (Y + (s : Set σ).indicator Z) p
    set L := ∑ i ∈ s, MvPolynomial.aeval Y (MvPolynomial.pderiv i p) * Z i
    have : A' * (Y j + (s : Set σ).indicator Z j) - MvPolynomial.aeval Y p * Y j -
        (L * Y j + MvPolynomial.aeval Y p * (s : Set σ).indicator Z j) =
        (A' - MvPolynomial.aeval Y p - L) * Y j +
          (A' - MvPolynomial.aeval Y p) * (s : Set σ).indicator Z j := by
      ring
    rw [this, pow_two]
    exact (I * I).add_mem ((I * I).mul_mem_right _ (pow_two I ▸ hp))
      (Ideal.mul_mem_mul h1 (hZs j))

/-- First-order Taylor expansion: if all `Z i` lie in an ideal `I`, then
`P(Y + Z) - P(Y) - Σ_i (∂P/∂y_i)(Y) Z_i ∈ I²`. The sum is over any finite set `s` of variables
containing those of `P` (the other partial derivatives vanish). -/
theorem mvPolynomial_aeval_add_sub_linear_mem_sq (I : Ideal A) (Y Z : σ → A)
    (hZ : ∀ i, Z i ∈ I) (P : MvPolynomial σ R) (s : Finset σ) (hs : P.vars ⊆ s) :
    MvPolynomial.aeval (Y + Z) P - MvPolynomial.aeval Y P
      - ∑ i ∈ s, MvPolynomial.aeval Y (MvPolynomial.pderiv i P) * Z i ∈ I ^ 2 := by
  have key := mvPolynomial_aeval_add_indicator_sub_linear_mem_sq I Y Z hZ P s
  have heq : MvPolynomial.aeval (Y + (s : Set σ).indicator Z) P =
      MvPolynomial.aeval (Y + Z) P := by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom]
    refine MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ ↦ ?_) rfl
    rw [Pi.add_apply, Pi.add_apply, Set.indicator_of_mem (Finset.mem_coe.mpr (hs hi))]
  rwa [heq] at key

/-- A non-zero formal partial derivative has smaller total degree:
`∂P/∂y_i ≠ 0 → deg (∂P/∂y_i) < deg P`. -/
theorem mvPolynomial_totalDegree_pderiv_lt {P : MvPolynomial σ R} {i : σ}
    (h : MvPolynomial.pderiv i P ≠ 0) :
    (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  have hsupp : ∀ m ∈ (MvPolynomial.pderiv i P).support,
      Finsupp.degree m + 1 ≤ P.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm' : m + Finsupp.single i 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      exact hm (by rw [h0, zero_mul])
    have hle : Finsupp.degree (m + Finsupp.single i 1) ≤ P.totalDegree :=
      MvPolynomial.le_totalDegree hm'
    rwa [map_add, Finsupp.degree_single] at hle
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr h)
    fun m : σ →₀ ℕ ↦ Finsupp.degree m
  have hm1 := hsupp m hm
  have htd : (MvPolynomial.pderiv i P).totalDegree = Finsupp.degree m := hmax
  omega

/-- A relation of minimal total degree. Let `R` be a domain of characteristic `0` and `A` an
`R`-algebra with `R → A` injective. If the family `x` satisfies some non-trivial polynomial
relation over `R`, then it satisfies one, `P`, for which some formal partial derivative
`∂P/∂y_i` is non-zero, and such that no non-zero `∂P/∂y_i` vanishes at `x`. -/
theorem exists_relation_with_nonzero_separants [IsDomain R] [CharZero R]
    (hinj : Function.Injective (algebraMap R A)) (x : σ → A)
    (h : ∃ P : MvPolynomial σ R, P ≠ 0 ∧ MvPolynomial.aeval x P = 0) :
    ∃ P : MvPolynomial σ R, P ≠ 0 ∧ MvPolynomial.aeval x P = 0 ∧
      (∃ i, MvPolynomial.pderiv i P ≠ 0) ∧
      ∀ i, MvPolynomial.pderiv i P ≠ 0 →
        MvPolynomial.aeval x (MvPolynomial.pderiv i P) ≠ 0 := by
  classical
  have hex : ∃ d, ∃ P : MvPolynomial σ R, P ≠ 0 ∧ MvPolynomial.aeval x P = 0 ∧
      P.totalDegree = d := by
    obtain ⟨P, hP, hx⟩ := h
    exact ⟨_, P, hP, hx, rfl⟩
  obtain ⟨P, hP0, hPx, hPd⟩ := Nat.find_spec hex
  have hmin : ∀ Q : MvPolynomial σ R, Q ≠ 0 → MvPolynomial.aeval x Q = 0 →
      P.totalDegree ≤ Q.totalDegree := by
    intro Q hQ hQx
    rw [hPd]
    exact Nat.find_min' hex ⟨Q, hQ, hQx, rfl⟩
  refine ⟨P, hP0, hPx, ?_, fun i hi hix ↦ ?_⟩
  · by_contra hall
    push Not at hall
    apply hP0
    have hsupp : ∀ m ∈ P.support, m = 0 := by
      intro m hm
      by_contra hm0
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hm0 (Finsupp.ext hcon)
      have hc := MvPolynomial.coeff_pderiv (i := i) P (m - Finsupp.single i 1)
      have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne hj]
      have hmi : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      have hzero : (0 : MvPolynomial σ R).coeff (m - Finsupp.single i 1) = 0 := by simp
      rw [hm', ← Nat.cast_add_one, hmi, hall i, hzero] at hc
      rw [MvPolynomial.mem_support_iff] at hm
      exact mul_ne_zero hm (Nat.cast_ne_zero.mpr hi) hc.symm
    have hPC : P = MvPolynomial.C (P.coeff 0) := by
      ext m
      rw [MvPolynomial.coeff_C]
      by_cases hm : 0 = m
      · simp only [hm, ↓reduceIte]
      · simp only [hm, ↓reduceIte]
        by_contra hne
        exact hm (hsupp m (MvPolynomial.mem_support_iff.mpr hne)).symm
    rw [hPC] at hPx ⊢
    rw [MvPolynomial.aeval_C, ← map_zero (algebraMap R A)] at hPx
    rw [hinj hPx, map_zero]
  · have h1 := hmin _ hi hix
    have h2 := mvPolynomial_totalDegree_pderiv_lt hi
    omega

end Ising3D
