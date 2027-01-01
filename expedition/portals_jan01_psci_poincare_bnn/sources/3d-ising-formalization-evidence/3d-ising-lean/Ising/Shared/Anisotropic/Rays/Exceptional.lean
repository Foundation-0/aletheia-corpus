import Ising.Shared.Anisotropic.Reduction.Descent

/-!
# Exceptional specialisations of a generic series: linear algebra with a parameter

Let `R` be a domain with fraction field `K` and `Γ` a power series over `R` that satisfies no
algebraic differential equation over `K[X]`. For a finite set `I` of monomials `X^e y^m` in the
jet variables there is `D ≠ 0` in `R` such that for every ring homomorphism `ψ : R → L` into a
field with `ψ D ≠ 0`, the specialisation `ψ(Γ)` satisfies no algebraic differential equation
whose monomials lie in `I` (`ray_exceptional_aux`). Applied to the generic ray series this gives
the finiteness part of statement C36 of `Challenge_full.lean`.

Proof. The values of the monomials `i ∈ I` on the jets of `Γ` are series `W_i` over `R`; a
relation at `ψ` is a vector `p ∈ L^I` orthogonal to all the rows `(ψ [X^N] W_i)_i`. Over `K` the
rows span `K^I` (no relation there), so each unit vector is a finite `K`-combination of rows;
with a common denominator `D` this becomes an identity over `R`, which survives `ψ`
(`ray_param_linearIndependent`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- **Linear algebra with a parameter.** Let `v_N ∈ R^ι` be vectors over a domain `R` with
fraction field `K`, `ι` finite. If no non-zero vector of `K^ι` is orthogonal to all `v_N`, then
there is `D ≠ 0` in `R` such that for every ring homomorphism `ψ : R → L` into a domain with
`ψ D ≠ 0`, no non-zero vector of `L^ι` is orthogonal to all `ψ(v_N)`. -/
theorem ray_param_linearIndependent {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {ι : Type*} [Fintype ι] (v : ℕ → ι → R)
    (hK : ∀ p : ι → K, (∀ N, ∑ i, p i * algebraMap R K (v N i) = 0) → p = 0)
    (L : Type*) [CommRing L] [IsDomain L] :
    ∃ D : R, D ≠ 0 ∧ ∀ ψ : R →+* L, ψ D ≠ 0 →
      ∀ p : ι → L, (∀ N, ∑ i, p i * ψ (v N i) = 0) → p = 0 := by
  classical
  set w : ℕ → ι → K := fun N i ↦ algebraMap R K (v N i) with hw
  have hspan : Submodule.span K (Set.range w) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hf0
    have hp : (fun i ↦ f (fun j ↦ if i = j then 1 else 0)) = 0 := by
      apply hK
      intro N
      have hN : f (w N) = 0 := hf (Submodule.subset_span ⟨N, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ f (w N)] at hN
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hN
      rw [smul_eq_mul, mul_comm]
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.pi_apply_eq_sum_univ f x, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [congrFun hp i, Pi.zero_apply, smul_zero]
  have hsingle : ∀ j : ι, ∃ a : ℕ →₀ K, (a.sum fun N c ↦ c • w N) = Pi.single j 1 := fun j ↦
    Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan ▸ Submodule.mem_top)
  choose a ha using hsingle
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    (Finset.univ.biUnion fun j ↦ (a j).support.image (a j))
  have hint : ∀ j N, ∃ r : R, algebraMap R K r = algebraMap R K (b : R) * a j N := by
    intro j N
    by_cases hN : N ∈ (a j).support
    · obtain ⟨r, hr⟩ := hb (a j N) (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hN⟩)
      exact ⟨r, by rw [hr, Algebra.smul_def]⟩
    · exact ⟨0, by rw [Finsupp.notMem_support_iff.mp hN, mul_zero, map_zero]⟩
  choose n hn using hint
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, fun ψ hψ p hp ↦ ?_⟩
  have hR : ∀ j i, (b : R) * (if i = j then 1 else 0) =
      ∑ N ∈ (a j).support, n j N * v N i := by
    intro j i
    apply IsFractionRing.injective R K
    have hji := congrFun (ha j) i
    rw [Finsupp.sum, Finset.sum_apply] at hji
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hji
    rw [map_mul, map_sum]
    simp only [map_mul, hn]
    have hite : algebraMap R K (if i = j then 1 else 0) = if i = j then 1 else 0 := by
      split_ifs <;> simp
    rw [hite, ← hji, Finset.mul_sum]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [hw, mul_assoc]
  funext j
  have h1 : ψ b * p j = ∑ i, p i * ψ ((b : R) * if i = j then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero, apply_ite ψ, map_zero]
    rw [Finset.sum_ite_eq' Finset.univ j, mul_comm]
    simp
  have h2 : ψ b * p j = 0 := by
    rw [h1]
    simp only [hR, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun N _ ↦ ?_
    have hN : ∑ i, p i * (ψ (n j N) * ψ (v N i)) = ψ (n j N) * ∑ i, p i * ψ (v N i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hN, hp N, mul_zero]
  exact (mul_eq_zero.mp h2).resolve_left hψ

variable {A : Type*} [CommRing A]

/-- The value `X^e ∏_k (G^{(k)})^{m_k}` of the monomial `i = (m, e)` on the jets of `G`. -/
def ray_monoValue (G : A⟦X⟧) (i : (ℕ →₀ ℕ) × ℕ) : A⟦X⟧ :=
  PowerSeries.X ^ i.2 * i.1.prod fun k e ↦ spread_iterDeriv k G ^ e

/-- The values of the monomials commute with a change of the coefficient ring. -/
theorem ray_monoValue_map {B : Type*} [CommRing B] (ψ : A →+* B) (G : A⟦X⟧)
    (i : (ℕ →₀ ℕ) × ℕ) :
    ray_monoValue (PowerSeries.map ψ G) i = PowerSeries.map ψ (ray_monoValue G i) := by
  rw [ray_monoValue, ray_monoValue, map_mul, map_pow, PowerSeries.map_X, map_finsuppProd]
  simp only [map_pow, spread_iterDeriv_map]

/-- The value on the jets of `G` of a polynomial written as a sum of monomials. -/
theorem ray_aeval_sum_monomial (G : A⟦X⟧) (I : Finset ((ℕ →₀ ℕ) × ℕ))
    (c : (ℕ →₀ ℕ) × ℕ → A) :
    MvPolynomial.aeval (fun k ↦ spread_iterDeriv k G)
      (∑ i ∈ I, MvPolynomial.monomial i.1 (Polynomial.monomial i.2 (c i))) =
      ∑ i ∈ I, PowerSeries.C (c i) * ray_monoValue G i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, spread_algebraMap_coe, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, ray_monoValue,
    mul_assoc]

/-- The coefficients of a sum of distinct monomials. -/
theorem ray_coeff_sum_monomial (I : Finset ((ℕ →₀ ℕ) × ℕ)) (c : (ℕ →₀ ℕ) × ℕ → A)
    (m : ℕ →₀ ℕ) (e : ℕ) :
    ((∑ i ∈ I, MvPolynomial.monomial i.1 (Polynomial.monomial i.2 (c i)) :
      MvPolynomial ℕ A[X]).coeff m).coeff e = if (m, e) ∈ I then c (m, e) else 0 := by
  classical
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ I, ((MvPolynomial.monomial i.1 (Polynomial.monomial i.2 (c i)) :
      MvPolynomial ℕ A[X]).coeff m).coeff e = if i = (m, e) then c i else 0 := by
    intro i _
    rw [MvPolynomial.coeff_monomial]
    by_cases h1 : i.1 = m
    · by_cases h2 : i.2 = e
      · have hi : i = (m, e) := Prod.ext h1 h2
        simp [hi]
      · have hi : i ≠ (m, e) := fun h ↦ h2 (congrArg Prod.snd h)
        simp [h1, hi, Polynomial.coeff_monomial, h2]
    · have hi : i ≠ (m, e) := fun h ↦ h1 (congrArg Prod.fst h)
      simp [h1, hi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' I (m, e)]

/-- A polynomial whose monomials lie in `I` is the sum of its monomials over `I`. -/
theorem ray_eq_sum_monomial (I : Finset ((ℕ →₀ ℕ) × ℕ)) (P : MvPolynomial ℕ A[X])
    (hI : ∀ m e, (P.coeff m).coeff e ≠ 0 → (m, e) ∈ I) :
    P = ∑ i ∈ I, MvPolynomial.monomial i.1
      (Polynomial.monomial i.2 ((P.coeff i.1).coeff i.2)) := by
  ext m e
  rw [ray_coeff_sum_monomial I (fun i ↦ (P.coeff i.1).coeff i.2)]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (hI m e hne)

/-- The coefficients of the value of a sum of monomials on the jets of a specialisation
`ψ(Γ)`. -/
theorem ray_coeff_aeval_sum_monomial {B : Type*} [CommRing B] (ψ : A →+* B) (Γ : A⟦X⟧)
    (I : Finset ((ℕ →₀ ℕ) × ℕ)) (c : (ℕ →₀ ℕ) × ℕ → B) (N : ℕ) :
    PowerSeries.coeff N (MvPolynomial.aeval (fun k ↦ spread_iterDeriv k (PowerSeries.map ψ Γ))
      (∑ i ∈ I, MvPolynomial.monomial i.1 (Polynomial.monomial i.2 (c i)))) =
      ∑ i ∈ I, c i * ψ (PowerSeries.coeff N (ray_monoValue Γ i)) := by
  rw [ray_aeval_sum_monomial, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, ray_monoValue_map, PowerSeries.coeff_map]

/-- The sum over the subtype `I` of the orthogonality relations is a coefficient of the value
of the corresponding sum of monomials. -/
theorem ray_sum_coe_eq_coeff_aeval {B : Type*} [CommRing B] (ψ : A →+* B) (Γ : A⟦X⟧)
    (I : Finset ((ℕ →₀ ℕ) × ℕ)) (c : (ℕ →₀ ℕ) × ℕ → B) (N : ℕ) :
    ∑ i : I, c i.1 * ψ (PowerSeries.coeff N (ray_monoValue Γ i.1)) =
      PowerSeries.coeff N (MvPolynomial.aeval
        (fun k ↦ spread_iterDeriv k (PowerSeries.map ψ Γ))
        (∑ i ∈ I, MvPolynomial.monomial i.1 (Polynomial.monomial i.2 (c i)))) := by
  rw [ray_coeff_aeval_sum_monomial, Finset.univ_eq_attach,
    Finset.sum_attach I fun i ↦ c i * ψ (PowerSeries.coeff N (ray_monoValue Γ i))]

/-- **Exceptional specialisations lie in a proper closed set.** Let `Γ` be a power series over
a domain `R` satisfying no algebraic differential equation over `K[X]`, `K` the fraction field.
For every finite set `I` of monomials there is `D ≠ 0` in `R` such that, whenever `ψ : R → L` is
a ring homomorphism into a field with `ψ D ≠ 0`, no non-zero polynomial with monomials in `I`
vanishes on the derivatives of `ψ(Γ)`. -/
theorem ray_exceptional_aux {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (Γ : R⟦X⟧)
    (hcore : ∀ P₀ : MvPolynomial ℕ K[X], MvPolynomial.aeval
      (fun k ↦ spread_iterDeriv k (PowerSeries.map (algebraMap R K) Γ)) P₀ = 0 → P₀ = 0)
    (I : Finset ((ℕ →₀ ℕ) × ℕ)) (L : Type*) [Field L] :
    ∃ D : R, D ≠ 0 ∧ ∀ ψ : R →+* L, ψ D ≠ 0 → ∀ P : MvPolynomial ℕ L[X],
      (∀ m e, (P.coeff m).coeff e ≠ 0 → (m, e) ∈ I) →
      MvPolynomial.aeval (fun k ↦ spread_iterDeriv k (PowerSeries.map ψ Γ)) P = 0 → P = 0 := by
  classical
  obtain ⟨D, hD, hmain⟩ := ray_param_linearIndependent (K := K) (ι := I)
    (fun N i ↦ PowerSeries.coeff N (ray_monoValue Γ i.1)) (by
      intro p hp
      set c : (ℕ →₀ ℕ) × ℕ → K := fun i ↦ if h : i ∈ I then p ⟨i, h⟩ else 0 with hc
      have hci : ∀ i : I, c i.1 = p i := fun i ↦ by simp [hc]
      have hzero : (∑ i ∈ I, MvPolynomial.monomial i.1 (Polynomial.monomial i.2 (c i)) :
          MvPolynomial ℕ K[X]) = 0 := by
        apply hcore
        ext N
        rw [← ray_sum_coe_eq_coeff_aeval (algebraMap R K) Γ I c N, map_zero, ← hp N]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hci]
      funext i
      have h := ray_coeff_sum_monomial I c i.1.1 i.1.2
      rw [hzero] at h
      simp only [Prod.mk.eta, i.2, ite_true] at h
      rw [Pi.zero_apply, ← hci, ← h]
      rfl) L
  refine ⟨D, hD, fun ψ hψ P hI hP ↦ ?_⟩
  have hPsum := ray_eq_sum_monomial I P hI
  have hp := hmain ψ hψ (fun i ↦ (P.coeff i.1.1).coeff i.1.2) (by
    intro N
    rw [ray_sum_coe_eq_coeff_aeval ψ Γ I (fun i ↦ (P.coeff i.1).coeff i.2) N, ← hPsum, hP,
      map_zero])
  rw [hPsum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi0 : (P.coeff i.1).coeff i.2 = 0 := congrFun hp ⟨i, hi⟩
  rw [hi0, map_zero, map_zero]

/-- The monomials `X^e y^m` of complexity at most `d`: `m` supported in `{0, …, d}` with
exponents at most `d`, and `e ≤ d`. -/
def ray_complexityIndex (d : ℕ) : Finset ((ℕ →₀ ℕ) × ℕ) :=
  (Finset.finsupp (Finset.range (d + 1)) fun _ ↦ Finset.range (d + 1)) ×ˢ Finset.range (d + 1)

/-- The monomials of a polynomial of complexity at most `d` (order, total degree and coefficient
degrees at most `d`) lie in `ray_complexityIndex d`. -/
theorem ray_mem_complexityIndex (d : ℕ) (P : MvPolynomial ℕ A[X]) (hv : ∀ k ∈ P.vars, k ≤ d)
    (hdeg : P.totalDegree ≤ d) (hc : ∀ m, (P.coeff m).natDegree ≤ d) (m : ℕ →₀ ℕ) (e : ℕ)
    (h : (P.coeff m).coeff e ≠ 0) : (m, e) ∈ ray_complexityIndex d := by
  have hm : m ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, Polynomial.coeff_zero] at h
    exact h rfl
  rw [ray_complexityIndex, Finset.mem_product, Finset.mem_finsupp_iff]
  refine ⟨⟨fun k hk ↦ ?_, fun k _ ↦ ?_⟩, ?_⟩
  · rw [Finset.mem_range, Nat.lt_succ_iff]
    exact hv k ((MvPolynomial.mem_vars_iff_mem_support k).mpr ⟨m, hm, hk⟩)
  · rw [Finset.mem_range, Nat.lt_succ_iff]
    refine le_trans ?_ (le_trans (MvPolynomial.le_totalDegree hm) hdeg)
    by_cases hk : k ∈ m.support
    · exact Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _) hk
    · rw [Finsupp.notMem_support_iff.mp hk]
      exact Nat.zero_le _
  · rw [Finset.mem_range, Nat.lt_succ_iff]
    exact le_trans (Polynomial.le_natDegree_of_ne_zero h) (hc m)

end

end Ising3D
