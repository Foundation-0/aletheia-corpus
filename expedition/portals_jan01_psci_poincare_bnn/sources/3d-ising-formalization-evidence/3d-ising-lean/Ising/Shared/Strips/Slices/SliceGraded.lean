import Ising.Shared.Strips.Slices.SliceBridge

/-!
# The direction-graded bridge

For an exponent `μ` in the bond variables, `dirDeg μ` is the number of bonds of direction `2`
(with multiplicity), and `bondDirSum Ω N K` is the sum of the coefficients of `log λ` of the
per-bond strip with cross-section `Ω` at the exponents of total degree `N` with `dirDeg μ = K`.

The weighted bridge of `SliceBridge.lean` says that for every natural number `c`
`Σ_K c^K · bondDirSum Ω N K` and `Σ_K c^K · [x^{2a} y^{N-K} z^K] log (stripRatio)` have the same
expansion. Two polynomials in `c` that agree at all natural numbers have the same coefficients
(`eq_of_forall_natCast_sum_pow_mul_eq`), which gives the bridge slice by slice:
`coe_bondDirSum`.
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### The degree in the second transverse direction -/

/-- The number of bonds of direction `2` in an exponent `μ`, counted with multiplicity. -/
def dirDeg (μ : Bond →₀ ℕ) : ℕ := μ.sum fun b m ↦ if b.2 = 2 then m else 0

/-- `dirDeg` is additive. -/
theorem dirDeg_add (μ ν : Bond →₀ ℕ) : dirDeg (μ + ν) = dirDeg μ + dirDeg ν := by
  unfold dirDeg
  exact Finsupp.sum_add_index' (fun b ↦ by simp) (fun b m n ↦ by split_ifs <;> simp)

/-- `dirDeg` of the multilinear monomial of a bond set is its number of bonds of direction
`2`. -/
theorem dirDeg_bondExp (B : Finset Bond) : dirDeg (bondExp B) = dirCount B 2 := by
  rw [dirDeg, Finsupp.sum, support_bondExp, dirCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [bondExp_apply]
  simp [hb]

/-- `dirDeg μ ≤ |μ|`. -/
theorem dirDeg_le_degree (μ : Bond →₀ ℕ) : dirDeg μ ≤ μ.degree := by
  rw [dirDeg, Finsupp.sum, Finsupp.degree_apply]
  exact Finset.sum_le_sum fun b _ ↦ by split_ifs <;> omega

/-- The monomial `w^μ` at `w_b = dirWt c b.2` is `c ^ dirDeg μ`. -/
theorem prod_dirWt_pow (R : Type*) [CommSemiring R] (c : ℕ) (μ : Bond →₀ ℕ) :
    (μ.prod fun b m ↦ dirWt R c b.2 ^ m) = (c : R) ^ dirDeg μ := by
  rw [Finsupp.prod, dirDeg, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  unfold dirWt
  split_ifs <;> simp

/-- A weighted sum over the exponents of degree `N` supported in `𝔅`, sorted by `dirDeg`. -/
theorem sum_pow_dirDeg_mul {R : Type*} [CommSemiring R] (𝔅 : Finset Bond) (N : ℕ) (c : R)
    (g : (Bond →₀ ℕ) → R) :
    ∑ μ ∈ 𝔅.finsuppAntidiag N, c ^ dirDeg μ * g μ =
      ∑ K ∈ Finset.range (N + 1),
        c ^ K * ∑ μ ∈ (𝔅.finsuppAntidiag N).filter (fun μ ↦ dirDeg μ = K), g μ := by
  have hmaps : ∀ μ ∈ 𝔅.finsuppAntidiag N, dirDeg μ ∈ Finset.range (N + 1) := by
    intro μ hμ
    have h1 := dirDeg_le_degree μ
    rw [degree_eq_of_mem_finsuppAntidiag hμ] at h1
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ hμ ↦ by rw [(Finset.mem_filter.mp hμ).2]

/-! ### Polynomial identities in the weight -/

/-- Two polynomial expressions `Σ_K c^K A_K`, `Σ_K c^K B_K` with coefficients in a domain that
agree at all natural numbers `c` have the same coefficients. -/
theorem eq_of_forall_natCast_sum_pow_mul_eq {R : Type*} [CommRing R] [IsDomain R]
    (hinj : Function.Injective (Nat.cast : ℕ → R)) (N : ℕ) (A B : ℕ → R)
    (h : ∀ c : ℕ, ∑ K ∈ Finset.range (N + 1), (c : R) ^ K * A K =
      ∑ K ∈ Finset.range (N + 1), (c : R) ^ K * B K) {K : ℕ} (hK : K ≤ N) : A K = B K := by
  classical
  have hroot : ∀ c : ℕ, (∑ K ∈ Finset.range (N + 1),
      Polynomial.C (A K - B K) * Polynomial.X ^ K : R[X]).IsRoot (c : R) := by
    intro c
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h1 := h c
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun K _ ↦ by ring
  have hp0 := Polynomial.eq_zero_of_infinite_isRoot _
    (Set.infinite_of_injective_forall_mem hinj hroot)
  have hc := congrArg (fun q : R[X] ↦ q.coeff K) hp0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_of_le hK, ↓reduceIte] at hc
  exact sub_eq_zero.mp hc

/-- The natural numbers embed into `ℚ⸨X⸩`. -/
theorem natCast_laurent_injective : Function.Injective (Nat.cast : ℕ → ℚ⸨X⸩) := by
  intro a b h
  have h' : (HahnSeries.C (a : ℚ) : ℚ⸨X⸩) = HahnSeries.C (b : ℚ) := by
    rw [map_natCast, map_natCast]
    exact h
  exact_mod_cast HahnSeries.C_injective h'

/-! ### Coefficients of the weighted specialisations -/

/-- The coefficients of the weighted specialisation of a series in the bond variables. -/
theorem coeff_bondTransW (c N : ℕ) (𝔅 : Finset Bond) (f : BondSeries) :
    PowerSeries.coeff N (bondTransW c 𝔅 f) =
      ratSq (∑ μ ∈ 𝔅.finsuppAntidiag N,
        (c : RatFunc ℚ) ^ dirDeg μ * MvPowerSeries.coeff μ f) := by
  rw [bondTransW, RingHom.comp_apply, RingHom.comp_apply, PowerSeries.coeff_map,
    coeff_bondTransHom]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [MvPowerSeries.coeff_rescale, prod_dirWt_pow]

/-- The sum of the coefficients of `log λ` of the per-bond strip with cross-section `Ω` (and
all bonds of `Ω`) at the exponents of total degree `N` with `K` bonds of direction `2`. -/
noncomputable def bondDirSum (Ω : Finset Site) (N K : ℕ) : RatFunc ℚ :=
  ∑ μ ∈ ((bonds Ω).finsuppAntidiag N).filter (fun μ ↦ dirDeg μ = K),
    MvPowerSeries.coeff μ (bondLogLam Ω (bonds Ω))

/-- The coefficients of the weighted specialisation of `log λ`, sorted by `dirDeg`. -/
theorem coeff_bondTransW_bondLogLam (c N : ℕ) (Ω : Finset Site) :
    PowerSeries.coeff N (bondTransW c (bonds Ω) (bondLogLam Ω (bonds Ω))) =
      ratSq (∑ K ∈ Finset.range (N + 1), (c : RatFunc ℚ) ^ K * bondDirSum Ω N K) := by
  rw [coeff_bondTransW, sum_pow_dirDeg_mul]
  rfl

/-- The slices of a three-variable series with the variable `z` rescaled by `c`. -/
theorem slice_rescale_dirWt (c : ℕ) (F : MvPowerSeries (Fin 3) ℚ) (j k : ℕ) :
    slice (MvPowerSeries.rescale (fun d ↦ dirWt ℚ c d) F) j k = (c : ℚ⟦X⟧) ^ k * slice F j k := by
  have hc : (c : ℚ⟦X⟧) ^ k = PowerSeries.C ((c : ℚ) ^ k) := by simp
  ext a
  rw [hc, PowerSeries.coeff_C_mul, coeff_slice, coeff_slice, MvPowerSeries.coeff_rescale,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp [expo, dirWt]

/-- The coefficients of the weighted specialisation of a three-variable series. -/
theorem coeff_transHomW (c N : ℕ) (F : MvPowerSeries (Fin 3) ℚ) :
    PowerSeries.coeff N (transHomW c F) =
      ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (c : ℚ⟦X⟧) ^ p.2 * slice F p.1 p.2 : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  rw [transHomW, RingHom.comp_apply, RingHom.comp_apply, PowerSeries.coeff_map, coeff_transHom,
    transSlice]
  exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ slice_rescale_dirWt c F p.1 p.2)

/-- The even contraction commutes with multiplication by a constant. -/
theorem evenContract_natCast_pow_mul (c k : ℕ) (g : ℚ⟦X⟧) :
    evenContract ((c : ℚ⟦X⟧) ^ k * g) = (c : ℚ⟦X⟧) ^ k * evenContract g := by
  have hc : (c : ℚ⟦X⟧) ^ k = PowerSeries.C ((c : ℚ) ^ k) := by simp
  ext a
  rw [hc, coeff_evenContract, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_evenContract]

/-! ### The graded bridge -/

/-- **The direction-graded bridge.** For the cross-section `W × W'` and `K ≤ N`, the sum of the
coefficients of `log λ` of the per-bond strip at the exponents with `N - K` bonds of direction
`1` and `K` bonds of direction `2` is a rational function of `q` whose expansion at `q = 0` is
`Σ_a c_a q^a`, with `c_a` the coefficient of `x^{2a} y^{N-K} z^K` in `log (stripRatio W W')`. -/
theorem coe_bondDirSum (W W' N : ℕ) {K : ℕ} (hK : K ≤ N) :
    ((bondDirSum (crossSection W W') N K : RatFunc ℚ) : ℚ⸨X⸩) =
      ((evenContract (slice ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) (N - K) K) :
        ℚ⟦X⟧) : ℚ⸨X⸩) := by
  refine eq_of_forall_natCast_sum_pow_mul_eq natCast_laurent_injective N
    (fun K ↦ ((bondDirSum (crossSection W W') N K : RatFunc ℚ) : ℚ⸨X⸩))
    (fun K ↦ ((evenContract (slice ((PowerSeries.log ℚ).subst (stripRatio W W' - 1))
      (N - K) K) : ℚ⟦X⟧) : ℚ⸨X⸩)) (fun c ↦ ?_) hK
  have h := congrArg (PowerSeries.coeff N) (bondTransW_bondLogLam c W W')
  rw [coeff_bondTransW_bondLogLam, coeff_transHomW] at h
  have h' := coe_eq_evenContract_of_ratSq_eq h
  rw [evenContract_sum] at h'
  simp only [evenContract_natCast_pow_mul, map_sum, map_mul, map_pow, map_natCast] at h'
  have hsw := Finset.Nat.sum_antidiagonal_swap (n := N) (f := fun p : ℕ × ℕ ↦
    (c : ℚ⸨X⸩) ^ p.2 * ((evenContract (slice ((PowerSeries.log ℚ).subst
      (stripRatio W W' - 1)) p.1 p.2) : ℚ⟦X⟧) : ℚ⸨X⸩))
  have hr := Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun K J : ℕ ↦
    (c : ℚ⸨X⸩) ^ K * ((evenContract (slice ((PowerSeries.log ℚ).subst
      (stripRatio W W' - 1)) J K) : ℚ⟦X⟧) : ℚ⸨X⸩)) N
  exact h'.trans (hsw.symm.trans hr)

end Ising3D
