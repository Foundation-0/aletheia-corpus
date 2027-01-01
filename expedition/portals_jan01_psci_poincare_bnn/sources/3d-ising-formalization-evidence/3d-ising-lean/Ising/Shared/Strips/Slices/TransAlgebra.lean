import Ising.Shared.Foundations.Prelude

/-!
# Algebraic tools for the bridge between the per-bond strip and the three-variable strip

Three independent pieces of algebra, none of which mentions the lattice:

* `powerSeries_eigen_unique`: uniqueness of the formal eigenpair `(λ, v)` of a finite matrix
  `t` of power series in one variable `Y` over a domain, on the branch of a distinguished
  index `o` (`λ = 1 + O(Y)`, `v_o = 1`, `v_i = O(Y)` otherwise), when the matrix is diagonal at
  `Y = 0` with diagonal entries `d_i`, `d_o = 1` and `d_i ≠ 1` for `i ≠ o`;
* `ringHom_log_subst`: a ring homomorphism from multivariate power series to power series in
  one variable that sends a series `Y` without constant term to a series without constant term
  commutes with the substitution of `Y` into a power series with rational coefficients (for
  instance with `log (1 + Y)`);
* `laurentSq`, `ratSq`: the substitution `q ↦ X²` from rational functions in `q` to Laurent
  series in `X`, and the way back (`coe_eq_evenContract_of_ratSq_eq`).
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### Uniqueness of a formal eigenpair in one transverse variable -/

/-- The coefficient of degree `n` of a product with its leading term `f(0) g_n` removed only
depends on the coefficients of the factors below `n` and on the term `f_n g(0)`. -/
theorem powerSeries_coeff_mul_sub_eq {K : Type*} [CommRing K] {f f' g g' : PowerSeries K}
    {n : ℕ} (hf : ∀ m < n, PowerSeries.coeff m f = PowerSeries.coeff m f')
    (hg : ∀ m < n, PowerSeries.coeff m g = PowerSeries.coeff m g')
    (h0 : PowerSeries.coeff n f * PowerSeries.constantCoeff g =
      PowerSeries.coeff n f' * PowerSeries.constantCoeff g') :
    PowerSeries.coeff n (f * g) - PowerSeries.constantCoeff f * PowerSeries.coeff n g =
      PowerSeries.coeff n (f' * g') - PowerSeries.constantCoeff f' * PowerSeries.coeff n g' := by
  have hmem : ((0, n) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem,
    ← Finset.add_sum_erase _ _ hmem]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h2 : p.2 < n := by
    rcases Nat.lt_or_ge p.2 n with h | h
    · exact h
    · exact absurd (Prod.ext (show p.1 = 0 by omega) (show p.2 = n by omega)) hne
  rcases Nat.lt_or_ge p.1 n with h1 | h1
  · rw [hf _ h1, hg _ h2]
  · have ha : p.1 = n := by omega
    have hb : p.2 = 0 := by omega
    rw [ha, hb, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]

/-- Uniqueness of the formal eigenpair on the branch of the index `o`. Let `t i j` be power
series over a domain `K` whose constant coefficients form a diagonal matrix `diag (d i)` on the
finite index set `s`, with `d o = 1` and `d i ≠ 1` for `i ≠ o`. Two pairs `(lam, v)`, `(lam', v')`
with `lam = 1 + O(Y)`, `v o = 1`, `v i = O(Y)` for `i ≠ o` and
`lam * v i = Σ_{j ∈ s} t i j * v j` for all `i ∈ s` coincide (on `s`). -/
theorem powerSeries_eigen_unique {K : Type*} [CommRing K] [IsDomain K] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (o : ι) (ho : o ∈ s) (t : ι → ι → PowerSeries K) (d : ι → K)
    (ht : ∀ i ∈ s, ∀ j ∈ s, PowerSeries.constantCoeff (t i j) = if i = j then d j else 0)
    (hdo : d o = 1) (hd : ∀ i ∈ s, i ≠ o → d i ≠ 1)
    {lam lam' : PowerSeries K} {v v' : ι → PowerSeries K}
    (hl : PowerSeries.constantCoeff lam = 1) (hvo : v o = 1)
    (hv : ∀ i ∈ s, i ≠ o → PowerSeries.constantCoeff (v i) = 0)
    (he : ∀ i ∈ s, lam * v i = ∑ j ∈ s, t i j * v j)
    (hl' : PowerSeries.constantCoeff lam' = 1) (hvo' : v' o = 1)
    (hv' : ∀ i ∈ s, i ≠ o → PowerSeries.constantCoeff (v' i) = 0)
    (he' : ∀ i ∈ s, lam' * v' i = ∑ j ∈ s, t i j * v' j) :
    lam = lam' ∧ ∀ i ∈ s, v i = v' i := by
  have hc : ∀ j ∈ s, PowerSeries.constantCoeff (v j) = PowerSeries.constantCoeff (v' j) := by
    intro j hj
    by_cases hjo : j = o
    · rw [hjo, hvo, hvo']
    · rw [hv j hj hjo, hv' j hj hjo]
  have hdiag : ∀ n, ∀ i ∈ s, ∀ w : ι → PowerSeries K,
      ∑ j ∈ s, PowerSeries.constantCoeff (t i j) * PowerSeries.coeff n (w j) =
        d i * PowerSeries.coeff n (w i) := by
    intro n i hi w
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [ht i hi j hj]]
    simp [ite_mul, Finset.sum_ite_eq, hi]
  have key : ∀ n, PowerSeries.coeff n lam = PowerSeries.coeff n lam' ∧
      ∀ i ∈ s, PowerSeries.coeff n (v i) = PowerSeries.coeff n (v' i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    have hB : ∀ i ∈ s, ∀ j ∈ s,
        PowerSeries.coeff n (t i j * v j) -
            PowerSeries.constantCoeff (t i j) * PowerSeries.coeff n (v j) =
          PowerSeries.coeff n (t i j * v' j) -
            PowerSeries.constantCoeff (t i j) * PowerSeries.coeff n (v' j) :=
      fun i _ j hj ↦ powerSeries_coeff_mul_sub_eq (fun _ _ ↦ rfl) (fun m hm ↦ (ih m hm).2 j hj)
        (by rw [hc j hj])
    have hrow : ∀ i ∈ s, PowerSeries.coeff n (lam * v i) - d i * PowerSeries.coeff n (v i) =
        PowerSeries.coeff n (lam' * v' i) - d i * PowerSeries.coeff n (v' i) := by
      intro i hi
      have e1 := congrArg (PowerSeries.coeff n) (he i hi)
      have e2 := congrArg (PowerSeries.coeff n) (he' i hi)
      rw [map_sum] at e1 e2
      have hs := Finset.sum_congr rfl (hB i hi)
      rwa [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hdiag n i hi v, hdiag n i hi v', ← e1,
        ← e2] at hs
    have hlam : PowerSeries.coeff n lam = PowerSeries.coeff n lam' := by
      have h := hrow o ho
      rw [hvo, hvo', mul_one, mul_one, hdo] at h
      linear_combination h
    refine ⟨hlam, fun i hi ↦ ?_⟩
    by_cases hio : i = o
    · rw [hio, hvo, hvo']
    · have hA := powerSeries_coeff_mul_sub_eq (f := lam) (f' := lam') (g := v i) (g' := v' i)
        (n := n) (fun m hm ↦ (ih m hm).1) (fun m hm ↦ (ih m hm).2 i hi)
        (by rw [hv i hi hio, hv' i hi hio, mul_zero, mul_zero])
      rw [hl, hl'] at hA
      have h3 : (1 - d i) * (PowerSeries.coeff n (v i) - PowerSeries.coeff n (v' i)) = 0 := by
        linear_combination hrow i hi - hA
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left
        (sub_ne_zero.mpr (hd i hi hio).symm))
  exact ⟨PowerSeries.ext fun n ↦ (key n).1, fun i hi ↦ PowerSeries.ext fun n ↦ (key n).2 i hi⟩

/-! ### Ring homomorphisms and substitution into a one-variable series -/

/-- A ring homomorphism `φ` from multivariate power series to power series in one variable
commutes with the substitution of `Y` into a power series `g` with rational coefficients,
provided `Y` and `φ Y` have no constant term: `φ (g(Y)) = g(φ Y)`. (No continuity is assumed:
modulo `Y ^ (N + 1)` the series `g(Y)` is a polynomial in `Y`, and `φ (Y ^ (N + 1) * _)` has no
term of degree `≤ N`.) -/
theorem ringHom_log_subst {σ R K : Type*} [CommRing R] [Algebra ℚ R] [CommRing K] [Algebra ℚ K]
    (φ : MvPowerSeries σ R →+* PowerSeries K) {Y : MvPowerSeries σ R}
    (hY : MvPowerSeries.constantCoeff Y = 0) (hφ : PowerSeries.constantCoeff (φ Y) = 0)
    (g : PowerSeries ℚ) : φ (g.subst Y) = g.subst (φ Y) := by
  have ha : PowerSeries.HasSubst Y := PowerSeries.HasSubst.of_constantCoeff_zero hY
  have hb : PowerSeries.HasSubst (φ Y) := PowerSeries.HasSubst.of_constantCoeff_zero' hφ
  ext1 N
  have hg := PowerSeries.eq_shift_mul_X_pow_add_trunc (N + 1) g
  rw [hg, PowerSeries.subst_add ha, PowerSeries.subst_mul ha, PowerSeries.subst_pow ha,
    PowerSeries.subst_X ha, PowerSeries.subst_coe ha, PowerSeries.subst_add hb,
    PowerSeries.subst_mul hb, PowerSeries.subst_pow hb, PowerSeries.subst_X hb,
    PowerSeries.subst_coe hb, map_add, map_mul, map_pow,
    ← φ.toRatAlgHom_apply (Polynomial.aeval Y _), ← Polynomial.aeval_algHom_apply,
    φ.toRatAlgHom_apply]
  obtain ⟨c, hc⟩ := pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hφ) (N + 1)
  have key : ∀ f : PowerSeries K, PowerSeries.coeff N (f * φ Y ^ (N + 1)) = 0 := by
    intro f
    rw [hc, mul_left_comm, PowerSeries.coeff_X_pow_mul']
    simp
  rw [map_add, map_add, key, key]

/-! ### The substitution `q = X²` -/

/-- The even contraction `Σ_a c_a X^a ↦ Σ_a c_{2a} X^a` of a power series. -/
noncomputable def evenContract (g : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun a ↦ PowerSeries.coeff (2 * a) g

/-- The coefficients of the even contraction. -/
theorem coeff_evenContract (g : ℚ⟦X⟧) (a : ℕ) :
    PowerSeries.coeff a (evenContract g) = PowerSeries.coeff (2 * a) g := by
  rw [evenContract, PowerSeries.coeff_mk]

/-- The even contraction is additive. -/
theorem evenContract_add (g h : ℚ⟦X⟧) :
    evenContract (g + h) = evenContract g + evenContract h := by
  ext a
  simp [coeff_evenContract]

/-- The even contraction of a finite sum. -/
theorem evenContract_sum {ι : Type*} (s : Finset ι) (g : ι → ℚ⟦X⟧) :
    evenContract (∑ i ∈ s, g i) = ∑ i ∈ s, evenContract (g i) := by
  ext a
  simp [coeff_evenContract]

/-- Doubling is injective on `ℤ`. -/
theorem two_mul_injective_int : Function.Injective (AddMonoidHom.mulLeft (2 : ℤ)) :=
  fun a b h ↦ by simpa using h

/-- Doubling reflects the order of `ℤ`. -/
theorem two_mul_le_two_mul_iff_int (a b : ℤ) :
    AddMonoidHom.mulLeft (2 : ℤ) a ≤ AddMonoidHom.mulLeft (2 : ℤ) b ↔ a ≤ b := by
  simp

/-- The substitution `X ↦ X²` on Laurent series: `Σ_n c_n X^n ↦ Σ_n c_n X^{2n}`. -/
noncomputable def laurentSq : ℚ⸨X⸩ →+* ℚ⸨X⸩ :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (2 : ℤ)) two_mul_injective_int
    two_mul_le_two_mul_iff_int

/-- The coefficients of `g(X²)` at even exponents. -/
theorem coeff_laurentSq_two_mul (g : ℚ⸨X⸩) (n : ℤ) :
    (laurentSq g).coeff (2 * n) = g.coeff n :=
  HahnSeries.embDomain_coeff (f := ⟨⟨AddMonoidHom.mulLeft (2 : ℤ), two_mul_injective_int⟩,
    two_mul_le_two_mul_iff_int _ _⟩) (x := g) (a := n)

/-- `laurentSq` on monomials. -/
theorem laurentSq_single (n : ℤ) (c : ℚ) :
    laurentSq (HahnSeries.single n c) = HahnSeries.single (2 * n) c :=
  HahnSeries.embDomain_single (f := ⟨⟨AddMonoidHom.mulLeft (2 : ℤ), two_mul_injective_int⟩,
    two_mul_le_two_mul_iff_int _ _⟩) (g := n) (r := c)

open scoped RatFunc in
/-- The substitution `q ↦ X²` from rational functions in `q` to Laurent series in `X`:
the Laurent expansion at `0` of `f(X²)`. -/
noncomputable def ratSq : RatFunc ℚ →+* ℚ⸨X⸩ :=
  laurentSq.comp (algebraMap (RatFunc ℚ) ℚ⸨X⸩)

/-- `ratSq f` is `laurentSq` of the Laurent expansion of `f`. -/
theorem ratSq_apply (f : RatFunc ℚ) : ratSq f = laurentSq (f : ℚ⸨X⸩) := rfl

/-- `ratSq` sends `q` to `X²`. -/
theorem ratSq_X : ratSq RatFunc.X = (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ 2 := by
  rw [ratSq_apply, RatFunc.coe_X, laurentSq_single, HahnSeries.single_pow]
  simp

/-- The way back from `q = X²`: if the Laurent series `f(X²)` is the power series `g`, then the
Laurent expansion of the rational function `f` is the even contraction of `g`. -/
theorem coe_eq_evenContract_of_ratSq_eq {f : RatFunc ℚ} {g : ℚ⟦X⟧}
    (h : ratSq f = ((g : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (f : ℚ⸨X⸩) = ((evenContract g : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  ext n
  rw [← coeff_laurentSq_two_mul, ← ratSq_apply, h, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  by_cases hn : n < 0
  · have h2 : 2 * n < 0 := by omega
    simp only [hn, h2, ↓reduceIte]
  · have h2 : ¬ 2 * n < 0 := by omega
    simp only [hn, h2, ↓reduceIte, coeff_evenContract, Int.natAbs_mul]
    rfl

/-- Powers of the Laurent variable are different from `1`. -/
theorem single_one_pow_ne_one {k : ℕ} (hk : k ≠ 0) :
    (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ k ≠ 1 := by
  intro h
  have hk' : (0 : ℤ) ≠ (k : ℤ) := by exact_mod_cast hk.symm
  have h0 := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff 0) h
  simp [HahnSeries.single_pow, HahnSeries.coeff_single_of_ne hk'] at h0

end Ising3D
