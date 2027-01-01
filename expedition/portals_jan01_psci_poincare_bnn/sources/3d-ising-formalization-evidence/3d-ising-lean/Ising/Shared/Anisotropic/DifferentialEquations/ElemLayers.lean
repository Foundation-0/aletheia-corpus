import Ising.Shared.Anisotropic.DifferentialEquations.Core

/-!
# Layers of constants and of one-variable substitutions; transcendence over rational layers

Layer computations used for the elementary part `h₀ = ln 2 - ½ ln(1 - q) - ln(1 - u)`
(statement C24 of `Challenge_full.lean`):

* `adeElem_uLayer_C`, `adeElem_uLayer_subst_neg_X_zero`, `adeElem_uLayer_subst_neg_X_one` — the
  layers of a constant, of `f(-q)` (only the layer `0`, equal to `f(-q)`) and of `f(-u)` (all
  layers are constants);
* `adeElemLayerSubring S` — the subring of the two-variable series all of whose layers lie in a
  subring `S` of `ℂ⟦q⟧`;
* `adeElem_eq_zero_of_eval_qConst_eq_zero` — a series `M` in `q` alone whose layer `0` is not
  algebraic over `ℂ[q]` is transcendental over the ring of two-variable series with rational
  layers.

See `ChallengeElemNoADE.lean`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The exponent `q^a uⁿ` is `0` iff `a = 0` and `n = 0`. -/
theorem adeElem_index_eq_zero_iff (a n : ℕ) :
    (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) = 0 ↔ a = 0 ∧ n = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) h,
      by simpa using congrArg (fun m : Fin 2 →₀ ℕ ↦ m 1) h⟩
  · rintro ⟨rfl, rfl⟩
    ext i
    fin_cases i <;> rfl

/-- The layers of a constant: the constant in layer `0`, and `0` elsewhere. -/
theorem adeElem_uLayer_C (n : ℕ) (c : ℂ) :
    uLayer n (MvPowerSeries.C c : MvPowerSeries (Fin 2) ℂ) =
      if n = 0 then PowerSeries.C c else 0 := by
  classical
  ext a
  rw [coeff_uLayer, MvPowerSeries.coeff_C]
  by_cases hn : n = 0
  · subst hn
    simp [adeElem_index_eq_zero_iff, PowerSeries.coeff_C]
  · simp [adeElem_index_eq_zero_iff, hn]

/-- The two-variable series all of whose layers lie in a subring `S` of `ℂ⟦q⟧`. -/
noncomputable def adeElemLayerSubring (S : Subring ℂ⟦X⟧) :
    Subring (MvPowerSeries (Fin 2) ℂ) where
  carrier := {H | ∀ n, uLayer n H ∈ S}
  mul_mem' := by
    intro G H hG hH n
    rw [uLayer_mul]
    exact Subring.sum_mem _ fun p _ ↦ Subring.mul_mem _ (hG p.1) (hH p.2)
  one_mem' := by
    intro n
    rw [← map_one (MvPowerSeries.C (σ := Fin 2) (R := ℂ)), adeElem_uLayer_C]
    split_ifs
    · rw [map_one]
      exact Subring.one_mem _
    · exact Subring.zero_mem _
  add_mem' := by
    intro G H hG hH n
    rw [map_add]
    exact Subring.add_mem _ (hG n) (hH n)
  zero_mem' := by
    intro n
    rw [map_zero]
    exact Subring.zero_mem _
  neg_mem' := by
    intro G hG n
    rw [map_neg]
    exact Subring.neg_mem _ (hG n)

/-- Membership in `adeElemLayerSubring S`: all layers lie in `S`. -/
theorem mem_adeElemLayerSubring {S : Subring ℂ⟦X⟧} {H : MvPowerSeries (Fin 2) ℂ} :
    H ∈ adeElemLayerSubring S ↔ ∀ n, uLayer n H ∈ S :=
  Iff.rfl

/-- Multiplying by a series `Z` in `q` alone (all layers but the `0`-th vanish) multiplies every
layer by `Z_0`. -/
theorem adeElem_uLayer_mul_qConst {H Z : MvPowerSeries (Fin 2) ℂ}
    (hZ : ∀ n, n ≠ 0 → uLayer n Z = 0) (n : ℕ) :
    uLayer n (H * Z) = uLayer n H * uLayer 0 Z := by
  rw [uLayer_mul, Finset.sum_eq_single (n, 0)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only at hij
    have hj : j ≠ 0 := by
      rintro rfl
      apply hne
      rw [add_zero] at hij
      rw [hij]
    rw [hZ j hj, mul_zero]
  · intro h
    exfalso
    apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact add_zero n

/-- Multiplying by a power of a series `M` in `q` alone multiplies every layer by the power of
`M_0`. -/
theorem adeElem_uLayer_mul_pow_qConst {M : MvPowerSeries (Fin 2) ℂ}
    (hM : ∀ n, n ≠ 0 → uLayer n M = 0) (H : MvPowerSeries (Fin 2) ℂ) (k n : ℕ) :
    uLayer n (H * M ^ k) = uLayer n H * uLayer 0 M ^ k := by
  induction k generalizing H with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_one]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, adeElem_uLayer_mul_qConst hM, ih, pow_succ, mul_assoc]

/-- The coefficients of `f(-x_i)`: only the pure powers of `x_i` occur. -/
theorem adeElem_coeff_subst_neg_X (f : ℂ⟦X⟧) (i : Fin 2) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (f.subst (-(MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ))) =
      if e = Finsupp.single i (e i) then (-1) ^ e i * PowerSeries.coeff (e i) f else 0 := by
  classical
  have hsub : PowerSeries.HasSubst (-(MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have hterm : ∀ d : ℕ, PowerSeries.coeff d f •
      MvPowerSeries.coeff e ((-(MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ)) ^ d) =
        if e = Finsupp.single i d then (-1) ^ d * PowerSeries.coeff d f else 0 := by
    intro d
    rw [← neg_one_smul ℂ (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ), smul_pow,
      MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X_pow, smul_eq_mul]
    split_ifs
    · ring
    · ring
  rw [PowerSeries.coeff_subst hsub, finsum_eq_single _ (e i)]
  · exact hterm (e i)
  · intro d hd
    have hne : ¬ e = Finsupp.single i d := fun he ↦ hd (by rw [he, Finsupp.single_eq_same])
    rw [hterm d]
    simp only [hne, ite_false]

/-- The layers of `f(-q)`: only the layer `0`, which is `f(-q)`. -/
theorem adeElem_uLayer_subst_neg_X_zero (f : ℂ⟦X⟧) (n : ℕ) :
    uLayer n (f.subst (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ))) =
      if n = 0 then PowerSeries.rescale (-1) f else 0 := by
  ext a
  rw [coeff_uLayer, adeElem_coeff_subst_neg_X]
  have h : (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) =
      Finsupp.single 0 ((Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) 0) ↔ n = 0 := by
    constructor
    · intro h
      simpa using congrArg (fun m : Fin 2 →₀ ℕ ↦ m 1) h
    · rintro rfl
      ext i
      fin_cases i <;> simp
  split_ifs with h1 h2 h2
  · rw [PowerSeries.coeff_rescale]
    simp
  · exact absurd (h.mp h1) h2
  · exact absurd (h.mpr h2) h1
  · rw [map_zero]

/-- The layers of `f(-u)` are constants: the `n`-th is `(-1)ⁿ fₙ`. -/
theorem adeElem_uLayer_subst_neg_X_one (f : ℂ⟦X⟧) (n : ℕ) :
    uLayer n (f.subst (-(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ))) =
      PowerSeries.C ((-1) ^ n * PowerSeries.coeff n f) := by
  ext a
  rw [coeff_uLayer, adeElem_coeff_subst_neg_X, PowerSeries.coeff_C]
  have h : (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) =
      Finsupp.single 1 ((Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) 1) ↔ a = 0 := by
    constructor
    · intro h
      simpa using congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
    · rintro rfl
      ext i
      fin_cases i <;> simp
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (h.mp h1) h2
  · exact absurd (h.mpr h2) h1
  · rfl

/-- A differential subring is closed under iterated derivatives. -/
theorem adeElem_iterDeriv_mem {𝒮 : Subring ℂ⟦X⟧} (h𝒮 : IsDiffSubring 𝒮) {S : ℂ⟦X⟧}
    (hS : S ∈ 𝒮) (b : ℕ) : iterDeriv b S ∈ 𝒮 := by
  induction b with
  | zero => exact hS
  | succ b ih =>
    rw [iterDeriv, Function.iterate_succ_apply']
    exact h𝒮.2 _ ih

/-- A differential subring contains the constants. -/
theorem adeElem_C_mem {𝒮 : Subring ℂ⟦X⟧} (h𝒮 : IsDiffSubring 𝒮) (c : ℂ) :
    PowerSeries.C c ∈ 𝒮 := by
  rw [← Polynomial.coe_C]
  exact h𝒮.1 _

/-- The jets of a series with layers in a differential subring `𝒮` have layers in `𝒮`. -/
theorem adeElem_jetFamily_mem {𝒮 : Subring ℂ⟦X⟧} (h𝒮 : IsDiffSubring 𝒮)
    {G : MvPowerSeries (Fin 2) ℂ} (hG : G ∈ adeElemLayerSubring 𝒮) (i : ℕ × ℕ) :
    jetFamily G i ∈ adeElemLayerSubring 𝒮 := by
  intro n
  rw [jetFamily, uLayer_mixedJet]
  exact Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ n) _)
    (adeElem_iterDeriv_mem h𝒮 (hG n) _)

/-- Let `Z` be a series in `q` alone whose layer `0` has its derivative in the differential
subring `𝒮`. Then every jet `δ^a ∂_q^b Z` with `(a, b) ≠ (0, 0)` has all its layers in `𝒮`. -/
theorem adeElem_jetFamily_qConst_mem {𝒮 : Subring ℂ⟦X⟧} (h𝒮 : IsDiffSubring 𝒮)
    {Z : MvPowerSeries (Fin 2) ℂ} (hZ : ∀ n, n ≠ 0 → uLayer n Z = 0)
    (hZ' : PowerSeries.derivative (uLayer 0 Z) ∈ 𝒮) {i : ℕ × ℕ} (hi : i ≠ (0, 0)) :
    jetFamily Z i ∈ adeElemLayerSubring 𝒮 := by
  intro n
  rw [jetFamily, uLayer_mixedJet]
  by_cases hn : n = 0
  · subst hn
    by_cases ha : i.1 = 0
    · have hb : i.2 ≠ 0 := fun hb ↦ hi (Prod.ext ha hb)
      obtain ⟨b, hb'⟩ := Nat.exists_eq_succ_of_ne_zero hb
      rw [ha, pow_zero, one_mul, hb', iterDeriv, Function.iterate_succ_apply]
      exact adeElem_iterDeriv_mem h𝒮 hZ' b
    · rw [Nat.cast_zero, zero_pow ha, zero_mul]
      exact Subring.zero_mem _
  · rw [hZ n hn, iterDeriv, Function.iterate_fixed (map_zero _), mul_zero]
    exact Subring.zero_mem _

/-- `fracSeries` is monotone in the submonoid of denominators. -/
theorem adeElem_fracSeries_mono {M M' : Submonoid ℂ[X]} (h : M ≤ M') :
    fracSeries M ≤ fracSeries M' := by
  rintro S ⟨N, D, hD, hS⟩
  exact ⟨N, D, h hD, hS⟩

/-- `adeElemLayerSubring` is monotone. -/
theorem adeElemLayerSubring_mono {S S' : Subring ℂ⟦X⟧} (h : S ≤ S') :
    adeElemLayerSubring S ≤ adeElemLayerSubring S' :=
  fun _ hH n ↦ h (hH n)

/-- **Transcendence over the series with rational layers.** Let `M` be a two-variable series in
`q` alone (all its layers but the `0`-th vanish) whose layer `0` is not algebraic over `ℂ[q]`.
If a polynomial `W` in one variable, whose coefficients are two-variable series with rational
layers, vanishes at `M`, then `W = 0`. (Take the lowest non-zero layer of the coefficients: it
gives a non-trivial polynomial relation for `M_0` over the rational series.) -/
theorem adeElem_eq_zero_of_eval_qConst_eq_zero (M : MvPowerSeries (Fin 2) ℂ)
    (hM : ∀ n, n ≠ 0 → uLayer n M = 0) (hm : ¬ IsAlgebraic ℂ[X] (uLayer 0 M))
    (W : Polynomial (MvPowerSeries (Fin 2) ℂ))
    (hW : ∀ k n, uLayer n (W.coeff k) ∈ ratSeriesC) (h0 : W.eval M = 0) : W = 0 := by
  by_contra hne
  obtain ⟨k₁, hk₁⟩ : ∃ k, W.coeff k ≠ 0 :=
    ⟨W.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hne⟩
  obtain ⟨Λ, hΛ, k₀, hk₀⟩ := exists_least_uLayer_ne_zero (fun k ↦ W.coeff k) ⟨k₁, hk₁⟩
  have hk₀' : k₀ ∈ Finset.range (W.natDegree + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Polynomial.le_natDegree_of_ne_zero ?_
    intro hz
    exact hk₀ (by simp only [hz, map_zero])
  have hsum : ∑ k ∈ Finset.range (W.natDegree + 1),
      uLayer Λ (W.coeff k) * uLayer 0 M ^ k = 0 := by
    have h := congrArg (uLayer Λ) h0
    rw [Polynomial.eval_eq_sum_range, map_sum, map_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k _ ↦ (adeElem_uLayer_mul_pow_qConst hM _ k Λ).symm
  obtain ⟨D, hD, N, hN⟩ := exists_common_denom_ratSeriesC (Finset.range (W.natDegree + 1))
    (fun k ↦ uLayer Λ (W.coeff k)) (fun k _ ↦ hW k Λ)
  have hD' : (D : ℂ⟦X⟧) ≠ 0 := by
    rw [← Polynomial.coe_zero]
    exact fun hc ↦ hD (Polynomial.coe_injective ℂ hc)
  apply hm
  refine ⟨∑ k ∈ Finset.range (W.natDegree + 1), Polynomial.C (N k) * Polynomial.X ^ k, ?_, ?_⟩
  · intro hz
    have h1 := congrArg (fun q : Polynomial ℂ[X] ↦ q.coeff k₀) hz
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp only [Ne.symm hk, ite_false, mul_zero])
      (fun h ↦ absurd hk₀' h)] at h1
    simp only [ite_true, mul_one] at h1
    have h2 := hN k₀ hk₀'
    rw [h1, Polynomial.coe_zero] at h2
    exact hk₀ ((mul_eq_zero.mp h2).resolve_left hD')
  · rw [map_sum]
    have hterm : ∀ k ∈ Finset.range (W.natDegree + 1),
        Polynomial.aeval (uLayer 0 M) (Polynomial.C (N k) * Polynomial.X ^ k) =
          (D : ℂ⟦X⟧) * (uLayer Λ (W.coeff k) * uLayer 0 M ^ k) := by
      intro k hk
      rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id,
        id_eq, ← hN k hk, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum, mul_zero]

end Ising3D
