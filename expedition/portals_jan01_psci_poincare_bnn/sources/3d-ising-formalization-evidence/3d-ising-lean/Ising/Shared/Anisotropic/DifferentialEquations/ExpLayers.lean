import Ising.Shared.Anisotropic.DifferentialEquations.Layers

/-!
# The `u`-layers of `exp G`

For a two-variable series `G(q, u) = Σ_n G_n(q) uⁿ` with `G_0 = 0`, the layers of
`exp G = Σ_d G^d / d!` are `(exp G)_0 = 1` and, for `n ≥ 1`,
`(exp G)_n = G_n + (a polynomial with rational coefficients in the G_m, m < n)`:
the power `G^d` is divisible by `u^d`, so only `d ≤ n` contributes to the `n`-th layer, and the
`n`-th layer of `G^d`, `d ≥ 2`, only involves the layers `G_m` with `m < n`.

`adeExp_uLayer_exp_subst_sub_mem`: if a subring `𝒮` of the one-variable series contains the
constants and the layers `G_m`, `m < n`, then `(exp G)_n - G_n ∈ 𝒮`.

Used for statement C25 of `Challenge_full.lean`; see `ChallengeExpNoADE.lean`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

variable {R : Type*} [CommRing R]

/-- The layers of the constant series `1`: `1` in degree `0`, and `0` above. -/
theorem adeExp_uLayer_one (n : ℕ) :
    uLayer n (1 : MvPowerSeries (Fin 2) R) = if n = 0 then 1 else 0 := by
  classical
  ext a
  rw [coeff_uLayer, MvPowerSeries.coeff_one]
  have hiff : (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) = 0 ↔ a = 0 ∧ n = 0 := by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩
      ext i
      fin_cases i <;> simp
  simp only [hiff]
  by_cases hn : n = 0
  · simp [hn, PowerSeries.coeff_one]
  · simp [hn]

/-- A series whose layer `0` vanishes has no constant term. -/
theorem adeExp_constantCoeff_eq_zero {G : MvPowerSeries (Fin 2) R} (hG : uLayer 0 G = 0) :
    MvPowerSeries.constantCoeff G = 0 := by
  have h := congrArg (PowerSeries.coeff 0) hG
  rw [coeff_uLayer, map_zero] at h
  have h0 : (Finsupp.equivFunOnFinite.symm ![0, 0] : Fin 2 →₀ ℕ) = 0 := by
    ext i
    fin_cases i <;> simp
  rw [h0] at h
  exact h

/-- If the layer `0` of `G` vanishes, then `G^d` is divisible by `u^d`. -/
theorem adeExp_pow_mem_uIdeal {G : MvPowerSeries (Fin 2) R} (hG : uLayer 0 G = 0) (d : ℕ) :
    G ^ d ∈ uIdeal d := by
  have h1 : G ∈ uIdeal 1 := by
    rw [mem_uIdeal_iff]
    intro m hm
    have : m = 0 := by omega
    rw [this, hG]
  have h2 := Ideal.pow_mem_pow h1 d
  rwa [uIdeal, Ideal.span_singleton_pow, ← pow_mul, one_mul] at h2

/-- If the layer `0` of `G` vanishes, the layers of `G^d` below `d` vanish. -/
theorem adeExp_uLayer_pow_eq_zero {G : MvPowerSeries (Fin 2) R} (hG : uLayer 0 G = 0) {n d : ℕ}
    (h : n < d) : uLayer n (G ^ d) = 0 :=
  mem_uIdeal_iff.mp (adeExp_pow_mem_uIdeal hG d) n h

/-- The layers up to `N` of the powers of `G` lie in every subring that contains the layers of
`G` up to `N`. -/
theorem adeExp_uLayer_pow_mem (𝒮 : Subring R⟦X⟧) {G : MvPowerSeries (Fin 2) R} {N : ℕ}
    (h : ∀ m ≤ N, uLayer m G ∈ 𝒮) (e : ℕ) : ∀ j ≤ N, uLayer j (G ^ e) ∈ 𝒮 := by
  induction e with
  | zero =>
    intro j _
    rw [pow_zero, adeExp_uLayer_one]
    split_ifs
    · exact 𝒮.one_mem
    · exact 𝒮.zero_mem
  | succ e ih =>
    intro j hj
    rw [pow_succ, uLayer_mul]
    refine 𝒮.sum_mem fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    exact 𝒮.mul_mem (ih p.1 (by omega)) (h p.2 (by omega))

/-- If the layer `0` of `G` vanishes, the `n`-th layer of `G^d`, `d ≥ 2`, lies in every subring
that contains the layers of `G` below `n`. -/
theorem adeExp_uLayer_pow_mem_of_two_le (𝒮 : Subring R⟦X⟧) {G : MvPowerSeries (Fin 2) R}
    (hG : uLayer 0 G = 0) {n : ℕ} (h : ∀ m < n, uLayer m G ∈ 𝒮) {d : ℕ} (hd : 2 ≤ d) :
    uLayer n (G ^ d) ∈ 𝒮 := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [pow_succ, uLayer_mul]
  refine 𝒮.sum_mem fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h2 : p.2 = 0
  · rw [h2, hG, mul_zero]
    exact 𝒮.zero_mem
  by_cases h1 : p.1 = 0
  · rw [h1, adeExp_uLayer_pow_eq_zero hG (show 0 < e by omega), zero_mul]
    exact 𝒮.zero_mem
  · exact 𝒮.mul_mem
      (adeExp_uLayer_pow_mem 𝒮 (N := p.1) (fun m hm ↦ h m (by omega)) e p.1 le_rfl)
      (h p.2 (by omega))

variable [Algebra ℚ R]

/-- The layers of `exp G` when the layer `0` of `G` vanishes: only the powers `G^d`, `d ≤ n`,
contribute to the `n`-th layer. -/
theorem adeExp_uLayer_exp_subst {G : MvPowerSeries (Fin 2) R} (hG : uLayer 0 G = 0) {n N : ℕ}
    (hN : n < N) :
    uLayer n ((PowerSeries.exp R).subst G) = ∑ d ∈ Finset.range N,
      PowerSeries.C (algebraMap ℚ R (1 / (d.factorial : ℚ))) * uLayer n (G ^ d) := by
  ext a
  rw [coeff_uLayer, PowerSeries.coeff_subst
    (PowerSeries.HasSubst.of_constantCoeff_zero (adeExp_constantCoeff_eq_zero hG)),
    finsum_eq_sum_of_support_subset (s := Finset.range N)]
  · simp only [map_sum, PowerSeries.coeff_C_mul, coeff_uLayer, PowerSeries.coeff_exp,
      smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hd'
    apply hd
    have h := congrArg (PowerSeries.coeff a)
      (adeExp_uLayer_pow_eq_zero hG (show n < d by omega))
    rw [coeff_uLayer, map_zero] at h
    rw [h, smul_zero]

/-- **The layers of `exp G`.** Let the layer `0` of `G` vanish, and let `𝒮` be a subring of the
one-variable series containing the constants and the layers `G_m`, `m < n`. Then
`(exp G)_n - G_n ∈ 𝒮`. (For `n = 0` this says `(exp G)_0 = 1 ∈ 𝒮`.) -/
theorem adeExp_uLayer_exp_subst_sub_mem (𝒮 : Subring R⟦X⟧) (hC : ∀ c : R, PowerSeries.C c ∈ 𝒮)
    {G : MvPowerSeries (Fin 2) R} (hG : uLayer 0 G = 0) {n : ℕ}
    (h : ∀ m < n, uLayer m G ∈ 𝒮) :
    uLayer n ((PowerSeries.exp R).subst G) - uLayer n G ∈ 𝒮 := by
  have hsplit : uLayer n ((PowerSeries.exp R).subst G) - uLayer n G =
      ∑ d ∈ Finset.range (n + 2),
        (PowerSeries.C (algebraMap ℚ R (1 / (d.factorial : ℚ))) * uLayer n (G ^ d) -
          if d = 1 then uLayer n G else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (n + 2)) 1 fun _ ↦ uLayer n G,
      ← adeExp_uLayer_exp_subst hG (show n < n + 2 by omega)]
    simp
  rw [hsplit]
  refine 𝒮.sum_mem fun d _ ↦ ?_
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d
    · rw [pow_zero, adeExp_uLayer_one]
      simp only [zero_ne_one, ite_false, sub_zero]
      refine 𝒮.mul_mem (hC _) ?_
      split_ifs
      · exact 𝒮.one_mem
      · exact 𝒮.zero_mem
    · simp
  · have hd1 : d ≠ 1 := by omega
    simp only [hd1, ite_false, sub_zero]
    exact 𝒮.mul_mem (hC _) (adeExp_uLayer_pow_mem_of_two_le 𝒮 hG h hd)

end Ising3D
