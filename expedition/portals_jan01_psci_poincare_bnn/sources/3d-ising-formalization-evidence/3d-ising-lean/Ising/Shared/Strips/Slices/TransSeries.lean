import Ising.Shared.Consequences.DifferentialEquations.Slices
import Ising.Shared.Anisotropic.DifferentialEquations.Definitions
import Ising.Shared.Anisotropic.Rays.SeriesCoeff
import Ising.Shared.Strips.Slices.TransAlgebra

/-!
# The equal-transverse specialisation of the three-variable strip series

For a series `F(x, y, z)` the *transverse slice* `transSlice F N = Σ_{j+k=N} slice F j k` is the
coefficient of `Y^N` in `F(x, Y, Y)`, a power series in `x`; `transSeries F` collects them into a
power series in `Y` with coefficients in `ℚ⟦x⟧`, and `transHom` is the resulting ring
homomorphism (`x ↦` the coefficient variable, `y, z ↦ Y`).

The coefficients `T_n` of the equal-transverse germ `F(q, u) = f(q, u, u)` are the transverse
slices of the free energy, and with a common cross-section `(N + 1 - ε₀) × (N + 1 - ε₁)`,
`N ≥ 2n`, they are the mixed differences of the even contractions of the transverse slices of
degree `2n` of the logarithms of the limiting strip ratios
(`transverseCoeff_eq_strip`).
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### Transverse slices -/

/-- The transverse slice of total transverse degree `N`: the coefficient of `Y^N` in
`F(x, Y, Y)`, as a power series in `x`. -/
noncomputable def transSlice (F : MvPowerSeries (Fin 3) ℚ) (N : ℕ) : ℚ⟦X⟧ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, slice F p.1 p.2

/-- `F(x, Y, Y)` as a power series in `Y` with coefficients in `ℚ⟦x⟧`. -/
noncomputable def transSeries (F : MvPowerSeries (Fin 3) ℚ) : PowerSeries ℚ⟦X⟧ :=
  PowerSeries.mk (transSlice F)

/-- The coefficients of `transSeries`. -/
theorem coeff_transSeries (F : MvPowerSeries (Fin 3) ℚ) (N : ℕ) :
    PowerSeries.coeff N (transSeries F) = transSlice F N := by
  rw [transSeries, PowerSeries.coeff_mk]

/-- The coefficients of a transverse slice. -/
theorem coeff_transSlice (F : MvPowerSeries (Fin 3) ℚ) (N a : ℕ) :
    PowerSeries.coeff a (transSlice F N) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, MvPowerSeries.coeff (expo a p.1 p.2) F := by
  simp only [transSlice, map_sum, coeff_slice]

/-- The transverse slice of degree `0` is the slice `(0, 0)`. -/
theorem transSlice_zero (F : MvPowerSeries (Fin 3) ℚ) : transSlice F 0 = slice F 0 0 := by
  simp [transSlice]

/-- `transSeries` maps `0` to `0`. -/
theorem transSeries_zero : transSeries 0 = 0 := by
  ext N a
  simp [coeff_transSeries, coeff_transSlice]

/-- `transSeries` is additive. -/
theorem transSeries_add (F G : MvPowerSeries (Fin 3) ℚ) :
    transSeries (F + G) = transSeries F + transSeries G := by
  ext N a
  simp [coeff_transSeries, coeff_transSlice, Finset.sum_add_distrib]

/-- `transSeries` maps `1` to `1`. -/
theorem transSeries_one : transSeries 1 = 1 := by
  ext N a
  rw [coeff_transSeries, coeff_transSlice, PowerSeries.coeff_one]
  have hz : ∀ j k : ℕ, expo a j k = 0 ↔ a = 0 ∧ j = 0 ∧ k = 0 := by
    intro j k
    constructor
    · intro h
      exact ⟨DFunLike.congr_fun h 0, DFunLike.congr_fun h 1, DFunLike.congr_fun h 2⟩
    · rintro ⟨rfl, rfl, rfl⟩
      ext i
      fin_cases i <;> rfl
  simp only [MvPowerSeries.coeff_one, hz]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp
  · have h0 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal N, ¬ (a = 0 ∧ p.1 = 0 ∧ p.2 = 0) := by
      intro p hp h
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      omega
    rw [Finset.sum_eq_zero fun p hp ↦ by simp [h0 p hp]]
    simp [hN.ne']

/-- Regrouping a sum over the quadruples `(j₁, k₁, j₂, k₂)` with `j₁ + k₁ + j₂ + k₂ = N`: by the
pairs `(j₁ + j₂, k₁ + k₂)` on the left, by the pairs `(j₁ + k₁, j₂ + k₂)` on the right. -/
theorem sum_antidiagonal_range_range_regroup {M : Type*} [AddCommMonoid M] (N : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, ∑ j ∈ Finset.range (p.1 + 1),
        ∑ k ∈ Finset.range (p.2 + 1), f j k (p.1 - j) (p.2 - k) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal N,
        ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q.1,
          ∑ u ∈ Finset.HasAntidiagonal.antidiagonal q.2, f r.1 r.2 u.1 u.2 := by
  have hL : ∀ p : ℕ × ℕ, ∑ j ∈ Finset.range (p.1 + 1), ∑ k ∈ Finset.range (p.2 + 1),
      f j k (p.1 - j) (p.2 - k) = ∑ x ∈ Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1),
        f x.1 x.2 (p.1 - x.1) (p.2 - x.2) := fun p ↦ by rw [Finset.sum_product]
  have hR : ∀ q : ℕ × ℕ, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q.1,
      ∑ u ∈ Finset.HasAntidiagonal.antidiagonal q.2, f r.1 r.2 u.1 u.2 =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal q.1 ×ˢ
          Finset.HasAntidiagonal.antidiagonal q.2, f x.1.1 x.1.2 x.2.1 x.2.2 :=
    fun q ↦ by rw [Finset.sum_product]
  simp only [hL, hR]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x ↦ ⟨(x.2.1 + x.2.2, (x.1.1 - x.2.1) + (x.1.2 - x.2.2)),
      ((x.2.1, x.2.2), (x.1.1 - x.2.1, x.1.2 - x.2.2))⟩)
    (fun y ↦ ⟨(y.2.1.1 + y.2.2.1, y.2.1.2 + y.2.2.2), (y.2.1.1, y.2.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨j, k⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal, and_true] at hx ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨⟨j₁, k₁⟩, ⟨j₂, k₂⟩⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨j, k⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only [Sigma.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by omega, by omega⟩, HEq.rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨⟨j₁, k₁⟩, ⟨j₂, k₂⟩⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_product,
      Finset.HasAntidiagonal.mem_antidiagonal] at hy
    simp only [Sigma.mk.injEq, Prod.mk.injEq]
    refine ⟨⟨by omega, by omega⟩, heq_of_eq ?_⟩
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨⟨a, b⟩, ⟨j, k⟩⟩ _
    rfl

/-- `transSeries` is multiplicative: the transverse slices of a product are the convolution of
the transverse slices. -/
theorem transSeries_mul (F G : MvPowerSeries (Fin 3) ℚ) :
    transSeries (F * G) = transSeries F * transSeries G := by
  ext1 N
  rw [coeff_transSeries, PowerSeries.coeff_mul]
  simp only [coeff_transSeries, transSlice, slice_mul, Finset.sum_mul_sum]
  exact sum_antidiagonal_range_range_regroup N
    (fun j₁ k₁ j₂ k₂ ↦ slice F j₁ k₁ * slice G j₂ k₂)

/-- The equal-transverse specialisation `F(x, y, z) ↦ F(x, Y, Y)` as a ring homomorphism to
power series in `Y` over `ℚ⟦x⟧`. -/
noncomputable def transHom : MvPowerSeries (Fin 3) ℚ →+* PowerSeries ℚ⟦X⟧ where
  toFun := transSeries
  map_one' := transSeries_one
  map_mul' := transSeries_mul
  map_zero' := transSeries_zero
  map_add' := transSeries_add

/-- `transHom` is `transSeries`. -/
theorem transHom_apply (F : MvPowerSeries (Fin 3) ℚ) : transHom F = transSeries F := rfl

/-- The coefficients of `transHom`. -/
theorem coeff_transHom (F : MvPowerSeries (Fin 3) ℚ) (N : ℕ) :
    PowerSeries.coeff N (transHom F) = transSlice F N :=
  coeff_transSeries F N

/-- The constant coefficient of `transHom F` is the slice `(0, 0)` of `F`. -/
theorem constantCoeff_transHom (F : MvPowerSeries (Fin 3) ℚ) :
    PowerSeries.constantCoeff (transHom F) = slice F 0 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_transHom, transSlice_zero]

/-- The longitudinal variable `x` goes to the coefficient variable. -/
theorem transHom_X_zero :
    transHom (MvPowerSeries.X 0) = PowerSeries.C (PowerSeries.X : ℚ⟦X⟧) := by
  classical
  ext N a
  rw [coeff_transHom, coeff_transSlice, PowerSeries.coeff_C]
  have hz : ∀ j k : ℕ, expo a j k = Finsupp.single 0 1 ↔ a = 1 ∧ j = 0 ∧ k = 0 := by
    intro j k
    constructor
    · intro h
      exact ⟨by simpa [expo] using DFunLike.congr_fun h 0,
        by simpa [expo] using DFunLike.congr_fun h 1, by simpa [expo] using DFunLike.congr_fun h 2⟩
    · rintro ⟨rfl, rfl, rfl⟩
      ext i
      fin_cases i <;> simp [expo]
  simp only [MvPowerSeries.coeff_X, hz]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [PowerSeries.coeff_X]
  · have h0 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal N, ¬ (a = 1 ∧ p.1 = 0 ∧ p.2 = 0) := by
      intro p hp h
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      omega
    rw [Finset.sum_eq_zero fun p hp ↦ by simp [h0 p hp]]
    simp [hN.ne']

/-- A transverse variable (`y` or `z`) goes to `Y`. -/
theorem transHom_X_of_ne_zero {d : Fin 3} (hd : d ≠ 0) :
    transHom (MvPowerSeries.X d) = PowerSeries.X := by
  classical
  ext N a
  rw [coeff_transHom, coeff_transSlice, PowerSeries.coeff_X]
  obtain ⟨q, hq, hz⟩ : ∃ q : ℕ × ℕ, q.1 + q.2 = 1 ∧
      ∀ j k : ℕ, expo a j k = Finsupp.single d 1 ↔ a = 0 ∧ (j, k) = q := by
    fin_cases d
    · exact absurd rfl hd
    · refine ⟨(1, 0), rfl, fun j k ↦ ⟨fun h ↦ ?_, ?_⟩⟩
      · have h0 := DFunLike.congr_fun h 0
        have h1 := DFunLike.congr_fun h 1
        have h2 := DFunLike.congr_fun h 2
        simp [expo] at h0 h1 h2
        simp [h0, h1, h2]
      · rintro ⟨rfl, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        ext i
        fin_cases i <;> simp [expo]
    · refine ⟨(0, 1), rfl, fun j k ↦ ⟨fun h ↦ ?_, ?_⟩⟩
      · have h0 := DFunLike.congr_fun h 0
        have h1 := DFunLike.congr_fun h 1
        have h2 := DFunLike.congr_fun h 2
        simp [expo] at h0 h1 h2
        simp [h0, h1, h2]
      · rintro ⟨rfl, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        ext i
        fin_cases i <;> simp [expo]
  simp only [MvPowerSeries.coeff_X, hz, Prod.mk.eta]
  by_cases ha : a = 0
  · have hN : q ∈ Finset.HasAntidiagonal.antidiagonal N ↔ N = 1 := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    simp [ha, Finset.sum_ite_eq', hN, apply_ite (PowerSeries.coeff 0)]
  · simp [ha, apply_ite (PowerSeries.coeff a)]

/-! ### The coefficients `T_n` as transverse slices of the free energy -/

/-- `T_n = Σ_{j+k=n} R_{j,k}`: the coefficient of `u^n` in `F(q, u) = f(q, u, u)` is the
transverse slice of degree `n` of the free energy. -/
theorem transverseCoeff_eq_transSlice (n : ℕ) :
    transverseCoeff n = transSlice htFreeEnergy n := by
  ext a
  have h1 : (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) =
      Finsupp.single 0 a + Finsupp.single 1 n := by
    ext i
    fin_cases i <;> simp
  have h2 : ∀ k, expo a k (n - k) =
      Finsupp.single 0 a + Finsupp.single 1 k + Finsupp.single 2 (n - k) := by
    intro k
    ext i
    fin_cases i <;> simp [expo]
  rw [transverseCoeff, PowerSeries.coeff_mk, h1, coeff_equalTransverse, coeff_transSlice,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k ↦ MvPowerSeries.coeff (expo a j k) htFreeEnergy)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h2]

/-- The coefficient of `q^a u^j v^k` in `f` as a mixed difference over strips with a cross-section
`(N + 1 - ε₀) × (N' + 1 - ε₁)` that does not depend on `(j, k)`: any `N ≥ 2j`, `N' ≥ 2k` and
any length `L ≥ 2a` will do. (`coeff_htFreeEnergy_eq_strip` is the case `N = 2j`, `N' = 2k`.) -/
theorem coeff_htFreeEnergy_eq_strip_uniform (a j k L N N' : ℕ) (hL : 2 * a ≤ L)
    (hN : 2 * j ≤ N) (hN' : 2 * k ≤ N') :
    MvPowerSeries.coeff (expo a j k) htFreeEnergy =
      ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : ℚ) ^ (ε₀ + ε₁) *
        (MvPowerSeries.coeff (2 • expo a j k)
            (htLog (box ![L + 1, N + 1 - ε₀, N' + 1 - ε₁])) -
          MvPowerSeries.coeff (2 • expo a j k)
            (htLog (box ![L, N + 1 - ε₀, N' + 1 - ε₁]))) := by
  obtain ⟨s, w, hs, hsw⟩ := coeff_logSeries_box_dir (expo a j k)
  rw [coeff_htFreeEnergy_eq_sum _ s w hsw]
  simp only [coeff_two_smul_htLog, hsw, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have e0 : e 0 ≤ 2 * a := hs e he 0
  have e1 : e 1 ≤ 2 * j := hs e he 1
  have e2 : e 2 ≤ 2 * k := hs e he 2
  have h0 : L + 1 - e 0 = (L - e 0) + 1 := by omega
  have h1 : N + 1 - e 1 = (N - e 1) + 1 := by omega
  have h2 : N' + 1 - e 2 = (N' - e 2) + 1 := by omega
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.sub_zero, Nat.add_sub_cancel,
    h0, h1, h2, Nat.cast_add, Nat.cast_one]
  ring

/-- Parity: the coefficient of `x^{n 0} y^{n 1} z^{n 2}` in the logarithm of the limiting strip
ratio vanishes as soon as one exponent is odd. -/
theorem coeff_log_stripRatio_eq_zero_of_odd (W W' : ℕ) {n : Fin 3 →₀ ℕ} {i : Fin 3}
    (h : Odd (n i)) :
    MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) = 0 := by
  rw [coeff_log_stripRatio, coeff_htLog_eq_zero_of_odd _ h, coeff_htLog_eq_zero_of_odd _ h,
    sub_zero]

/-- The coefficient of `q^a u^j v^k` in `f` as a mixed difference of coefficients of the
logarithms of the limiting strip ratios, with a common cross-section. -/
theorem coeff_htFreeEnergy_eq_log_stripRatio (a j k N N' : ℕ) (hN : 2 * j ≤ N)
    (hN' : 2 * k ≤ N') :
    MvPowerSeries.coeff (expo a j k) htFreeEnergy =
      ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : ℚ) ^ (ε₀ + ε₁) *
        MvPowerSeries.coeff (expo (2 * a) (2 * j) (2 * k))
          ((PowerSeries.log ℚ).subst (stripRatio (N + 1 - ε₀) (N' + 1 - ε₁) - 1)) := by
  have he : expo (2 * a) (2 * j) (2 * k) = 2 • expo a j k := by
    ext i
    fin_cases i <;> rfl
  rw [coeff_htFreeEnergy_eq_strip_uniform a j k (2 * a) N N' le_rfl hN hN']
  refine Finset.sum_congr rfl fun ε₀ _ ↦ Finset.sum_congr rfl fun ε₁ _ ↦ ?_
  rw [coeff_log_stripRatio, he]
  rfl

/-- A sum over the antidiagonal of `2n` of a function vanishing at the pairs with an odd first
entry is the sum over the antidiagonal of `n` of the values at the doubled pairs. -/
theorem sum_antidiagonal_two_mul_of_odd {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → ℕ → M)
    (hg : ∀ j k, Odd j → g j k = 0) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * n), g p.1 p.2 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, g (2 * p.1) (2 * p.2) := by
  symm
  refine Finset.sum_of_injOn (fun p ↦ (2 * p.1, 2 * p.2)) ?_ ?_ ?_ ?_
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (by omega) (by omega)
  · intro x hx
    simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    omega
  · intro y hy hy'
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    rcases Nat.even_or_odd y.1 with he | ho
    · exfalso
      obtain ⟨r, hr⟩ := he
      apply hy'
      refine ⟨(r, n - r), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
        omega
      · exact Prod.ext (show 2 * r = y.1 by omega) (show 2 * (n - r) = y.2 by omega)
    · exact hg _ _ ho
  · intro x _
    rfl

/-- **(B1)** `T_n` from strips with a common cross-section: for `N ≥ 2n`,
`T_n(q) = Σ_{ε₀, ε₁ ∈ {0,1}} (-1)^{ε₀+ε₁} Λ_ε(q)`, where `Λ_ε(x²)` is the transverse slice of
degree `2n` of `log` of the limiting ratio of the strip with cross-section
`(N + 1 - ε₀) × (N + 1 - ε₁)`. -/
theorem transverseCoeff_eq_strip (n N : ℕ) (hN : 2 * n ≤ N) :
    transverseCoeff n =
      ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : ℚ⟦X⟧) ^ (ε₀ + ε₁) *
        evenContract (transSlice
          ((PowerSeries.log ℚ).subst (stripRatio (N + 1 - ε₀) (N + 1 - ε₁) - 1)) (2 * n)) := by
  have hc : ∀ (a k : ℕ) (g : ℚ⟦X⟧), PowerSeries.coeff a ((-1 : ℚ⟦X⟧) ^ k * g) =
      (-1 : ℚ) ^ k * PowerSeries.coeff a g := by
    intro a k g
    rw [show ((-1 : ℚ⟦X⟧) ^ k) = PowerSeries.C ((-1 : ℚ) ^ k) by simp, PowerSeries.coeff_C_mul]
  have key : ∀ (a W W' : ℕ), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * n),
      MvPowerSeries.coeff (expo (2 * a) p.1 p.2)
        ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        MvPowerSeries.coeff (expo (2 * a) (2 * p.1) (2 * p.2))
          ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) := fun a W W' ↦
    sum_antidiagonal_two_mul_of_odd n
      (fun j k ↦ MvPowerSeries.coeff (expo (2 * a) j k)
        ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)))
      (fun j k hj ↦ coeff_log_stripRatio_eq_zero_of_odd W W' (i := 1) hj)
  ext a
  rw [transverseCoeff_eq_transSlice, coeff_transSlice]
  simp only [map_sum, hc, coeff_evenContract, coeff_transSlice, key, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun p hp ↦ coeff_htFreeEnergy_eq_log_stripRatio a p.1 p.2 N N
    (by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; omega)
    (by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; omega)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε₀ _ ↦ ?_
  rw [Finset.sum_comm]

end Ising3D
