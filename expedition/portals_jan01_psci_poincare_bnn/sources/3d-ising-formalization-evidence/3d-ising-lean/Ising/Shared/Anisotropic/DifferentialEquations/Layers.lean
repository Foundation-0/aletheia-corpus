import Ising.Shared.Anisotropic.DifferentialEquations.Definitions

/-!
# The `u`-layers of a two-variable power series

A series `G(q, u)` in two variables (variable `0` is `q`, variable `1` is `u`) is written
`G = Σ_n G_n(q) uⁿ`; `uLayer n G = G_n` is its `n`-th *layer*, a power series in `q`. For the
equal-transverse germ these are the `transverseCoeff n`.

This file is the dictionary between the two-variable ring and the layers: layers of products
(Cauchy product), of polynomials, of the two derivations `∂_q` and `δ = u ∂_u`, hence of the jets
`mixedJet G a b = δ^a ∂_q^b G`; the truncation `uTrunc n G = Σ_{m < n} G_m uᵐ`; and the ideal
`uIdeal n = (uⁿ)` of the series all of whose layers below `n` vanish.

Part of the scaffold for statement C23 of `Challenge_full.lean`; see `ADETransverse.lean`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

variable {R : Type*} [CommRing R]

/-- The `n`-th `u`-layer `G_n(q)` of `G(q, u) = Σ_n G_n(q) uⁿ`: the coefficient of `uⁿ`, as a
power series in `q`. It is linear in `G`. -/
def uLayer (n : ℕ) : MvPowerSeries (Fin 2) R →ₗ[R] R⟦X⟧ where
  toFun G := PowerSeries.mk fun a ↦ MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a, n]) G
  map_add' G H := by
    ext a
    simp
  map_smul' c G := by
    ext a
    simp

/-- The coefficient of `q^a` in the `n`-th layer is the coefficient of `q^a uⁿ`. -/
theorem coeff_uLayer (n a : ℕ) (G : MvPowerSeries (Fin 2) R) :
    PowerSeries.coeff a (uLayer n G) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a, n]) G := by
  simp [uLayer]

/-- The transverse coefficient `T_n` is the `n`-th layer of the equal-transverse germ. -/
theorem transverseCoeff_eq_uLayer (n : ℕ) : transverseCoeff n = uLayer n equalTransverse := rfl

/-- Layers commute with a change of the coefficient ring. -/
theorem uLayer_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ)
    (G : MvPowerSeries (Fin 2) R) :
    uLayer n (MvPowerSeries.map f G) = PowerSeries.map f (uLayer n G) := by
  ext a
  simp [coeff_uLayer]

/-- An exponent `m` of a monomial in `q, u` is the pair `(m 0, m 1)`. -/
theorem uLayer_index_eq (m : Fin 2 →₀ ℕ) : m = Finsupp.equivFunOnFinite.symm ![m 0, m 1] := by
  ext i
  fin_cases i <;> rfl

/-- A two-variable series is determined by its layers. -/
theorem uLayer_ext {G H : MvPowerSeries (Fin 2) R} (h : ∀ n, uLayer n G = uLayer n H) :
    G = H := by
  ext m
  have := congrArg (PowerSeries.coeff (m 0)) (h (m 1))
  rw [coeff_uLayer, coeff_uLayer, ← uLayer_index_eq] at this
  exact this

/-- Layers of a product: the Cauchy product `(G H)_n = Σ_{i + j = n} G_i H_j`. -/
theorem uLayer_mul (n : ℕ) (G H : MvPowerSeries (Fin 2) R) :
    uLayer n (G * H) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, uLayer p.1 G * uLayer p.2 H := by
  classical
  ext a
  rw [coeff_uLayer, MvPowerSeries.coeff_mul, map_sum]
  simp only [PowerSeries.coeff_mul, coeff_uLayer]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x ↦ ((x.1 1, x.2 1), (x.1 0, x.2 0)))
    (fun y ↦ (Finsupp.equivFunOnFinite.symm ![y.2.1, y.1.1],
      Finsupp.equivFunOnFinite.symm ![y.2.2, y.1.2])) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal]
    have h0 := DFunLike.congr_fun hxy 0
    have h1 := DFunLike.congr_fun hxy 1
    simp at h0 h1
    exact ⟨h1, h0⟩
  · rintro ⟨⟨k, l⟩, ⟨b, c⟩⟩ hy
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal] at hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i
    fin_cases i
    · simpa using hy.2
    · simpa using hy.1
  · rintro ⟨x, y⟩ _
    simp only
    rw [← uLayer_index_eq, ← uLayer_index_eq]
  · rintro ⟨⟨k, l⟩, ⟨b, c⟩⟩ _
    simp
  · rintro ⟨x, y⟩ _
    simp only
    rw [← uLayer_index_eq, ← uLayer_index_eq]

/-- Every layer of a polynomial in `q, u` is a polynomial in `q`. -/
theorem uLayer_algebraMap_polynomial (n : ℕ) (c : MvPolynomial (Fin 2) R) :
    ∃ p : R[X], uLayer n
      (algebraMap (MvPolynomial (Fin 2) R) (MvPowerSeries (Fin 2) R) c) = (p : R⟦X⟧) := by
  rw [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self, MvPowerSeries.map_id,
    RingHom.id_apply]
  refine ⟨PowerSeries.trunc (c.totalDegree + 1) (uLayer n (c : MvPowerSeries (Fin 2) R)), ?_⟩
  ext a
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with ha
  · rfl
  · rw [coeff_uLayer, MvPolynomial.coeff_coe]
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    have hdeg : ∑ i ∈ (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ).support,
        (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) i = a + n := by
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum]
      simp
    rw [hdeg]
    omega

/-- Layers of `∂_q G`: differentiate each layer. -/
theorem uLayer_pderiv_zero (n : ℕ) (G : MvPowerSeries (Fin 2) R) :
    uLayer n (MvPowerSeries.pderiv 0 G) = PowerSeries.derivative (uLayer n G) := by
  ext a
  rw [coeff_uLayer, MvPowerSeries.coeff_pderiv, PowerSeries.coeff_derivative, coeff_uLayer]
  have : (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) + Finsupp.single 0 1 =
      Finsupp.equivFunOnFinite.symm ![a + 1, n] := by
    ext i
    fin_cases i <;> simp
  rw [this]
  simp

/-- Layers of `δ G = u ∂_u G`: the `n`-th layer is multiplied by `n`. -/
theorem uLayer_X_mul_pderiv_one (n : ℕ) (G : MvPowerSeries (Fin 2) R) :
    uLayer n (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G) = (n : R⟦X⟧) * uLayer n G := by
  classical
  ext a
  rw [coeff_uLayer, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  have hcast : PowerSeries.coeff a ((n : R⟦X⟧) * uLayer n G) =
      n * PowerSeries.coeff a (uLayer n G) := by
    rw [← map_natCast (PowerSeries.C (R := R)), PowerSeries.coeff_C_mul]
  rw [hcast, coeff_uLayer]
  rcases n with _ | n
  · have : ¬ (Finsupp.single (1 : Fin 2) 1 ≤
        (Finsupp.equivFunOnFinite.symm ![a, 0] : Fin 2 →₀ ℕ)) := by
      intro h
      have := h 1
      simp at this
    simp [this]
  · have hle : (Finsupp.single (1 : Fin 2) 1 ≤
        (Finsupp.equivFunOnFinite.symm ![a, n + 1] : Fin 2 →₀ ℕ)) := by
      intro i
      fin_cases i <;> simp
    have hsub : (Finsupp.equivFunOnFinite.symm ![a, n + 1] : Fin 2 →₀ ℕ) - Finsupp.single 1 1 =
        Finsupp.equivFunOnFinite.symm ![a, n] := by
      ext i
      fin_cases i <;> simp
    have hadd : (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) + Finsupp.single 1 1 =
        Finsupp.equivFunOnFinite.symm ![a, n + 1] := by
      ext i
      fin_cases i <;> simp
    simp only [hle, ite_true, one_mul, hsub, MvPowerSeries.coeff_pderiv, hadd]
    simp [mul_comm]

/-- Layers of the jets: `(δ^a ∂_q^b G)_n = n^a G_n^{(b)}`. -/
theorem uLayer_mixedJet (n a b : ℕ) (G : MvPowerSeries (Fin 2) ℂ) :
    uLayer n (mixedJet G a b) = (n : ℂ⟦X⟧) ^ a * iterDeriv b (uLayer n G) := by
  unfold mixedJet iterDeriv
  have h0 : ∀ b : ℕ, uLayer n ((⇑(MvPowerSeries.pderiv (R := ℂ) (0 : Fin 2)))^[b] G) =
      (fun H : ℂ⟦X⟧ ↦ PowerSeries.derivative H)^[b] (uLayer n G) := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', uLayer_pderiv_zero, ih]
  rw [← h0]
  generalize (⇑(MvPowerSeries.pderiv (R := ℂ) (0 : Fin 2)))^[b] G = G'
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', uLayer_X_mul_pderiv_one, ih, pow_succ]
    ring

/-- The jets are additive in the series. -/
theorem mixedJet_add (G H : MvPowerSeries (Fin 2) ℂ) (a b : ℕ) :
    mixedJet (G + H) a b = mixedJet G a b + mixedJet H a b := by
  unfold mixedJet
  have h0 : ∀ b : ℕ, (⇑(MvPowerSeries.pderiv (R := ℂ) (0 : Fin 2)))^[b] (G + H) =
      (⇑(MvPowerSeries.pderiv (R := ℂ) (0 : Fin 2)))^[b] G +
        (⇑(MvPowerSeries.pderiv (R := ℂ) (0 : Fin 2)))^[b] H := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]
  rw [h0]
  generalize (⇑(MvPowerSeries.pderiv (R := ℂ) (0 : Fin 2)))^[b] G = G'
  generalize (⇑(MvPowerSeries.pderiv (R := ℂ) (0 : Fin 2)))^[b] H = H'
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add, mul_add]

/-- The truncation `Σ_{m < n} G_m(q) uᵐ` of `G` below `u`-degree `n`. -/
def uTrunc (n : ℕ) (G : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  fun m ↦ if m 1 < n then MvPowerSeries.coeff m G else 0

/-- The layers of the truncation: those of `G` below `n`, and `0` from `n` on. -/
theorem uLayer_uTrunc (n m : ℕ) (G : MvPowerSeries (Fin 2) R) :
    uLayer m (uTrunc n G) = if m < n then uLayer m G else 0 := by
  ext a
  rw [coeff_uLayer]
  split_ifs with h
  · rw [coeff_uLayer]
    simp [uTrunc, MvPowerSeries.coeff_apply, h]
  · simp [uTrunc, MvPowerSeries.coeff_apply, h]

/-- The ideal `(uⁿ)` of the two-variable power series ring. -/
def uIdeal (n : ℕ) : Ideal (MvPowerSeries (Fin 2) R) :=
  Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ^ n}

/-- A series is divisible by `uⁿ` iff its layers below `n` vanish. -/
theorem mem_uIdeal_iff {n : ℕ} {G : MvPowerSeries (Fin 2) R} :
    G ∈ uIdeal n ↔ ∀ m < n, uLayer m G = 0 := by
  rw [uIdeal, Ideal.mem_span_singleton, MvPowerSeries.X_pow_dvd_iff]
  constructor
  · intro h m hm
    ext a
    rw [coeff_uLayer, map_zero]
    exact h _ (by simpa using hm)
  · intro h m hm
    have := congrArg (PowerSeries.coeff (m 0)) (h (m 1) hm)
    rw [coeff_uLayer, ← uLayer_index_eq, map_zero] at this
    exact this

/-- `(uⁿ)² = (u^{2n})`. -/
theorem uIdeal_sq (n : ℕ) :
    (uIdeal n : Ideal (MvPowerSeries (Fin 2) R)) ^ 2 = uIdeal (2 * n) := by
  rw [uIdeal, uIdeal, Ideal.span_singleton_pow, ← pow_mul, mul_comm]

/-- The first possibly non-zero layer of a product `A * Z` with `Z ∈ (uⁿ)` and `A` of `u`-order
at least `Λ`: `(A Z)_{n + Λ} = A_Λ Z_n`. -/
theorem uLayer_mul_of_mem_uIdeal {n Λ : ℕ} {A Z : MvPowerSeries (Fin 2) R} (hZ : Z ∈ uIdeal n)
    (hA : ∀ k < Λ, uLayer k A = 0) : uLayer (n + Λ) (A * Z) = uLayer Λ A * uLayer n Z := by
  rw [uLayer_mul, Finset.sum_eq_single (Λ, n)]
  · rintro ⟨k, l⟩ hkl hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    simp only at hkl
    by_cases hl : l < n
    · rw [mem_uIdeal_iff.mp hZ l hl, mul_zero]
    · have hk : k < Λ := by
        rcases Nat.lt_or_ge k Λ with h | h
        · exact h
        · exfalso
          apply hne
          have h1 : k = Λ := by omega
          have h2 : l = n := by omega
          rw [h1, h2]
      rw [hA k hk, zero_mul]
  · intro h
    exfalso
    apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact add_comm Λ n

/-- The jets of the tail `G - G_{<n}` are divisible by `uⁿ`. -/
theorem mixedJet_sub_uTrunc_mem_uIdeal (G : MvPowerSeries (Fin 2) ℂ) (n a b : ℕ) :
    mixedJet (G - uTrunc n G) a b ∈ uIdeal n := by
  rw [mem_uIdeal_iff]
  intro m hm
  rw [uLayer_mixedJet, map_sub, uLayer_uTrunc]
  simp only [hm, ite_true, sub_self]
  rw [iterDeriv, Function.iterate_fixed (map_zero _), mul_zero]

/-- The `n`-th layer of the jets of the tail `G - G_{<n}` is that of the jets of `G`:
`n^a G_n^{(b)}`. -/
theorem uLayer_mixedJet_sub_uTrunc (G : MvPowerSeries (Fin 2) ℂ) (n a b : ℕ) :
    uLayer n (mixedJet (G - uTrunc n G) a b) = (n : ℂ⟦X⟧) ^ a * iterDeriv b (uLayer n G) := by
  rw [uLayer_mixedJet, map_sub, uLayer_uTrunc]
  simp only [lt_irrefl, ite_false, sub_zero]

end

end Ising3D
