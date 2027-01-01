import Ising.Shared.Arithmetic.MeromorphicFunctions.Germ
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.IsingGSeries
import Ising.Shared.Arithmetic.Integrality.EulerIntegral

/-!
# Stage M0 of Theorem 1.4: denominators and growth of the germs

For the four rational germs to which Proposition 9.3 is applied,

* `F = p(z²)` (`artMerFQ`): `lcm`-type denominators `d_N ≤ D^{N+1}` and geometric growth, from
  the library's G-series property of `p` (`ack_ising_gseries_isotropicSeries`);
* `H = F'` (`artMerHQ`): integer coefficients (`n pₙ ∈ ℤ`) and geometric growth;
* `G = E(z²)` (`artMerGQ`): integer coefficients (`E = exp p ∈ 1 + tℤ⟦t⟧`), and geometric growth
  from `G' = H G` (`artMer_geom_of_derivative_eq_mul`);
* `P - log 2 = Σ_{n even} (3/n) zⁿ + F` (`artMerPQ`): denominators `d_N lcm(1, …, N)`.

Also: the complex germs are the images of the rational ones, `G' = H G`, and every `𝒵` with
`𝒵² (1 - z²)³ = 4 G²` solves `(1 - z²) 𝒵' = (3z + (1 - z²) H) 𝒵`, hence converges.
-/

noncomputable section

open PowerSeries Filter Topology
open scoped Polynomial

namespace Ising3D

/-- The rational series `P - log 2 = Σ_{n ≥ 2, n even} (3/n) zⁿ + F`. -/
def artMerPQ : ℚ⟦X⟧ :=
  mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℚ) else 0) + artMerFQ

/-- The rational series `G = E(z²) = exp F`. -/
def artMerGQ : ℚ⟦X⟧ :=
  expand 2 two_ne_zero ((PowerSeries.exp ℚ).subst isotropicSeries : ℚ⟦X⟧)

/-! ## Images in `ℂ⟦z⟧` -/

/-- Changing coefficients commutes with the derivative. -/
theorem artMer_map_derivative (f : ℚ⟦X⟧) :
    map (algebraMap ℚ ℂ) (PowerSeries.derivative f) =
      PowerSeries.derivative (map (algebraMap ℚ ℂ) f) := by
  ext n
  simp [coeff_derivative]

/-- `F` is the image of `artMerFQ`. -/
theorem artMer_map_FQ : map (algebraMap ℚ ℂ) artMerFQ = artMerF := rfl

/-- `H` is the image of `artMerHQ`. -/
theorem artMer_map_HQ : map (algebraMap ℚ ℂ) artMerHQ = artMerH :=
  artMer_map_derivative _

/-- `G` is the image of `artMerGQ`. -/
theorem artMer_map_GQ : map (algebraMap ℚ ℂ) artMerGQ = artMerG := rfl

/-- `P - log 2` is the image of `artMerPQ`. -/
theorem artMer_map_PQ : map (algebraMap ℚ ℂ) artMerPQ = artMerP - C (Real.log 2 : ℂ) := by
  have h : map (algebraMap ℚ ℂ) (mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℚ) else 0)) =
      mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0) := by
    ext n
    simp only [coeff_map, coeff_mk]
    split_ifs <;> simp
  rw [artMerPQ, map_add, h, artMer_map_FQ, artMerP]
  ring

/-- The norm of a coefficient of the image of a rational series. -/
theorem artMer_norm_coeff_map (f : ℚ⟦X⟧) (n : ℕ) :
    ‖coeff n (map (algebraMap ℚ ℂ) f)‖ = |((coeff n f : ℚ) : ℝ)| := by
  rw [coeff_map, eq_ratCast, Complex.norm_ratCast]

/-- A geometric bound on a rational series gives a geometric bound on its image. -/
theorem artMer_geom_map {f : ℚ⟦X⟧} {C B : ℝ} (hB : 0 < B)
    (h : ∀ n, |((coeff n f : ℚ) : ℝ)| ≤ C * B ^ n) : artMerGeom (map (algebraMap ℚ ℂ) f) :=
  ⟨C, B, hB, fun n ↦ by rw [artMer_norm_coeff_map]; exact h n⟩

/-- A geometric bound on a rational series gives the convergence hypothesis of
Proposition 9.3 with `ρ = 1 / (2B)`. -/
theorem artMer_summable_of_rat_bound {f : ℚ⟦X⟧} {C B : ℝ} (hB : 0 < B)
    (h : ∀ n, |((coeff n f : ℚ) : ℝ)| ≤ C * B ^ n) :
    Summable fun n ↦ |((coeff n f : ℚ) : ℝ)| * (2 * B)⁻¹ ^ n := by
  have hgeo : Summable fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_two).mul_left C
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeo
  have e : B ^ n * (2 * B)⁻¹ ^ n = (1 / 2 : ℝ) ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc |((coeff n f : ℚ) : ℝ)| * (2 * B)⁻¹ ^ n ≤ C * B ^ n * (2 * B)⁻¹ ^ n :=
        mul_le_mul_of_nonneg_right (h n) (by positivity)
    _ = C * (1 / 2 : ℝ) ^ n := by rw [mul_assoc, e]

/-! ## The free energy `F` -/

/-- The coefficients of `F = p(z²)`. -/
theorem artMer_coeff_FQ (n : ℕ) :
    coeff n artMerFQ = if 2 ∣ n then coeff (n / 2) isotropicSeries else 0 :=
  coeff_expand 2 two_ne_zero isotropicSeries

/-- The G-series data of `p`: a constant `C ≥ 1` bounding `|pₙ| ≤ C^{n+1}` and common
denominators `≤ C^{n+1}` of `p₀, …, pₙ`. -/
theorem artMer_isotropic_gdata : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
    |((coeff n isotropicSeries : ℚ) : ℝ)| ≤ C ^ (n + 1) ∧
      ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ C ^ (n + 1) ∧
        ∀ k ≤ n, ∃ z : ℤ, (D : ℚ) * coeff k isotropicSeries = z := by
  obtain ⟨C, hC⟩ := ack_ising_gseries_isotropicSeries
  refine ⟨C, ?_, hC⟩
  obtain ⟨-, D, hD, hDC, -⟩ := hC 0
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  simpa using h1.trans hDC

/-- A geometric bound for `F`: `|Fₙ| ≤ C · Cⁿ`. -/
theorem artMer_FQ_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ n, |((coeff n artMerFQ : ℚ) : ℝ)| ≤ C * C ^ n := by
  obtain ⟨C, hC1, hC⟩ := artMer_isotropic_gdata
  refine ⟨C, hC1, fun n ↦ ?_⟩
  rw [artMer_coeff_FQ, ← pow_succ']
  split_ifs with h
  · exact (hC _).1.trans (pow_le_pow_right₀ hC1 (by omega))
  · simp only [Rat.cast_zero, abs_zero]
    positivity

/-- Denominators of `F`: `d_N ≤ D^{N+1}`. -/
theorem artMer_FQ_den : ∃ D : ℕ, 1 ≤ D ∧ ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ D ^ (N + 1) ∧
    ∀ n ≤ N, ∃ a : ℤ, (d : ℚ) * coeff n artMerFQ = a := by
  obtain ⟨C, hC1, hC⟩ := artMer_isotropic_gdata
  refine ⟨⌈C⌉₊, Nat.one_le_iff_ne_zero.mpr (by positivity), fun N ↦ ?_⟩
  obtain ⟨-, d, hd, hdC, hint⟩ := hC N
  refine ⟨d, hd, ?_, fun n hn ↦ ?_⟩
  · have h1 : (d : ℝ) ≤ (⌈C⌉₊ : ℝ) ^ (N + 1) :=
      hdC.trans (pow_le_pow_left₀ (by linarith) (Nat.le_ceil C) _)
    exact_mod_cast h1
  · rw [artMer_coeff_FQ]
    split_ifs
    · exact hint _ (by omega)
    · exact ⟨0, by simp⟩

/-! ## The internal energy `H` -/

/-- The coefficients of `H = F'` are integers: `Hₙ = (n+1) F_{n+1}` and `k pₖ ∈ ℤ`. -/
theorem artMer_HQ_int (n : ℕ) : ∃ a : ℤ, coeff n artMerHQ = a := by
  obtain ⟨b, hb⟩ := exists_int_natCast_mul_coeff_isotropicSeries
  rw [artMerHQ, coeff_derivative, artMer_coeff_FQ]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    refine ⟨2 * b k, ?_⟩
    rw [hk, Nat.mul_div_cancel_left _ two_pos, Int.cast_mul, ← hb k]
    have e : ((n : ℚ) + 1) = 2 * k := by exact_mod_cast hk
    rw [e]
    push_cast
    ring
  · exact ⟨0, by simp⟩

/-- A geometric bound for `H`: `|Hₙ| ≤ C² (2C)ⁿ`. -/
theorem artMer_HQ_bound : ∃ C B : ℝ, 0 < B ∧ ∀ n, |((coeff n artMerHQ : ℚ) : ℝ)| ≤ C * B ^ n := by
  obtain ⟨C, hC1, hC⟩ := artMer_FQ_bound
  refine ⟨C * C, 2 * C, by positivity, fun n ↦ ?_⟩
  have h2n : ((n : ℝ) + 1) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  rw [artMerHQ, coeff_derivative, Rat.cast_mul, abs_mul]
  have e : |(((n : ℚ) + 1 : ℚ) : ℝ)| = (n : ℝ) + 1 := by
    rw [show (((n : ℚ) + 1 : ℚ) : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
    rw [abs_of_nonneg (by positivity)]
    push_cast
    ring
  rw [e]
  calc |((coeff (n + 1) artMerFQ : ℚ) : ℝ)| * ((n : ℝ) + 1) ≤ (C * C ^ (n + 1)) * 2 ^ n :=
        mul_le_mul (hC _) h2n (by positivity) (by positivity)
    _ = C * C * (2 * C) ^ n := by ring

/-- `H` is geometrically bounded. -/
theorem artMer_geom_H : artMerGeom artMerH := by
  obtain ⟨C, B, hB, h⟩ := artMer_HQ_bound
  rw [← artMer_map_HQ]
  exact artMer_geom_map hB h

/-! ## The unit `G` -/

/-- `G = E(z²)` for the integral series `E = exp p`. -/
theorem artMer_GQ_eq (E : ℤ⟦X⟧)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    artMerGQ = map (Int.castRingHom ℚ) (expand 2 two_ne_zero E) := by
  rw [artMerGQ, hE, map_expand]

/-- `G` as the image of the integral series `E(z²)`. -/
theorem artMer_G_eq (E : ℤ⟦X⟧)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    artMerG = map (Int.castRingHom ℂ) (expand 2 two_ne_zero E) := by
  rw [← artMer_map_GQ, artMer_GQ_eq E hE]
  ext n
  rw [coeff_map, coeff_map, coeff_expand, coeff_map, coeff_expand]
  split_ifs <;> simp

/-- The coefficients of `G` are integers. -/
theorem artMer_GQ_int (n : ℕ) : ∃ a : ℤ, coeff n artMerGQ = a := by
  obtain ⟨E, -, hE⟩ := exp_isotropicSeries_integral
  rw [artMer_GQ_eq E hE, coeff_map]
  exact ⟨_, rfl⟩

/-- `G = exp F` with `F = p(z²)`. -/
theorem artMer_GQ_eq_exp : artMerGQ = (PowerSeries.exp ℚ).subst artMerFQ := by
  rw [artMerGQ, artMerFQ]
  exact expand_subst 2 two_ne_zero
    (HasSubst.of_constantCoeff_zero' constantCoeff_isotropicSeries) _

/-- `G' = H G` over `ℚ`. -/
theorem artMer_derivative_GQ :
    PowerSeries.derivative artMerGQ = artMerHQ * artMerGQ := by
  have hF0 : constantCoeff artMerFQ = 0 := by
    rw [artMerFQ, constantCoeff_expand, constantCoeff_isotropicSeries]
  rw [artMer_GQ_eq_exp, derivative_subst (HasSubst.of_constantCoeff_zero' hF0), derivative_exp,
    artMerHQ, mul_comm]

/-- `G' = H G` in `ℂ⟦z⟧`. -/
theorem artMer_derivative_G : PowerSeries.derivative artMerG = artMerH * artMerG := by
  rw [← artMer_map_GQ, ← artMer_map_derivative, artMer_derivative_GQ, map_mul, artMer_map_HQ]

/-- `G` is geometrically bounded (it solves `G' = H G`). -/
theorem artMer_geom_G : artMerGeom artMerG :=
  artMer_geom_of_derivative_eq_mul _ _ artMer_derivative_G artMer_geom_H

/-- The constant coefficient of `G` is `1`. -/
theorem artMer_constantCoeff_G : constantCoeff artMerG = 1 := by
  obtain ⟨E, hE1, hE⟩ := exp_isotropicSeries_integral
  rw [artMer_G_eq E hE, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_expand, hE1, map_one]

/-- A geometric bound for the rational series `G`. -/
theorem artMer_GQ_bound : ∃ C B : ℝ, 0 < B ∧ ∀ n, |((coeff n artMerGQ : ℚ) : ℝ)| ≤ C * B ^ n := by
  obtain ⟨C, B, hB, h⟩ := artMer_geom_G
  exact ⟨C, B, hB, fun n ↦ by rw [← artMer_norm_coeff_map, artMer_map_GQ]; exact h n⟩

/-! ## The pressure `P` -/

/-- A geometric bound for `P - log 2`: `|(P - log 2)ₙ| ≤ 4C · Cⁿ`. -/
theorem artMer_PQ_bound : ∃ C B : ℝ, 0 < B ∧ ∀ n, |((coeff n artMerPQ : ℚ) : ℝ)| ≤ C * B ^ n := by
  obtain ⟨C, hC1, hC⟩ := artMer_FQ_bound
  refine ⟨4 * C, C, by linarith, fun n ↦ ?_⟩
  have hCn : 1 ≤ C ^ n := one_le_pow₀ hC1
  have h3 : |(((if n ≠ 0 ∧ Even n then (3 / n : ℚ) else 0 : ℚ)) : ℝ)| ≤ 3 := by
    split_ifs with h
    · have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h.1
      rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by linarith)]
      exact div_le_self (by norm_num) hn
    · simp
  rw [artMerPQ, map_add, coeff_mk, Rat.cast_add]
  calc |(((if n ≠ 0 ∧ Even n then (3 / n : ℚ) else 0 : ℚ)) : ℝ) +
        ((coeff n artMerFQ : ℚ) : ℝ)| ≤ 3 + C * C ^ n :=
          (abs_add_le _ _).trans (add_le_add h3 (hC n))
    _ ≤ 3 * (C * C ^ n) + C * C ^ n := by
        have : 1 ≤ C * C ^ n := one_le_mul_of_one_le_of_one_le hC1 hCn
        linarith
    _ = 4 * C * C ^ n := by ring

/-- Denominators of `P - log 2`: `d_N lcm(1, …, N) ≤ (17496 D)^{N+1}`. -/
theorem artMer_PQ_den : ∃ D : ℕ, 1 ≤ D ∧ ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ D ^ (N + 1) ∧
    ∀ n ≤ N, ∃ a : ℤ, (d : ℚ) * coeff n artMerPQ = a := by
  obtain ⟨D, hD, hden⟩ := artMer_FQ_den
  refine ⟨D * 17496, by omega, fun N ↦ ?_⟩
  obtain ⟨d, hd, hdD, hint⟩ := hden N
  have hL : (Nat.lcmUpto N : ℝ) ≤ 17496 ^ N :=
    (ack_ising_lcmUpto_le N).trans (pow_le_pow_left₀ (by positivity)
      ack_ising_four_mul_exp_four_le N)
  have hL' : Nat.lcmUpto N ≤ 17496 ^ (N + 1) := by
    have : (Nat.lcmUpto N : ℝ) ≤ 17496 ^ (N + 1) :=
      hL.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ N))
    exact_mod_cast this
  refine ⟨d * Nat.lcmUpto N, Nat.mul_pos hd (Nat.lcmUpto_pos N), ?_, fun n hn ↦ ?_⟩
  · rw [mul_pow]
    exact Nat.mul_le_mul hdD hL'
  · obtain ⟨a, ha⟩ := hint n hn
    rw [artMerPQ, map_add, coeff_mk, mul_add]
    have hF : ((d * Nat.lcmUpto N : ℕ) : ℚ) * coeff n artMerFQ = ((Nat.lcmUpto N : ℤ) * a : ℤ) := by
      push_cast
      rw [← ha]
      ring
    split_ifs with h
    · obtain ⟨m, hm⟩ := ack_ising_dvd_lcmUpto (Nat.one_le_iff_ne_zero.mpr h.1) hn
      refine ⟨d * m * 3 + Nat.lcmUpto N * a, ?_⟩
      rw [hF]
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast h.1
      push_cast
      rw [hm]
      push_cast
      field_simp
    · exact ⟨Nat.lcmUpto N * a, by rw [hF]; push_cast; ring⟩

/-- `P - log 2` and `P` are geometrically bounded. -/
theorem artMer_geom_P : artMerGeom (artMerP - C (Real.log 2 : ℂ)) ∧ artMerGeom artMerP := by
  obtain ⟨K, B, hB, h⟩ := artMer_PQ_bound
  have h1 : artMerGeom (artMerP - C (Real.log 2 : ℂ)) := by
    rw [← artMer_map_PQ]
    exact artMer_geom_map hB h
  refine ⟨h1, ?_⟩
  have h2 := artMer_geom_add h1 (artMer_geom_C (Real.log 2 : ℂ))
  rwa [sub_add_cancel] at h2

/-! ## The partition function per site -/

/-- The series `1/(1 - z²) = Σ_{n even} zⁿ`. -/
def artMerGeomEven : ℂ⟦X⟧ := mk fun n ↦ if Even n then (1 : ℂ) else 0

/-- `(1 - z²) Σ_{n even} zⁿ = 1`. -/
theorem artMer_one_sub_sq_mul_geomEven : (1 - X ^ 2 : ℂ⟦X⟧) * artMerGeomEven = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', artMerGeomEven, coeff_mk, coeff_one]
  rcases n with _ | _ | n
  · simp
  · simp
  · have hpar : Even (n + 1 + 1) ↔ Even n := by simp [Nat.even_add_one]
    simp only [coeff_mk, hpar, show n + 1 + 1 - 2 = n by omega, show 2 ≤ n + 1 + 1 by omega,
      ↓reduceIte, show ¬ (n + 1 + 1 = 0) by omega, sub_self]

/-- `Σ_{n even} zⁿ` is geometrically bounded. -/
theorem artMer_geom_geomEven : artMerGeom artMerGeomEven := by
  refine ⟨1, 1, one_pos, fun n ↦ ?_⟩
  rw [artMerGeomEven, coeff_mk, one_pow, mul_one]
  split_ifs <;> simp

/-- **The partition function solves a linear equation of order one.** If
`𝒵² (1 - z²)³ = 4 G²`, then `𝒵' = (3z/(1 - z²) + H) 𝒵`: differentiate, use `G' = H G`, and
cancel `2 𝒵 (1 - z²)²`. -/
theorem artMer_derivative_Zs (Zs : ℂ⟦X⟧) (hZ : Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * artMerG ^ 2) :
    PowerSeries.derivative Zs = (3 * X * artMerGeomEven + artMerH) * Zs := by
  have hZ0 : Zs ≠ 0 := by
    rintro rfl
    have h := congrArg constantCoeff hZ
    simp [artMer_constantCoeff_G, map_ofNat] at h
  have hW0 : (1 - X ^ 2 : ℂ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  have hdX : PowerSeries.derivative (X : ℂ⟦X⟧) = 1 := by
    rw [← Polynomial.coe_X, derivative_coe, Polynomial.derivative_X, Polynomial.coe_one]
  have hdW : PowerSeries.derivative (1 - X ^ 2 : ℂ⟦X⟧) = -(2 * X) := by
    rw [map_sub, PowerSeries.derivative_one, Derivation.leibniz_pow, hdX, smul_eq_mul,
      nsmul_eq_mul]
    push_cast
    ring
  have hd4 : PowerSeries.derivative (4 : ℂ⟦X⟧) = 0 := by
    rw [show (4 : ℂ⟦X⟧) = C (4 : ℂ) from (map_ofNat C 4).symm]
    exact derivative_C
  have hd := congrArg (fun f : ℂ⟦X⟧ ↦ PowerSeries.derivative f) hZ
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hdW, hd4,
    artMer_derivative_G, Nat.cast_ofNat] at hd
  have hkey : (2 * Zs * (1 - X ^ 2) ^ 2) *
      ((1 - X ^ 2) * (PowerSeries.derivative Zs - (3 * X * artMerGeomEven + artMerH) * Zs)) =
      0 := by
    have hE := artMer_one_sub_sq_mul_geomEven
    linear_combination hd - 2 * artMerH * hZ - 6 * X * Zs ^ 2 * (1 - X ^ 2) ^ 2 * hE
  have h20 : (2 : ℂ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [map_ofNat] at this
  have h2 : (2 * Zs * (1 - X ^ 2) ^ 2 : ℂ⟦X⟧) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h20 hZ0) (pow_ne_zero _ hW0)
  have h3 := (mul_eq_zero.mp hkey).resolve_left h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hW0)

/-- Every `𝒵` with `𝒵² (1 - z²)³ = 4 G²` is geometrically bounded. -/
theorem artMer_geom_Zs (Zs : ℂ⟦X⟧) (hZ : Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * artMerG ^ 2) :
    artMerGeom Zs :=
  artMer_geom_of_derivative_eq_mul _ _ (artMer_derivative_Zs Zs hZ)
    (artMer_geom_add (artMer_geom_mul (artMer_geom_mul (by
      have h := artMer_geom_C (3 : ℂ)
      rwa [map_ofNat] at h) artMer_geom_X) artMer_geom_geomEven) artMer_geom_H)

end Ising3D
