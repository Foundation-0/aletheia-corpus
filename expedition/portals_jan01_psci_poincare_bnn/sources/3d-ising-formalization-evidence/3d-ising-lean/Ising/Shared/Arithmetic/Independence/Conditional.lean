import Ising.Shared.Arithmetic.Independence.Definitions
import Ising.Shared.Arithmetic.Independence.Weight
import Ising.Shared.Arithmetic.Independence.Log
import Ising.Shared.Arithmetic.Integrality.EulerIntegral
import Ising.Shared.Lattice.Series.LowOrder
import Ising.Shared.Consequences.Arithmetic.EulerLog

/-!
# Theorem 1.3 of the research article, conditional on the growth theorem

Everything of `ArtIndepMain.lean` that does not use `artIndep_superquadratic` (Theorem 6.4): the
statement `artIndep_growthStatement` of the growth theorem as a proposition, and the four parts
of Theorem 1.3 and their conjunction under it (`artIndep_energy_jets_rat_of_growth`,
`artIndep_energy_jets_of_rat`, `artIndep_energy_u_of`, `artIndep_free_energy_jets_of`,
`artIndep_pressure_jets_of`, `artIndep_main_of_growth`). The unconditional forms, which use the
growth theorem, are in `ArtIndepMain.lean`.
-/

noncomputable section

open PowerSeries

namespace Ising3D

/-! ## The exponential of `F` and the logarithmic derivative of `G` -/

/-- `(exp f)' = exp f · f'` for `f(0) = 0`. -/
theorem artIndep_derivative_exp_subst (f : ℚ⟦X⟧) (hf : constantCoeff f = 0) :
    PowerSeries.derivative ((PowerSeries.exp ℚ).subst f) =
      (PowerSeries.exp ℚ).subst f * PowerSeries.derivative f := by
  rw [PowerSeries.derivative_subst (HasSubst.of_constantCoeff_zero' hf),
    PowerSeries.derivative_exp]

/-- `F(0) = 0`. -/
theorem artIndep_constantCoeff_FQ : constantCoeff artIndepFQ = 0 := by
  rw [artIndepFQ, constantCoeff_expand, constantCoeff_isotropicSeries]

/-- `exp F = G(z) = E(z²)`. -/
theorem artIndep_exp_FQ (E : ℤ⟦X⟧)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    (PowerSeries.exp ℚ).subst artIndepFQ =
      map (Int.castRingHom ℚ) (expand 2 two_ne_zero E) := by
  have h := PowerSeries.expand_subst 2 two_ne_zero
    (HasSubst.of_constantCoeff_zero' constantCoeff_isotropicSeries) (PowerSeries.exp ℚ)
  rw [map_expand, ← hE]
  exact h.symm

/-- The logarithmic derivative of `G = exp F` is `H = F'`. -/
theorem artIndep_logDeriv_G (E : ℤ⟦X⟧)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    artIndepLogDeriv (map (Int.castRingHom ℚ) (expand 2 two_ne_zero E)) = artIndepHQ := by
  have h0 : constantCoeff ((PowerSeries.exp ℚ).subst artIndepFQ) ≠ 0 := by
    have h1 := PowerSeries.constantCoeff_subst_of_constantCoeff_zero artIndep_constantCoeff_FQ
      (PowerSeries.exp ℚ)
    rw [PowerSeries.constantCoeff_exp, map_one] at h1
    change constantCoeff ((PowerSeries.exp ℚ).subst artIndepFQ) = 1 at h1
    rw [h1]
    exact one_ne_zero
  rw [← artIndep_exp_FQ E hE, artIndepLogDeriv,
    artIndep_derivative_exp_subst _ artIndep_constantCoeff_FQ, mul_comm, ← mul_assoc,
    PowerSeries.inv_mul_cancel _ h0, one_mul]
  rfl

/-- `H` has integral coefficients: `H = G'/G` with `G ∈ 1 + zℤ⟦z⟧`. -/
theorem artIndep_exists_int_HQ : ∃ g₁ : ℤ⟦X⟧, map (Int.castRingHom ℚ) g₁ = artIndepHQ := by
  obtain ⟨E, hE1, hE⟩ := exp_isotropicSeries_integral
  set Gz := expand 2 two_ne_zero E with hGz
  have hGz1 : constantCoeff Gz = 1 := by rw [hGz, constantCoeff_expand, hE1]
  refine ⟨PowerSeries.derivative Gz * PowerSeries.invOfUnit Gz 1, ?_⟩
  have hG1 : constantCoeff (map (Int.castRingHom ℚ) Gz) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hGz1, map_one]
    exact one_ne_zero
  have hinv : map (Int.castRingHom ℚ) (PowerSeries.invOfUnit Gz 1) =
      (map (Int.castRingHom ℚ) Gz)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hG1, ← map_mul, mul_comm,
      PowerSeries.mul_invOfUnit Gz 1 (by rw [hGz1]; rfl), map_one]
  rw [map_mul, ← artIndep_derivative_map, hinv]
  exact artIndep_logDeriv_G E hE

/-- `H` over `ℂ` is the image of `H` over `ℚ`. -/
theorem artIndep_map_HQ : map (algebraMap ℚ ℂ) artIndepHQ = artIndepH := by
  rw [artIndepHQ, ← artIndep_derivative_map]
  rfl

/-- An integral series `g₁` with complex images `g₁ = H` and `g₁' = H'`. -/
theorem artIndep_exists_int_H : ∃ g₁ : ℤ⟦X⟧, map (Int.castRingHom ℂ) g₁ = artIndepH ∧
    map (Int.castRingHom ℂ) (PowerSeries.derivative g₁) = PowerSeries.derivative artIndepH := by
  obtain ⟨g₁, hg₁⟩ := artIndep_exists_int_HQ
  have h1 : map (Int.castRingHom ℂ) g₁ = artIndepH := by
    rw [← artIndep_map_map_int, hg₁, artIndep_map_HQ]
  exact ⟨g₁, h1, by rw [← artIndep_derivative_map, h1]⟩

/-! ## Proposition 7.3 and rank two -/

/-- The statement of Theorem 6.4 (`artIndep_superquadratic`) as a proposition: for every
`E ∈ 1 + tℤ⟦t⟧` with `exp p = E`, `dim 𝒲_{Ḡ}(N) / N²` is unbounded, where `G(z) = E(z²)`. -/
def artIndep_growthStatement : Prop :=
  ∀ E : ℤ⟦X⟧, constantCoeff E = 1 →
    (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E →
      ∀ C : ℕ, ∃ N : ℕ, C * (N + 1) ^ 2 < Module.finrank (ZMod 2)
        (artIndepWeightSpan (map (Int.castRingHom (ZMod 2)) (expand 2 two_ne_zero E)) N)

/-- **Proposition 7.3, conditional form.** The growth statement of Theorem 6.4 implies that
`z, H, H'` are algebraically independent over `ℚ`. -/
theorem artIndep_energy_jets_rat_of_growth (hG : artIndep_growthStatement) :
    AlgebraicIndependent ℚ ![(X : ℚ⟦X⟧), artIndepHQ, PowerSeries.derivative artIndepHQ] := by
  obtain ⟨E, hE1, hE⟩ := exp_isotropicSeries_integral
  by_contra hdep
  have hg : constantCoeff (expand 2 two_ne_zero E) = 1 := by rw [constantCoeff_expand, hE1]
  have hfam : artIndepJetFamily
      (artIndepLogDeriv (map (Int.castRingHom ℚ) (expand 2 two_ne_zero E))) 1 =
        ![(X : ℚ⟦X⟧), artIndepHQ, PowerSeries.derivative artIndepHQ] := by
    rw [artIndep_logDeriv_G E hE]
    funext i
    fin_cases i <;> rfl
  obtain ⟨C, hC⟩ := artIndep_weight_upper (expand 2 two_ne_zero E) hg 1 (by rw [hfam]; exact hdep)
  obtain ⟨N, hN⟩ := hG E hE1 hE C
  exact absurd (hC N) (not_le.mpr hN)

/-- Rank two over `ℂ` from rank two over `ℚ` (constant-field descent): if `z, H, H'` are
algebraically independent over `ℚ`, they are so over `ℂ`. -/
theorem artIndep_energy_jets_of_rat
    (hQ : AlgebraicIndependent ℚ ![(X : ℚ⟦X⟧), artIndepHQ, PowerSeries.derivative artIndepHQ]) :
    AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepH, PowerSeries.derivative artIndepH] := by
  have h := artIndep_descent _ hQ
  convert h using 1
  funext i
  fin_cases i
  · simp
  · exact artIndep_map_HQ.symm
  · change PowerSeries.derivative artIndepH =
      map (algebraMap ℚ ℂ) (PowerSeries.derivative artIndepHQ)
    rw [← artIndep_derivative_map, artIndep_map_HQ]

/-- `(1 - z²) ≠ 0` in `ℂ⟦z⟧`. -/
theorem artIndep_one_sub_X_sq_ne_zero : (1 - X ^ 2 : ℂ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 0) h
  simp at this

/-- `(1 - z²)' = -2z`. -/
theorem artIndep_derivative_one_sub_X_sq :
    PowerSeries.derivative (1 - X ^ 2 : ℂ⟦X⟧) = -(2 * X) := by
  rw [map_sub, Derivation.map_one_eq_zero, pow_two, Derivation.leibniz, PowerSeries.derivative_X,
    smul_eq_mul]
  ring

/-- Constants and `z` lie in every subalgebra generated over `ℂ` by a family containing `z`. -/
theorem artIndep_C_mem (B : Subalgebra ℂ ℂ⟦X⟧) (a : ℂ) : C a ∈ B := by
  have := B.algebraMap_mem a
  rwa [PowerSeries.algebraMap_eq] at this

/-- Rank two for the energy from rank two for `H`: `ℂ(z)(u, u') = ℂ(z)(H, H')` for `J ≠ 0`, so
independence of `z, H, H'` gives independence of `z, u, u'`. -/
theorem artIndep_energy_u_of
    (hH : AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepH, PowerSeries.derivative artIndepH])
    (J : ℂ) (hJ : J ≠ 0) :
    AlgebraicIndependent ℂ
      ![(X : ℂ⟦X⟧), artIndepEnergy J, PowerSeries.derivative (artIndepEnergy J)] := by
  refine artIndep_of_isAlgebraic hH fun i ↦ ?_
  set B := Algebra.adjoin ℂ (Set.range
    ![(X : ℂ⟦X⟧), artIndepEnergy J, PowerSeries.derivative (artIndepEnergy J)]) with hB
  have hX : (X : ℂ⟦X⟧) ∈ B := Algebra.subset_adjoin ⟨0, rfl⟩
  have hu : artIndepEnergy J ∈ B := Algebra.subset_adjoin ⟨1, rfl⟩
  have hu' : PowerSeries.derivative (artIndepEnergy J) ∈ B := Algebra.subset_adjoin ⟨2, rfl⟩
  have hJJ : C J⁻¹ * C J = (1 : ℂ⟦X⟧) := by rw [← map_mul, inv_mul_cancel₀ hJ, map_one]
  set w : ℂ⟦X⟧ := 3 * X + (1 - X ^ 2) * artIndepH with hwdef
  have hw : w = -(C J⁻¹ * artIndepEnergy J) := by
    rw [artIndepEnergy, hwdef]
    linear_combination -(3 * X + (1 - X ^ 2) * artIndepH) * hJJ
  have hwB : w ∈ B := by
    rw [hw]
    exact neg_mem (mul_mem (artIndep_C_mem B _) hu)
  have hdwB : PowerSeries.derivative w ∈ B := by
    rw [hw, map_neg, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
      smul_eq_mul]
    exact neg_mem (mul_mem (artIndep_C_mem B _) hu')
  have hdw : PowerSeries.derivative w =
      3 - 2 * X * artIndepH + (1 - X ^ 2) * PowerSeries.derivative artIndepH := by
    rw [hwdef, map_add, Derivation.leibniz, Derivation.leibniz, artIndep_derivative_one_sub_X_sq,
      PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have h3 : PowerSeries.derivative (3 : ℂ⟦X⟧) = 0 := by
      rw [show (3 : ℂ⟦X⟧) = C 3 from (map_ofNat C 3).symm, PowerSeries.derivative_C]
    rw [h3]
    ring
  have h1X : (1 - X ^ 2 : ℂ⟦X⟧) ∈ B := sub_mem (one_mem _) (pow_mem hX 2)
  have h3 : (3 : ℂ⟦X⟧) ∈ B := by simp
  have h2 : (2 : ℂ⟦X⟧) ∈ B := by simp
  fin_cases i
  · exact isAlgebraic_algebraMap (⟨X, hX⟩ : B)
  · refine artIndep_isAlgebraic_of_mul_mem B h1X artIndep_one_sub_X_sq_ne_zero ?_
    have : (1 - X ^ 2) * artIndepH = w - 3 * X := by rw [hwdef]; ring
    change (1 - X ^ 2) * artIndepH ∈ B
    rw [this]
    exact sub_mem hwB (mul_mem h3 hX)
  · refine artIndep_isAlgebraic_of_mul_mem B (pow_mem h1X 2)
      (pow_ne_zero 2 artIndep_one_sub_X_sq_ne_zero) ?_
    have : (1 - X ^ 2) ^ 2 * PowerSeries.derivative artIndepH =
        (1 - X ^ 2) * (PowerSeries.derivative w - 3) + 2 * X * (w - 3 * X) := by
      rw [hdw, hwdef]
      ring
    change (1 - X ^ 2) ^ 2 * PowerSeries.derivative artIndepH ∈ B
    rw [this]
    exact add_mem (mul_mem h1X (sub_mem hdwB h3))
      (mul_mem (mul_mem h2 hX) (sub_mem hwB (mul_mem h3 hX)))

/-- `F ≠ 0` (its `z⁴` coefficient is `[t²] p = 3`). -/
theorem artIndep_FQ_ne_zero : artIndepFQ ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff (2 * 2)) h
  rw [artIndepFQ, PowerSeries.coeff_expand_mul, coeff_two_isotropicSeries, map_zero] at h1
  norm_num at h1

/-- Rank three for `F` from rank two for `H`: `F' = H`, `F'' = H'`, and `F` is transcendental
over `ℂ(z, H, H')` by logarithmic separation (`exp F = G` is integral). -/
theorem artIndep_free_energy_jets_of
    (hH : AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepH, PowerSeries.derivative artIndepH]) :
    AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepF, PowerSeries.derivative artIndepF,
      PowerSeries.derivative (PowerSeries.derivative artIndepF)] := by
  obtain ⟨E, -, hE⟩ := exp_isotropicSeries_integral
  obtain ⟨g₁, h1, h2⟩ := artIndep_exists_int_H
  have hZ := artIndep_log_separation artIndepFQ artIndep_constantCoeff_FQ artIndep_FQ_ne_zero
    (expand 2 two_ne_zero E) (artIndep_exp_FQ E hE) g₁ (PowerSeries.derivative g₁)
    (by rw [h1, h2]; exact hH)
  rw [h1, h2] at hZ
  convert hZ.comp ![0, 3, 1, 2] (by decide) using 1
  funext i
  fin_cases i <;> rfl

/-- `L = -(3/2) log(1 - z²) = Σ_{n ≥ 2 even} (3/n) zⁿ` with rational coefficients. -/
def artIndep_LQ : ℚ⟦X⟧ := mk fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℚ) else 0

/-- `f_P = 2(F + L) = 2(P - log 2)`, with rational coefficients. -/
def artIndep_fP : ℚ⟦X⟧ := C (2 : ℚ) * (artIndepFQ + artIndep_LQ)

/-- `2L = -3 log(1 - z²)`. -/
theorem artIndep_two_mul_LQ :
    C (2 : ℚ) * artIndep_LQ = ((-3 : ℤ) : ℚ) • (PowerSeries.log ℚ).subst (-(X : ℚ⟦X⟧) ^ 2) := by
  ext n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, coeff_log_subst_neg_X_pow two_ne_zero,
    artIndep_LQ, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst hn
    simp
  · by_cases he : Even n
    · have h2 : 2 ∣ n := even_iff_two_dvd.mp he
      simp only [ne_eq, hn, not_false_eq_true, he, and_self, ↓reduceIte, h2]
      push_cast
      ring
    · have h2 : ¬ 2 ∣ n := fun h ↦ he (even_iff_two_dvd.mpr h)
      simp [he, h2]

/-- `f_P(0) = 0`. -/
theorem artIndep_constantCoeff_fP : constantCoeff artIndep_fP = 0 := by
  have h : constantCoeff artIndep_LQ = 0 := by
    rw [artIndep_LQ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp
  rw [artIndep_fP, map_mul, map_add, artIndep_constantCoeff_FQ, h, add_zero, mul_zero]

/-- `f_P ≠ 0` (its `z²` coefficient is `3`). -/
theorem artIndep_fP_ne_zero : artIndep_fP ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 2) h
  rw [artIndep_fP, PowerSeries.coeff_C_mul, map_add, show (2 : ℕ) = 2 * 1 by rfl, artIndepFQ,
    PowerSeries.coeff_expand_mul, coeff_one_isotropicSeries, artIndep_LQ, PowerSeries.coeff_mk,
    map_zero] at h1
  norm_num at h1

/-- `exp f_P = G²/(1 - z²)³` has integral coefficients. -/
theorem artIndep_exp_fP_integral : ∃ W : ℤ⟦X⟧,
    (PowerSeries.exp ℚ).subst artIndep_fP = map (Int.castRingHom ℚ) W := by
  obtain ⟨E, -, hE⟩ := exp_isotropicSeries_integral
  obtain ⟨W, hW⟩ := exists_int_exp_subst_zsmul_log two_ne_zero (-3)
  refine ⟨expand 2 two_ne_zero E * expand 2 two_ne_zero E * W, ?_⟩
  have hL : constantCoeff (((-3 : ℤ) : ℚ) • (PowerSeries.log ℚ).subst (-(X : ℚ⟦X⟧) ^ 2)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_log_subst_neg_X_pow two_ne_zero,
      smul_zero]
  have hF2 : constantCoeff (artIndepFQ + artIndepFQ) = 0 := by
    rw [map_add, artIndep_constantCoeff_FQ, add_zero]
  have hfP : artIndep_fP = artIndepFQ + artIndepFQ +
      ((-3 : ℤ) : ℚ) • (PowerSeries.log ℚ).subst (-(X : ℚ⟦X⟧) ^ 2) := by
    rw [← artIndep_two_mul_LQ, artIndep_fP, mul_add, show (C (2 : ℚ) : ℚ⟦X⟧) = 2 from map_ofNat C 2]
    ring
  rw [hfP, exp_subst_add hF2 hL, exp_subst_add artIndep_constantCoeff_FQ artIndep_constantCoeff_FQ,
    artIndep_exp_FQ E hE, hW, map_mul, map_mul]

/-- The complex image of `L` is the series `Σ_{n ≥ 2 even} (3/n) zⁿ` in the definition of `P`. -/
theorem artIndep_map_LQ : map (algebraMap ℚ ℂ) artIndep_LQ =
    mk fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0 := by
  ext n
  rw [PowerSeries.coeff_map, artIndep_LQ, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs <;> simp

/-- `f_P = 2(P - log 2)` over `ℂ`. -/
theorem artIndep_map_fP :
    map (algebraMap ℚ ℂ) artIndep_fP = C (2 : ℂ) * (artIndepP - C (Real.log 2 : ℂ)) := by
  rw [artIndep_fP, map_mul, map_add, map_C, artIndep_map_LQ, artIndepP]
  simp only [map_ofNat]
  rw [artIndepF, artIndepFQ]
  ring

/-- `(1 - z²) L' = 3z` for `L = Σ_{n ≥ 2 even} (3/n) zⁿ`. -/
theorem artIndep_one_sub_X_sq_mul_derivative_L :
    (1 - X ^ 2 : ℂ⟦X⟧) *
        PowerSeries.derivative (mk fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0) =
      C (3 : ℂ) * X := by
  have hd : ∀ n, PowerSeries.coeff n (PowerSeries.derivative
      (mk fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0)) =
        if Even (n + 1) then 3 else 0 := by
    intro n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    by_cases he : Even (n + 1)
    · simp only [he, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, and_self, ↓reduceIte]
      push_cast
      exact div_mul_cancel₀ _ (by exact_mod_cast n.succ_ne_zero)
    · simp [he]
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', hd, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp
  · have h2 : 2 ≤ n + 1 + 1 := by omega
    have : Even (n + 1 + 1 + 1) ↔ Even (n + 1) := by
      rw [show n + 1 + 1 + 1 = n + 1 + 2 by ring, Nat.even_add]
      simp
    simp only [h2, ↓reduceIte, hd, show n + 1 + 1 - 2 + 1 = n + 1 by omega, this, sub_self]
    simp

/-- Rank three for `P` from rank two for `H`: `f_P = 2(P - log 2)` is transcendental over
`ℂ(z, H, H')` by logarithmic separation (`exp f_P = G²/(1 - z²)³` is integral), and
`ℂ(z)(P', P'') = ℂ(z)(H, H')`. -/
theorem artIndep_pressure_jets_of
    (hH : AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepH, PowerSeries.derivative artIndepH]) :
    AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepP, PowerSeries.derivative artIndepP,
      PowerSeries.derivative (PowerSeries.derivative artIndepP)] := by
  obtain ⟨g₁, h1, h2⟩ := artIndep_exists_int_H
  obtain ⟨W, hW⟩ := artIndep_exp_fP_integral
  have hZ := artIndep_log_separation artIndep_fP artIndep_constantCoeff_fP artIndep_fP_ne_zero W
    hW g₁ (PowerSeries.derivative g₁) (by rw [h1, h2]; exact hH)
  rw [h1, h2, artIndep_map_fP] at hZ
  refine artIndep_of_isAlgebraic hZ fun i ↦ ?_
  set B := Algebra.adjoin ℂ (Set.range ![(X : ℂ⟦X⟧), artIndepP, PowerSeries.derivative artIndepP,
    PowerSeries.derivative (PowerSeries.derivative artIndepP)]) with hB
  have hX : (X : ℂ⟦X⟧) ∈ B := Algebra.subset_adjoin ⟨0, rfl⟩
  have hP : artIndepP ∈ B := Algebra.subset_adjoin ⟨1, rfl⟩
  have hP' : PowerSeries.derivative artIndepP ∈ B := Algebra.subset_adjoin ⟨2, rfl⟩
  have hP'' : PowerSeries.derivative (PowerSeries.derivative artIndepP) ∈ B :=
    Algebra.subset_adjoin ⟨3, rfl⟩
  set L : ℂ⟦X⟧ := mk fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0 with hLdef
  have hdP : PowerSeries.derivative artIndepP = PowerSeries.derivative L + artIndepH := by
    rw [artIndepP, map_add, map_add, PowerSeries.derivative_C, zero_add]
    rfl
  have hL1 := artIndep_one_sub_X_sq_mul_derivative_L
  have hL2 : (1 - X ^ 2 : ℂ⟦X⟧) ^ 2 * PowerSeries.derivative (PowerSeries.derivative L) =
      C (3 : ℂ) * (1 + X ^ 2) := by
    have h3 := congrArg (fun f ↦ PowerSeries.derivative f) hL1
    simp only [Derivation.leibniz, smul_eq_mul, artIndep_derivative_one_sub_X_sq,
      PowerSeries.derivative_C, PowerSeries.derivative_X] at h3
    linear_combination (1 - X ^ 2) * h3 + 2 * X * hL1
  have h1X : (1 - X ^ 2 : ℂ⟦X⟧) ∈ B := sub_mem (one_mem _) (pow_mem hX 2)
  fin_cases i
  · exact isAlgebraic_algebraMap (⟨X, hX⟩ : B)
  · refine artIndep_isAlgebraic_of_mul_mem B h1X artIndep_one_sub_X_sq_ne_zero ?_
    have : (1 - X ^ 2) * artIndepH =
        (1 - X ^ 2) * PowerSeries.derivative artIndepP - C (3 : ℂ) * X := by
      rw [hdP, ← hL1]
      ring
    change (1 - X ^ 2) * artIndepH ∈ B
    rw [this]
    exact sub_mem (mul_mem h1X hP') (mul_mem (artIndep_C_mem B _) hX)
  · refine artIndep_isAlgebraic_of_mul_mem B (pow_mem h1X 2)
      (pow_ne_zero 2 artIndep_one_sub_X_sq_ne_zero) ?_
    have : (1 - X ^ 2) ^ 2 * PowerSeries.derivative artIndepH =
        (1 - X ^ 2) ^ 2 * PowerSeries.derivative (PowerSeries.derivative artIndepP) -
          C (3 : ℂ) * (1 + X ^ 2) := by
      rw [hdP, map_add, ← hL2]
      ring
    change (1 - X ^ 2) ^ 2 * PowerSeries.derivative artIndepH ∈ B
    rw [this]
    exact sub_mem (mul_mem (pow_mem h1X 2) hP'')
      (mul_mem (artIndep_C_mem B _) (add_mem (one_mem _) (pow_mem hX 2)))
  · exact isAlgebraic_algebraMap
      (⟨_, mul_mem (artIndep_C_mem B 2) (sub_mem hP (artIndep_C_mem B _))⟩ : B)

/-- **Conditional form of Theorem 1.3.** The growth statement of Theorem 6.4 implies all four
statements of Theorem 1.3 (this theorem uses no unproved input). -/
theorem artIndep_main_of_growth (hG : artIndep_growthStatement) :
    AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepH, PowerSeries.derivative artIndepH] ∧
      (∀ J : ℂ, J ≠ 0 → AlgebraicIndependent ℂ
        ![(X : ℂ⟦X⟧), artIndepEnergy J, PowerSeries.derivative (artIndepEnergy J)]) ∧
      AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepF, PowerSeries.derivative artIndepF,
        PowerSeries.derivative (PowerSeries.derivative artIndepF)] ∧
      AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepP, PowerSeries.derivative artIndepP,
        PowerSeries.derivative (PowerSeries.derivative artIndepP)] :=
  have hH := artIndep_energy_jets_of_rat (artIndep_energy_jets_rat_of_growth hG)
  ⟨hH, artIndep_energy_u_of hH, artIndep_free_energy_jets_of hH, artIndep_pressure_jets_of hH⟩

end Ising3D
