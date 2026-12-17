/- Reading edition
Collects identities for the complex exponential, roots of unity and theta values, showing
theta values are unchanged under characteristic congruences and describing Galois action
with matrix congruences modulo four.
-/

import P.Siegel.G.GaloisTorsionFieldStatements
import P.Siegel.M.MatrixCongruenceAndThetaOrbitLemmas

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusInputs
open Matrix Complex Siegel2.CongruenceAndGaloisLifting
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Siegel2.uniformHeightOrSubspace

theorem ex_intCast (n : ℤ) : ex n = 1 := by
  rw [ex, mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem ex_ne_zero (z : ℂ) : ex z ≠ 0 := exp_ne_zero _
theorem ex_pow_eq_ex_mul (z : ℂ) (n : ℕ) : ex z ^ n = ex (n * z) := by
  rw [ex, ex, ← exp_nat_mul]; congr 1; ring
theorem isPrimitiveRoot_ex_inv {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  have := Complex.isPrimitiveRoot_exp n h.ne'
  rwa [ex, mul_one_div]
theorem exists_pow_ex_eq_ex_div {M : ℕ} (h : 0 < M) (s : ℤ) : ∃ k : ℕ, ex (1 / (8 * M ^ 2)) ^ k = ex (s / M) := by
  have p : 0 < 8 * M ^ 2 := by positivity
  have : NeZero (8 * M ^ 2) := ⟨p.ne'⟩
  have hCastMNeZero : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  obtain ⟨k, -, hk⟩ := (isPrimitiveRoot_ex_inv p).eq_pow_of_pow_eq_one (ξ := ex (s / M)) (by
    rw [ex_pow_eq_ex_mul, ← ex_intCast (8 * M * s)]; congr 1; push_cast; field_simp)
  exact ⟨k, by rw [← hk]; push_cast; rfl⟩

theorem exists_root_of_unity_factor_of_dvd_sub (t0 : ThetaTranslationAndLevelMonotonicity) {N : ℕ} (hN : 0 < N) (r : ℤ) {a b : SymplecticIndex g → ℤ} (h : ∀ i, 2 * N * r ∣ a i - b i) :
    ∃ s : ℤ, ∀ τ : CoordinateFamily g, (exceptionRateNNReal τ fun i => (a i : ℚ) / N) = ex ((r * s : ℤ) / N) * exceptionRateNNReal τ fun i => (b i : ℚ) / N := by
  choose m hm using h
  have hPos13 : (N : ℚ) ≠ 0 := by positivity
  have hNPos4 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨∑ j, (b (.inl j) * m (.inr j) - b (.inr j) * m (.inl j) + 2 * N * r * m (.inl j) * m (.inr j)),
    fun τ => ?_⟩
  have e : (fun i => (a i : ℚ) / N) = fun i => (b i : ℚ) / N + ((2 * r * m i : ℤ) : ℚ) := by
    funext i
    have : (a i : ℚ) = b i + 2 * N * r * m i := by
      exact_mod_cast (by linarith [hm i] : a i = b i + 2 * N * r * m i)
    rw [this]; push_cast; field_simp
  rw [e, (t0 g).1 τ (fun i => (b i : ℚ) / N) fun i => 2 * r * m i]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by field_simp
theorem thetaValue_congr_two_mul_sq (t0 : ThetaTranslationAndLevelMonotonicity) {N : ℕ} (hN : 0 < N) {a b : SymplecticIndex g → ℤ} (h : ∀ i, (2 * N * N : ℤ) ∣ a i - b i) (τ : CoordinateFamily g) :
    (exceptionRateNNReal τ fun i => (a i : ℚ) / N) = exceptionRateNNReal τ fun i => (b i : ℚ) / N := by
  obtain ⟨s, hs⟩ := exists_root_of_unity_factor_of_dvd_sub t0 hN N h
  have hNPos4 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hs, show (((N * s : ℤ) : ℂ)) / N = s by push_cast; field_simp, ex_intCast, one_mul]
theorem dvd_mulVec_sub_of_congr {K : ℕ} {A B : MatrixFamily g ℤ} (h : CongruentMod K A B) (a : SymplecticIndex g → ℤ) (i : SymplecticIndex g) :
    (K : ℤ) ∣ (A *ᵥ a) i - (B *ᵥ a) i := by
  rw [← Pi.sub_apply, ← sub_mulVec]
  exact Finset.dvd_sum (s := Finset.univ) fun j _ => (h i j).mul_right (a j)
theorem dvd_sub_mulVec_of_congr_one {K : ℕ} {A : MatrixFamily g ℤ} (h : CongruentMod K A 1) (a : SymplecticIndex g → ℤ) (i : SymplecticIndex g) :
    (K : ℤ) ∣ a i - (A *ᵥ a) i := by
  have := dvd_mulVec_sub_of_congr (matrix_congr_symm h) a i
  rwa [one_mulVec] at this
theorem theta_slot_eq_eval_div (M : ℕ) (τ : CoordinateFamily g) (c : LayeredIndex g M) : thetaConstantAtLevel M τ c = exceptionRateNNReal τ fun i => (((c i : ℕ) : ℤ) : ℚ) / M := by
  simp [thetaConstantAtLevel]
theorem shifted_eq_eval_div (l : ℕ) (τ : CoordinateFamily g) (a : AuxVar2 g) : hShiftIndep2 (2 * l) τ a = exceptionRateNNReal τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  unfold hShiftIndep2; congr 1; funext i; push_cast; ring

theorem galois_action_on_theta_values2 (t0 : ThetaTranslationAndLevelMonotonicity) {M : ℕ} (M0 : 0 < M) (c₀ : LayeredIndex g M) {u : ℕ → MatrixFamily g ℤ}
    (hu : CongruentMod (2 * M) (u (2 * M ^ 2)) 1) : ∃ k : ℕ, ∀ σ τ τ', GaloisCompatibleData σ τ τ' u → thetaConstantAtLevel M τ c₀ ≠ 0 →
      thetaConstantAtLevel M τ' c₀ ≠ 0 ∧ (CongruentMod (2 * M ^ 2) (u (2 * M ^ 2)) 1 → ex (1 / (8 * M ^ 2)) ^ k = 1) ∧
      ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
        σ (modular_uniform_below_budget l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * modular_uniform_below_budget l c₀ τ' (u N *ᵥ a) := by
  obtain ⟨s, hs⟩ := exists_root_of_unity_factor_of_dvd_sub t0 M0 1 (a := fun i => (c₀ i : ℕ)) (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ))
    fun i => by simpa using dvd_sub_mulVec_of_congr_one hu (fun i => (c₀ i : ℕ)) i
  obtain ⟨k, hk⟩ := exists_pow_ex_eq_ex_div M0 (1 * s)
  refine ⟨k, fun σ τ τ' m n0 => ?_⟩
  obtain ⟨κ, hKappaSpec, hκ⟩ := m.val
  have e1 := hκ M (2 * M ^ 2) (by positivity) dvd_rfl fun i => (c₀ i : ℕ)
  have e2 := hs τ'
  rw [← theta_slot_eq_eval_div] at e1 e2
  rw [← hk] at e2
  have z0 : ex (1 / (8 * M ^ 2)) ^ k ≠ 0 := pow_ne_zero _ (ex_ne_zero _)
  have n1 := right_ne_zero_of_mul (e1 ▸ (map_ne_zero σ).2 n0)
  refine ⟨e2 ▸ mul_ne_zero z0 n1, fun h => ?_, fun l N hPos13 d a => ?_⟩
  · rw [theta_slot_eq_eval_div, thetaValue_congr_two_mul_sq t0 M0 (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ)) fun i => by
      have := dvd_sub_mulVec_of_congr_one h (fun i => (c₀ i : ℕ)) i
      push_cast at this
      rwa [mul_assoc, ← sq]] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [modular_uniform_below_budget, modular_uniform_below_budget, map_div₀, shifted_eq_eval_div, shifted_eq_eval_div, hκ (4 * l) N hPos13 (by convert d using 1; ring), e1, e2]
    field_simp

theorem congr_one_of_mod_four {K : ℕ} {A : MatrixFamily g ℤ} (d : 4 ∣ K) (h : CongruentMod 4 A 1) (h' : CongruentMod K A 1 ∨ CongruentMod K A (-1)) :
    CongruentMod K A 1 := by
  refine h'.elim id fun h' i j => ?_
  have a := h i i
  have b := matrix_congr_of_dvd d h' i i
  simp only [Matrix.sub_apply, Matrix.neg_apply, one_apply_eq] at a b
  omega

theorem bounded_theta_action_matrices (a2 : SecondAuxIndex) (h4 : GaloisCompositionAndLevelFourAction) (t0 : ThetaTranslationAndLevelMonotonicity) : BoundedThetaActionMatrices := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, -⟩ c₀ γ hγ hGammaAux
  have c2 := congr_one_of_mod_four (lv.2.1.mul_left 2) hGammaAux (theta_group_congr_sign_two_mul_level lv hγ)
  obtain ⟨k, hk⟩ := galois_action_on_theta_values2 t0 lv.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨c2, k, fun τ hτ n0 => ?_⟩
  obtain ⟨n1, z, h⟩ := hk _ _ _ ((h4 g).2 γ τ hτ (.inl hGammaAux)) n0
  obtain ⟨s, s0, hs⟩ := ((a2 g M 𝒯 lv).1 γ).1 hγ τ hτ
  refine ⟨n1, ?_, fun l hL => ?_⟩
  · funext c
    rw [valueRatio, valueRatio, hs]
    exact mul_div_mul_left _ _ s0
  · have h1 : ∀ a, modular_uniform_below_budget l c₀ τ a = _ := h l _ (by positivity) dvd_rfl
    refine ⟨h1, fun c => funext fun a => ?_⟩
    rw [h1, z (matrix_congr_of_dvd ⟨16 * l ^ 2, by ring⟩ c), one_mul, modular_uniform_below_budget, modular_uniform_below_budget, shifted_eq_eval_div, shifted_eq_eval_div,
      thetaValue_congr_two_mul_sq t0 (by omega) fun i => Dvd.dvd.trans ⟨M ^ 2, by push_cast; ring⟩ (dvd_sub_mulVec_of_congr_one c a i)]

end Siegel2.FrobeniusInputs
