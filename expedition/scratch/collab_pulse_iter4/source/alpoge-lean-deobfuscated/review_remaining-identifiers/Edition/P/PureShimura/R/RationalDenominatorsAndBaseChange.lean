/- Reading edition
Clears denominators of rational vectors and representation matrices by a uniform positive
multiple, and shows a rational vector in the extended-scalar span of a rational subspace
already lies in it.
-/

import P.PureShimura.Z.ZilberPinkReductionInputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion.PadicLimits
open Matrix
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex ex intToRat)

theorem exists_integral_galois_fixed (a1 : Siegel2.NormalizedThetaGaloisExistence) (g : ℕ) : ∃ ζ : ℂ, IsIntegral ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ τ ∈ Siegel2.siegelProof g,
    ∃ τ' v, Siegel2.GaloisCompatibleData σ τ τ' v ∧ Siegel2.CongruentMod 3 (v 3) 1 := by
  obtain ⟨M₀, h0, H⟩ := a1 g
  have hM : 0 < 3 * M₀ := by omega
  replace H := H _ hM (Dvd.intro_left 3 rfl)
  have d3 : 3 ∣ 3 * M₀ := Dvd.intro _ rfl
  generalize 3 * M₀ = M at *
  have n0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨ex (1 / (2 * M ^ 2)), IsIntegral.of_pow (n := 2 * M ^ 2) (by positivity) ?_, fun σ s τ t => ?_⟩
  · have : ((2 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (1 / (2 * M ^ 2))) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [ex, ← Complex.exp_nat_mul, this, Complex.exp_two_pi_mul_I]; exact isIntegral_one
  obtain ⟨τ', v, m, k, e1, e2⟩ := H σ τ t
  rw [s, ex, ex, Complex.exp_eq_exp_iff_exists_int] at e2
  obtain ⟨j, e2⟩ := e2
  have hOneEqC : (1 : ℂ) = k + j * (2 * M ^ 2) := by
    have := mul_left_cancel₀ Complex.two_pi_I_ne_zero
      (e2.trans (show _ = 2 * Real.pi * Complex.I * (k / (2 * M ^ 2) + j) by ring))
    field_simp at this; linear_combination this
  have hOneEqZ : (1 : ℤ) = k + j * (2 * M ^ 2) := by exact_mod_cast hOneEqC
  refine ⟨τ', v, m, fun a b => ?_⟩
  have c := m.action_entry_compatible 3 (2 * M ^ 2) (by positivity) (Dvd.dvd.mul_left (dvd_pow d3 two_ne_zero) 2) a b
  obtain ⟨r, rfl⟩ := d3
  have d : (3 : ℤ) ∣ k - 1 := ⟨-(j * 6 * r ^ 2), by push_cast at hOneEqZ; linear_combination -hOneEqZ⟩
  have : ((3 : ℕ) : ℤ) ∣ (fromBlocks (k • 1) 0 0 1 - 1 : MatrixFamily g ℤ) a b := by
    rcases a with a | a <;> rcases b with b | b
    · by_cases h : a = b
      · subst h; simpa only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Nat.cast_ofNat] using d
      · simp only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_ne h, one_apply_ne (Sum.inl_injective.ne h), smul_zero, sub_zero, dvd_zero]
    all_goals simp [one_apply]
  rw [e1] at c
  simpa only [Matrix.sub_apply, sub_add_sub_cancel] using dvd_add c this

theorem den {κ : Type} [Fintype κ] (x : κ → ℚ) : ∃ e : ℕ, 0 < e ∧ ∃ a : κ → ℤ, ∀ i, (a i : ℚ) = e * x i := by
  choose c h using fun i => exists_eq_mul_right_of_dvd (Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i))
  exact ⟨_, Finset.prod_pos fun i _ => (x i).den_pos, fun i => (x i).num * c i, fun i => by
    rw [h i]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
section
variable {D : Datum2} {g : ℕ} {U U' : RationalSubspace D.n} {K : Type} [Field K] [CharZero K]
theorem matrixCentralizer_nsmul (t : ℕ) (a : Vec2 D.n ℤ) : matrixCentralizer (t • a) = (t : ℚ) • matrixCentralizer a := by ext; simp [matrixCentralizer]
theorem exists_uniform_denominator_multiple (ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ) : ∃ e : ℕ, 0 < e ∧ ∀ (t d : ℕ) a, e ∣ t → ∃ A, intToRat A = (d : ℚ) • ρ (matrixCentralizer (t • a)) := by
  obtain ⟨e, p, A, h⟩ := den fun q : Fin D.n × SymplecticIndex g × SymplecticIndex g => ρ (Pi.single q.1 1) q.2.1 q.2.2
  refine ⟨e, p, ?_⟩
  rintro _ d a ⟨t, rfl⟩
  refine ⟨Matrix.of fun r s => ∑ i, d * t * a i * A (i, r, s), ?_⟩
  rw [pi_eq_sum_univ' (matrixCentralizer _), map_sum]
  ext r s
  simp only [intToRat, map_apply, of_apply, Matrix.smul_apply, Matrix.sum_apply, map_smul, smul_eq_mul, Finset.mul_sum, matrixCentralizer_nsmul, Pi.smul_apply]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [h, matrixCentralizer]; ring
theorem intertwines_iff_on_span {P : Submodule K (Vec2 D.n K)} {t : ℕ} (p : 0 < t) (h : ∀ a, matrixCentralizer a ∈ U → (fun i => ((t • a) i : K)) ∈ P) :
    Submodule.span K ((fun (x : Vec2 D.n ℚ) j => (x j : K)) '' U) ≤ P := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨e, q, a, k⟩ := den x
  have := P.smul_mem ((t * e : K))⁻¹ (h a (by rw [show matrixCentralizer a = (e : ℚ) • x from funext k]; exact U.smul_mem _ m))
  have p' : (t : K) ≠ 0 := Nat.cast_ne_zero.2 p.ne'
  have q' : (e : K) ≠ 0 := Nat.cast_ne_zero.2 q.ne'
  refine (congrArg (· ∈ P) (funext fun i => ?_)).mp this
  have : (a i : K) = e * x i := by exact_mod_cast k i
  simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  push_cast; rw [this]; field_simp
theorem mem_of_mem_span_baseChange {x : Vec2 D.n ℚ} (h : (fun j => (x j : K)) ∈ Submodule.span K ((fun (x : Vec2 D.n ℚ) j => (x j : K)) '' U)) : x ∈ U := by
  have : ∀ z ∈ Submodule.span K ((fun (x : Vec2 D.n ℚ) j => (x j : K)) '' U), ∀ φ : K →ₗ[ℚ] ℚ, (fun j => φ (z j)) ∈ U := fun z m => by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨x, m, rfl⟩ := m
      refine fun φ => (congrArg (· ∈ U) (funext fun j => ?_)).mp (U.smul_mem (φ 1) m)
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
    | zero => intro φ; simp only [Pi.zero_apply, map_zero]; exact zero_mem U
    | add _ _ _ _ a b => intro φ; simp only [Pi.add_apply, map_add]; exact add_mem (a φ) (b φ)
    | smul c _ _ a => exact fun φ => a (φ ∘ₗ LinearMap.mulLeft ℚ c)
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  exact (congrArg (· ∈ U) (funext fun j => LinearMap.congr_fun e (x j))).mp (this _ h φ)
end

end PureShimura2.HasPermutationExpansion.PadicLimits
