import Ising.Shared.DifferentialEquations.Chudnovsky.KeyOrdinary

/-!
# Chudnovsky's theorem over `ℚ`: the key lemma for a general `T ≠ 0`

Reduction of the key lemma to an ordinary point by a translation `X ↦ X + z₀`.
-/

open Polynomial Matrix

namespace Ising3D

/-- The sequences `Y^{a,U}_j` commute with the translation `X ↦ X + z₀` of all the data. -/
theorem chudY_taylor {n : ℕ} (z₀ : ℚ) (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (a : ℕ)
    (U : Fin n → ℚ[X]) (j : ℕ) (i : Fin n) :
    taylor z₀ (chudY T B a U j i) =
      chudY (taylor z₀ T) (B.map (taylor z₀)) a (fun k ↦ taylor z₀ (U k)) j i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    have hnat : ∀ m : ℕ, taylor z₀ ((m : ℕ) : ℚ[X]) = ((m : ℕ) : ℚ[X]) := fun m ↦ by
      rw [← C_eq_natCast, taylor_C]
    rw [chudY_succ_apply, chudY_succ_apply, map_sub, map_sub, map_sum, taylor_mul, taylor_mul,
      taylor_mul, hnat, taylor_derivative, taylor_derivative, ih i]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [taylor_mul, ih k, Matrix.map_apply]

/-- `det (Y_0 | … | Y_{n-1})` commutes with the translation `X ↦ X + z₀` of all the data. -/
theorem chudYmat_taylor_det {n : ℕ} (z₀ : ℚ) (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X])
    (U : Fin n → ℚ[X]) :
    (chudYmat (taylor z₀ T) (B.map (taylor z₀)) (fun k ↦ taylor z₀ (U k))).det =
      taylor z₀ (chudYmat T B U).det := by
  have h1 : chudYmat (taylor z₀ T) (B.map (taylor z₀)) (fun k ↦ taylor z₀ (U k)) =
      (taylorAlgHom z₀).toRingHom.mapMatrix (chudYmat T B U) := by
    ext1 i j
    rw [chudYmat_apply, RingHom.mapMatrix_apply, Matrix.map_apply, chudYmat_apply,
      ← chudY_taylor]
    rfl
  rw [h1, ← RingHom.map_det]
  rfl

/-- **Key lemma (A9.5).** Let `T ∈ ℚ[X]`, `T ≠ 0`, and `B ∈ M_n(ℚ[X])`. There is `c0` such that
for every `U ∈ ℚ[X]^n` with `det (Y^{0,U}_0 | … | Y^{0,U}_{n-1}) = 0` there is `λ ∈ ℚ[X]^n`,
`λ ≠ 0`, with `natDegree λ_i ≤ c0` and `Σ_i λ_i U_i = 0`.
Proof: choose `z₀ ∈ ℚ` with `T(z₀) ≠ 0` and let `τ := Polynomial.taylor z₀`, a ring
automorphism commuting with `derivative`; then `τ Y^{0,U}_j` is the sequence of `τ U` for the
data `(τ T, τ B)`, `coeff_0 (τ T) = T(z₀) ≠ 0` and `det` commutes with `τ`. Apply
`chud_key_lemma_ordinary` to `(τ T, τ B)` and transport `λ` back by `taylor (-z₀)`, which
preserves `natDegree`. -/
theorem chud_key_lemma {n : ℕ} (T : ℚ[X]) (hT : T ≠ 0) (B : Matrix (Fin n) (Fin n) ℚ[X]) :
    ∃ c0 : ℕ, ∀ U : Fin n → ℚ[X], (chudYmat T B U).det = 0 →
      ∃ l : Fin n → ℚ[X], l ≠ 0 ∧ (∀ i, (l i).natDegree ≤ c0) ∧ ∑ i, l i * U i = 0 := by
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℚ, T.eval z₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (Polynomial.funext fun r ↦ by rw [h r, eval_zero])
  obtain ⟨c0, hc0⟩ := chud_key_lemma_ordinary (taylor z₀ T)
    (by rwa [taylor_coeff_zero]) (B.map (taylor z₀))
  refine ⟨c0, fun U hU ↦ ?_⟩
  obtain ⟨l, hl0, hldeg, hlU⟩ := hc0 (fun k ↦ taylor z₀ (U k))
    (by rw [chudYmat_taylor_det, hU, map_zero])
  refine ⟨fun i ↦ taylor (-z₀) (l i), ?_, fun i ↦ ?_, ?_⟩
  · intro h
    refine hl0 (funext fun i ↦ ?_)
    have := congrFun h i
    rwa [Pi.zero_apply, taylor_eq_zero] at this
  · rw [natDegree_taylor]
    exact hldeg i
  · have h1 := congrArg (taylor (-z₀)) hlU
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [taylor_mul, taylor_taylor, neg_add_cancel, taylor_zero]

end Ising3D
