/- Reading edition
Bounds stage denominator exponents and evaluates their product to cancel the unit and size
factors in the formula for each stage coefficient.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses Indices2

namespace StageDenominatorCancellation

variable {s r : ℕ} {φ : Type}

theorem prod_pow_indicator [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : FactorIndex s r φ → R) (i₀ : FactorIndex s r φ) (n : ℕ) :
    ∏ i, F i ^ Indices2.of_single i₀ n i = F i₀ ^ n := by
  simp [Indices2.of_single, pow_ite]

theorem kappaWeight_le {ι : Type} [Fintype ι] (κ : RectangleRepresentation ι) (D W : ℕ) :
    κ.kindExponent D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold RectangleRepresentation.kindExponent
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem sum_natAbs_exponents_le {κ : RectangleRepresentation (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.IsAdmissible12 W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem denominator_exponent_le_stage_exponent [Fintype φ] [DecidableEq φ] {P : Wiring s r φ} {D W T θ g : ℕ}
    (hP : P.CutParameters W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : FactorIndex s r φ) : stageExponents P D W j f i ≤ weight13 g := by
  obtain ⟨-, -, -, hPSpec, hG, -⟩ := hP
  have h1 := kappaWeight_le (P.shape f) D W
  have h2 := sum_natAbs_exponents_le (hPSpec f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : FactorIndex s r φ) n, Indices2.of_single i₀ n i ≤ n := fun i₀ n => by
    unfold Indices2.of_single
    split_ifs <;> omega
  have hk : stageExponents P D W j f i ≤ (P.shape f).kindExponent D W + P.G j := by
    have h5 := hs (unitFactorIndex (P.shape f).real) ((P.shape f).kindExponent D W)
    have hSApplied := hs sizeFactorIndex (P.G j)
    simp only [stageExponents, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold weight13
  nlinarith

theorem eval_denominator_factor_product [Fintype φ] [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^ stageExponents P D W j f i =
      evaluationHom2 c x (unitFactorVariable (P.shape f).real) ^ (P.shape f).kindExponent D W *
        evaluationHom2 c x (size (P.shape f).real) ^ P.G j := by
  simp only [stageExponents, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_indicator]
  cases (P.shape f).real
  · simp [stageFactorPoly, unitFactorIndex, size]
  · simp only [↓reduceIte, prod_pow_indicator]
    simp [stageFactorPoly, unitFactorIndex, sizeFactorIndex, size]

end StageDenominatorCancellation

open StageDenominatorCancellation in
theorem stage_denominator_cancellation : StageDenominatorCancellation := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 hLineBundle R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := hLineBundle
  have hden : E * ∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^ weight13 g = 1 := by
    rw [mul_comm, ← hE]
    simp [exists_shift_large_norm_denominator, map_prod, map_pow]
  have key := hFE R (FactorIndex s r φ) (fun i => evaluationHom2 c x (stageFactorPoly P 𝓛 i)) (weight13 g)
    (stageExponents P D W j f) E (evaluationHom2 c x (stageProductPoly P 𝓛 D T j f))
    (fun i => denominator_exponent_le_stage_exponent hP (by omega) j f i) hden
  rw [eval_denominator_factor_product] at key
  calc z.β (some j) f * u ^ κ.kindExponent D W * v ^ P.G j
      = E * (evaluationHom2 c x (stageProductPoly P 𝓛 D T j f) * ∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^
          (weight13 g - stageExponents P D W j f i)) * (evaluationHom2 c x (unitFactorVariable (P.shape f).real) ^
          (P.shape f).kindExponent D W * evaluationHom2 c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, clearedRepresentatives, betaNumeratorPoly, scaledPoly, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = evaluationHom2 c x (stageProductPoly P 𝓛 D T j f) := key
    _ = _ := by simp [z, clearedRepresentatives, stageProductPoly, map_prod, map_pow]

end ArithmeticCore.FixedDegree2
