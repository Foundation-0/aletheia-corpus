/- Reading edition
Derives quasi-periodicity of theta functions under integer translations and shows that
shifted values depend only on residues modulo 2N², yielding well-defined level functions
and lattice translation formulas.
-/

import Mathlib
import P.AdditionalResults.T.ThetaTranscendenceProofStatements
set_option autoImplicit false

noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex

variable {ι : Type} [Fintype ι]

private lemma expTwoPiI_add (s t : ℝ) : hIdem4 (s + t) = hIdem4 s * hIdem4 t := by
  unfold hIdem4; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma expTwoPiI_add_int (t : ℝ) (k : ℤ) : hIdem4 (t + k) = hIdem4 t := by
  rw [expTwoPiI_add]
  have : hIdem4 k = 1 := by
    unfold hIdem4
    rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
  rw [this, mul_one]

private lemma expTwoPiI_neg_mul_self (t : ℝ) : hIdem4 (-t) * hIdem4 t = 1 := by
  rw [← expTwoPiI_add, neg_add_cancel]; unfold hIdem4; simp

private lemma blockVector_add_left2 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    logDeriv2 E (x + y) z = logDeriv2 E x z + logDeriv2 E y z := by
  simp [logDeriv2, add_dotProduct]

private lemma blockVector_add_right2 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    logDeriv2 E x (y + z) = logDeriv2 E x y + logDeriv2 E x z := by
  simp [logDeriv2, mulVec_add, dotProduct_add]

private lemma pairing_smul_left5 (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    logDeriv2 E (c • x) y = c * logDeriv2 E x y := by
  simp [logDeriv2, smul_dotProduct]

private lemma pairing_smul_right5 (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    logDeriv2 E x (c • y) = c * logDeriv2 E x y := by
  simp [logDeriv2, mulVec_smul, dotProduct_smul]

private lemma blockVector_antisymm2 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : logDeriv2 E x y = -logDeriv2 E y x := by
  unfold logDeriv2
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, ← transpose_map, hE,
    Matrix.map_neg _ (fun a => Int.cast_neg a), neg_mulVec, dotProduct_neg]

private lemma pairing_intCast (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    logDeriv2 E (augmentedCoords a) (augmentedCoords b) = ((a ⬝ᵥ (E *ᵥ b) : ℤ) : ℝ) := by
  simp [logDeriv2, augmentedCoords, dotProduct, mulVec]

private lemma theta_add_int_eq {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : twistedTranslate E (augmentedCoords a) θ = s • θ) (q : ι → ℝ) :
    θ (q + augmentedCoords a) = s * hIdem4 (-logDeriv2 E (augmentedCoords a) q / 2) * θ q := by
  have h := congrFun hs q
  simp only [twistedTranslate, Pi.smul_apply, smul_eq_mul] at h
  rw [neg_div]
  linear_combination hIdem4 (-(logDeriv2 E (augmentedCoords a) q / 2)) * h - θ (q + augmentedCoords a) * expTwoPiI_neg_mul_self (logDeriv2 E (augmentedCoords a) q / 2)

private lemma theta_add_two_int (hA : FirstAuxIndex) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : thetaChar E J θ) (μ : ι → ℤ) (p : ι → ℝ) :
    θ (p + (2 : ℝ) • augmentedCoords μ) = hIdem4 (-logDeriv2 E (augmentedCoords μ) p) * θ p := by
  have hT : twistedTranslate E (augmentedCoords μ) (twistedTranslate E (augmentedCoords μ) θ) = θ := by
    rcases hθ.remaining_condition μ with h | h <;> rw [h]
    · exact h
    · have : twistedTranslate E (augmentedCoords μ) (-θ) = -twistedTranslate E (augmentedCoords μ) θ := by funext x; simp [twistedTranslate]
      rw [this, h, neg_neg]
  have h1 := (hA ι E J).1 (augmentedCoords μ) (augmentedCoords μ) θ
  have h0 : logDeriv2 E (augmentedCoords μ) (augmentedCoords μ) = 0 := by
    have := blockVector_antisymm2 hθ.right_base_of_compatible_forms.fiberPerm (augmentedCoords μ) (augmentedCoords μ); linarith
  rw [hT, h0, zero_div, show hIdem4 0 = 1 by unfold hIdem4; simp, one_smul] at h1
  have h3 := congrFun h1 p
  simp only [twistedTranslate] at h3
  rw [blockVector_add_left2, show (logDeriv2 E (augmentedCoords μ) p + logDeriv2 E (augmentedCoords μ) p) / 2 = logDeriv2 E (augmentedCoords μ) p by ring] at h3
  rw [two_smul, h3, ← mul_assoc, expTwoPiI_neg_mul_self, one_mul]

omit [Fintype ι] in
private lemma exists_reduction_val_eq (N : ℕ) (hN : 0 < N) (a : ι → ℤ) :
    ∃ c : ι → ℤ, ∀ i, (((reduce2 N a i).val : ℕ) : ℤ) = a i + 2 * (N : ℤ) ^ 2 * c i := by
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  refine ⟨fun i => -(a i / (2 * (N : ℤ) ^ 2)), fun i => ?_⟩
  simp only [reduce2]
  rw [ZMod.val_intCast]
  push_cast
  linear_combination Int.emod_add_mul_ediv (a i) (2 * (N : ℤ) ^ 2)

private lemma shifted_theta_periodic_mod (hA : FirstAuxIndex) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : thetaChar E J θ) (N : ℕ) (hN : 0 < N) (a b carryA carryB : ι → ℤ) :
    twistedTranslate E (survives N (a + (2 * (N : ℤ) ^ 2) • carryA)) θ (survives N (b + (2 * (N : ℤ) ^ 2) • carryB)) =
      twistedTranslate E (survives N a) θ (survives N b) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hx : ∀ u c : ι → ℤ,
      survives N (u + (2 * (N : ℤ) ^ 2) • c) = (N : ℝ)⁻¹ • augmentedCoords u + (2 * N : ℝ) • augmentedCoords c := by
    intro u c; funext i; simp [survives, augmentedCoords]; field_simp
  have hf : ∀ u : ι → ℤ, survives N u = (N : ℝ)⁻¹ • augmentedCoords u := by
    intro u; funext i; simp [survives, augmentedCoords, div_eq_inv_mul]
  set μ : ι → ℤ := fun i => N * (carryA i + carryB i)
  have hμ : augmentedCoords μ = (N : ℝ) • (augmentedCoords carryA + augmentedCoords carryB) := by funext i; simp [μ, augmentedCoords]
  have hAugmentedSum : (N : ℝ)⁻¹ • augmentedCoords b + (2 * N : ℝ) • augmentedCoords carryB + ((N : ℝ)⁻¹ • augmentedCoords a + (2 * N : ℝ) • augmentedCoords carryA)
      = ((N : ℝ)⁻¹ • augmentedCoords b + (N : ℝ)⁻¹ • augmentedCoords a) + (2 : ℝ) • augmentedCoords μ := by
    rw [hμ]; funext i; simp; ring
  rw [hx, hx, hf, hf]
  simp only [twistedTranslate]
  rw [hAugmentedSum, theta_add_two_int hA hθ, ← mul_assoc]
  congr 1
  conv_rhs => rw [← expTwoPiI_add_int _ (a ⬝ᵥ (E *ᵥ carryB) + 2 * (N : ℤ) ^ 2 * (carryA ⬝ᵥ (E *ᵥ carryB))
    - carryA ⬝ᵥ (E *ᵥ a) - carryB ⬝ᵥ (E *ᵥ b) - carryB ⬝ᵥ (E *ᵥ a))]
  rw [← expTwoPiI_add, hμ]
  congr 1
  simp only [blockVector_add_left2, blockVector_add_right2, pairing_smul_left5, pairing_smul_right5, pairing_intCast]
  push_cast
  field_simp
  ring

private lemma shifted_theta_add_int {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : twistedTranslate E (augmentedCoords a) θ = s • θ) (p y : ι → ℝ) (k : ℤ) (hk : logDeriv2 E y (augmentedCoords a) = k) :
    twistedTranslate E y θ (p + augmentedCoords a) = s * hIdem4 (-logDeriv2 E (augmentedCoords a) p / 2) * twistedTranslate E y θ p := by
  simp only [twistedTranslate]
  rw [add_right_comm, theta_add_int_eq hs]
  have key : hIdem4 (logDeriv2 E y (p + augmentedCoords a) / 2) * hIdem4 (-logDeriv2 E (augmentedCoords a) (p + y) / 2)
      = hIdem4 (-logDeriv2 E (augmentedCoords a) p / 2) * hIdem4 (logDeriv2 E y p / 2) := by
    conv_rhs => rw [← expTwoPiI_add, ← expTwoPiI_add_int _ k]
    rw [← expTwoPiI_add]; congr 1
    rw [blockVector_add_right2, blockVector_add_right2, blockVector_antisymm2 hE (augmentedCoords a) y, hk]; ring
  linear_combination (s * θ (p + y)) * key

theorem ComponentCoverFromAction : FirstAuxIndex → LevelFourPeriodicVectorsFixed := by
  intro hA ι _ _ E J θ hθ
  refine ⟨fun N hN a b => ?_, fun L p a ha => ?_, fun L N' y hN' hL hy => ?_⟩
  · obtain ⟨carryA, hca⟩ := exists_reduction_val_eq N hN a
    obtain ⟨carryB, hcb⟩ := exists_reduction_val_eq N hN b
    have hLiftAEq : (fun i => (((reduce2 N a i).val : ℕ) : ℤ)) = a + (2 * (N : ℤ) ^ 2) • carryA := by
      funext i; simp [hca i]
    have hLiftBEq : (fun i => (((reduce2 N b i).val : ℕ) : ℤ)) = b + (2 * (N : ℤ) ^ 2) • carryB := by
      funext i; simp [hcb i]
    simp only [constrainedValue]
    rw [hLiftAEq, hLiftBEq]
    exact shifted_theta_periodic_mod hA hθ N hN a b carryA carryB
  · rcases hθ.remaining_condition a with h | h
    · refine ⟨1 * hIdem4 (-logDeriv2 E (augmentedCoords a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact shifted_theta_add_int hθ.right_base_of_compatible_forms.fiberPerm (by rw [h, one_smul]) p y k hk
    · refine ⟨-1 * hIdem4 (-logDeriv2 E (augmentedCoords a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact shifted_theta_add_int hθ.right_base_of_compatible_forms.fiberPerm (by rw [h, neg_one_smul]) p y k hk
  · have hMulInvEqOne : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hθ.right_base_of_compatible_forms.wittVariables
    have hR : E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ) = 1 := by
      have h := congrArg (Int.castRingHom ℝ).mapMatrix hMulInvEqOne
      rwa [map_mul, map_one] at h
    have hz : ∀ j, ∃ z : ℤ, logDeriv2 E y (augmentedCoords (N' • Pi.single j 1)) = z := fun j => hy _ (hL _)
    choose z hz using hz
    have hScaledVecMulEq : (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ)) = augmentedCoords z := by
      funext j
      have hs : augmentedCoords (N' • Pi.single j 1 : ι → ℤ) = (N' : ℝ) • Pi.single j 1 := by
        funext i; simp [augmentedCoords, Pi.single_apply]
      rw [Pi.smul_apply, smul_eq_mul]
      simp only [augmentedCoords] at hz ⊢
      rw [← hz j]
      change _ = logDeriv2 E y (augmentedCoords (N' • Pi.single j 1 : ι → ℤ))
      rw [hs, pairing_smul_right5]
      unfold logDeriv2
      rw [dotProduct_mulVec, dotProduct_single, mul_one]
    refine ⟨vecMul z E⁻¹, ?_⟩
    have hy' : (N' : ℝ) • y = augmentedCoords (vecMul z E⁻¹) := by
      calc (N' : ℝ) • y
          = (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [hR, vecMul_one]
        _ = vecMul ((N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ))) ((E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [← vecMul_vecMul, smul_vecMul]
        _ = augmentedCoords (vecMul z E⁻¹) := by
            rw [hScaledVecMulEq]; funext k; simp [augmentedCoords, vecMul, dotProduct]
    have hNNeZero : (N' : ℝ) ≠ 0 := by positivity
    funext i
    have := congrFun hy' i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [survives]
    rw [← show (augmentedCoords (vecMul z E⁻¹)) i = ((vecMul z E⁻¹ i : ℤ) : ℝ) from rfl, ← this]
    field_simp

end ThetaMatrixArithmetic
