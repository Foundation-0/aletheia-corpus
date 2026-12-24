/- Reading edition
Bounds the scaled sizes of the iterated critical polynomial and its critical values for a
padded monic derivative resultant by two growth jumps.
-/

module
public import P.Arithmetic.P.PolynomialOperationSizeBounds
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Vojta.C.ComputableGrowthJumps

@[expose] public section

noncomputable section

open NumberField Polynomial
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

theorem iterated_critical_resultant_size_le {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : Good G) {b n r : ℕ}
    (hn : n ≤ b) (hr : r ≤ b) {E : F[X][Y]} (hE : (scaledHeightSize F J).bivariatePolySize.size E ≤ b) :
    (scaledHeightSize F J).doubleCoverPoly.size (iteratedCriticalPolynomial r (padMonic r (derivativeResultant2 n E))) ≤ jump2^[2] G b ∧
      ∀ a, (scaledHeightSize F J).size (iteratedCriticalValues r (padMonic r (derivativeResultant2 n E)) a) ≤ jump2^[2] G b := by
  have hd : (scaledHeightSize F J).doubleCoverPoly.size (derivativeResultant2 n E) ≤ G^[9] b :=
    (scaledHeightSize F J).derivativeResultant_size_le hG (hG.of_le2 0 hn) hE
  have hm : (scaledHeightSize F J).doubleCoverPoly.size (padMonic r (derivativeResultant2 n E)) ≤ G^[9 + 8] b :=
    pad_monic_size_le hG (hG.of_le2 9 hr) hd
  have hH : Good (jump2^[1] G) := hG.jump_iterate_step_bounded 1
  have hm' : (scaledHeightSize F J).doubleCoverPoly.size (padMonic r (derivativeResultant2 n E)) ≤ (jump2^[1] G)^[1] b :=
    hG.le_jump_of_billion_iterates (by norm_num) hm
  have hr' : r ≤ (jump2^[1] G)^[1] b := hH.of_le2 1 hr
  obtain ⟨h₁, h₂⟩ := RingSize2.iteratedCritical_size_le_jump (scaledHeightSize F J) hG scaled_height_size_inv_natCast_le hr' hm'
  have hJumpLe : ∀ {x : ℕ}, x ≤ jump2 G ((jump2^[1] G)^[1] b) → x ≤ jump2^[2] G b := fun hx =>
    hG.le_next_jump_of_billion_iterates (k := 1) (n := 2) (by norm_num) (hG.le_succ_iterate_of_le_jump_level (k := 1) (l := 1) (i := 1) le_rfl hx)
  exact ⟨hJumpLe h₁, fun a => hJumpLe (h₂ a)⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
