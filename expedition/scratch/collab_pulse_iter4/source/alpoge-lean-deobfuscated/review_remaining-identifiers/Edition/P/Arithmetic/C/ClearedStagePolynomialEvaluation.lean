/- Reading edition
Combines coordinate evaluation identities, denominator cancellation, and exponent
estimates to recover stage entries and coefficients by dividing cleared polynomial
evaluations by their common denominator.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2

namespace ClearedEvaluationBound

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem eval_genericCoord (c : γ → F) (z : SystemData2 s r φ F) (l : Fin s ⊕ Fin r) :
    evaluationHom2 c (tailCoords z) (coord2 (γ := γ) (φ := φ) l) = z.x l := by
  simp [coord2, evaluationHom2, tailCoords]

theorem eval_unitCoord (c : γ → F) (z : SystemData2 s r φ F) (a : Bool) :
    evaluationHom2 c (tailCoords z) (unitFactorVariable (γ := γ) (φ := φ) (s := s) (r := r) a) = z.u a := by
  simp [unitFactorVariable, evaluationHom2, tailCoords]

theorem eval_sizeCoord (c : γ → F) (z : SystemData2 s r φ F) (hWitness : z.v false = 1) (a : Bool) :
    evaluationHom2 c (tailCoords z) (size (γ := γ) (φ := φ) (s := s) (r := r) a) = z.v a := by
  cases a <;> simp [size, evaluationHom2, tailCoords, hWitness]

theorem eval_localPart (c : γ → F) (z : SystemData2 s r φ F) (j : Fin (s + 1)) (f : φ)
    (hb : ∀ q, q.2 < q.1 → z.b j f q = 0) (q : Fin (s + r) × Fin (s + r)) :
    evaluationHom2 c (tailCoords z) (triangular (γ := γ) j f q) = z.b j f q := by
  by_cases h : q.1 ≤ q.2
  · simp [triangular, evaluationHom2, tailCoords, h]
  · simp [triangular, h, hb q (lt_of_not_ge h)]

theorem eval_shapeCoord (c : γ → F) (z : SystemData2 s r φ F) (P : Wiring s r φ) (j : Fin (s + 1)) (f : φ)
    (hy : (P.shape f).kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) (i : Fin (s + r)) :
    evaluationHom2 c (tailCoords z) (kindOneTerm (γ := γ) P j f i) = z.y j f (none, i) := by
  by_cases h : (P.shape f).kind = 1
  · simp [kindOneTerm, evaluationHom2, tailCoords, h]
  · simp [kindOneTerm, h, hy h i]

theorem prod_pow_indicator [Fintype φ] [DecidableEq φ] (U : FactorIndex s r φ → F) (i : FactorIndex s r φ) (n : ℕ) :
    ∏ i', U i' ^ of_single i n i' = U i ^ n := by
  simp [of_single, pow_ite]

theorem indicatorExponent_le [DecidableEq φ] (i i' : FactorIndex s r φ) (n : ℕ) : of_single i n i' ≤ n := by
  unfold of_single; split <;> omega

theorem eval_cleared_div_eq [Fintype φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : SectionInputIndex s r φ → F) (k : FactorIndex s r φ → ℕ) (a : Poly 𝓛.γ s r φ)
    (hk : ∀ i, k i ≤ weight13 g) (hδ : evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) ≠ 0) :
    evaluationHom2 c x (scaledPoly P 𝓛 g k a) / evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) =
      evaluationHom2 c x a / ∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^ k i := by
  have hsplit : evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) =
      (∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^ (weight13 g - k i)) *
        ∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^ k i := by
    rw [exists_shift_large_norm_denominator, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← pow_add, Nat.sub_add_cancel (hk i)]
  rw [hsplit] at hδ ⊢
  rw [scaledPoly, map_mul, map_prod, mul_comm (evaluationHom2 c x a)]
  simp only [map_pow]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hδ)

theorem eval_cleared_zero_div_eq [Fintype φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : SectionInputIndex s r φ → F) (a : Poly 𝓛.γ s r φ)
    (hδ : evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) ≠ 0) :
    evaluationHom2 c x (scaledPoly P 𝓛 g 0 a) / evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) = evaluationHom2 c x a := by
  rw [eval_cleared_div_eq P 𝓛 g c x 0 a (fun _ => Nat.zero_le _) hδ]
  simp

theorem sum_natAbs_exponents_le (κ : RectangleRepresentation (Fin s ⊕ Fin r)) (W g : ℕ) (hκ : κ.IsAdmissible12 W) (hW : W ≤ g)
    (hsr : s + r ≤ g) : ∑ l, (κ.e l).natAbs ≤ g * g := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => hκ.1 l
    _ = (s + r) * W := by simp
    _ ≤ g * g := Nat.mul_le_mul hsr hW

theorem kappaWeight_le (κ : RectangleRepresentation (Fin s ⊕ Fin r)) (D W g : ℕ) (hκ : κ.IsAdmissible12 W) (hD : D ≤ g)
    (hW : W ≤ g) (hsr : s + r ≤ g) : κ.kindExponent D W ≤ 3 * (g * g) + 2 * g + 1 := by
  have hS := sum_natAbs_exponents_le κ W g hκ hW hsr
  unfold RectangleRepresentation.kindExponent
  generalize ∑ l, (κ.e l).natAbs = S at hS ⊢
  generalize κ.kind = k
  fin_cases k <;> simp <;> omega

end ClearedEvaluationBound

open ClearedEvaluationBound in
theorem cleared_evaluation_bound : ClearedEvaluationBound := by
  intro _ hGroundFamily hInvSize hIndep s r D W T θ e t g φ _ _ P 𝓛 hLevelSet F _ c z hMemAll hU hJac
  have hδ := hIndep hGroundFamily hInvSize s r D W T θ e t g φ P 𝓛 hLevelSet F c z hU hJac
  dsimp only
  intro j f
  obtain ⟨⟨-, -, -, hPointwise, hShapeCond, -⟩, -, hsum⟩ := hLevelSet
  obtain ⟨hWitness, hMemF⟩ := hMemAll
  obtain ⟨hloc, hLocCond, hj⟩ := hMemF f
  have hu : ∀ a, z.u a ≠ 0 := fun a => (hU.2.1 a).1
  have hW : ∀ l, ((P.shape f).e l).natAbs ≤ g := fun l => ((hPointwise f).1 l).trans (by omega)
  have hPolyBound : 3 * (g * g) + 3 * g + 1 ≤ weight13 g := by unfold weight13; nlinarith
  have hfr := fun k a hk => eval_cleared_div_eq P 𝓛 g c (tailCoords z) k a hk hδ
  have hDeltaEval := fun a => eval_cleared_zero_div_eq P 𝓛 g c (tailCoords z) a hδ
  have hEvalU : ∀ a, evaluationHom2 c (tailCoords z) (stageFactorPoly P 𝓛 (unitFactorIndex a)) = z.u a := fun a => eval_unitCoord c z a
  have hEvalX : ∀ l, evaluationHom2 c (tailCoords z) (stageFactorPoly P 𝓛 (coordFactorIndex l)) = z.x l := fun l => eval_genericCoord c z l
  have hEvalV : evaluationHom2 c (tailCoords z) (stageFactorPoly P 𝓛 sizeFactorIndex) = z.v true := eval_sizeCoord c z hWitness true
  refine ⟨fun o => ?_, fun l => ?_, fun i => ?_, fun o => ?_, fun o => ?_⟩
  · cases o with
    | none =>
      show evaluationHom2 c (tailCoords z) (scaledPoly P 𝓛 g 0 (unitFactorVariable (P.shape f).real)) / evaluationHom2 c (tailCoords z) (exists_shift_large_norm_denominator P 𝓛 g) = z.u (P.shape f).real
      rw [hDeltaEval, eval_unitCoord]
    | some l =>
      show evaluationHom2 c (tailCoords z) (scaledPoly P 𝓛 g (of_single (unitFactorIndex (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat)
        (shiftedCoordPoly P 𝓛 f l)) / evaluationHom2 c (tailCoords z) (exists_shift_large_norm_denominator P 𝓛 g) = z.u' f l
      have hk : ∀ i : FactorIndex s r φ, of_single (unitFactorIndex (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat i ≤ weight13 g :=
        fun i => (indicatorExponent_le _ _ _).trans (by have := hW l; omega)
      rw [hfr _ _ hk, prod_pow_indicator, hEvalU, shiftedCoordPoly, map_mul, map_pow, eval_genericCoord, eval_unitCoord,
        (hloc l).1, mul_div_cancel_left₀ _ (pow_ne_zero _ (hu _))]
  · show evaluationHom2 c (tailCoords z) (scaledPoly P 𝓛 g (of_single (coordFactorIndex (φ := φ) l) 1 + of_single (unitFactorIndex (φ := φ) (P.shape f).real)
      (-(P.shape f).e l).toNat) (inverseUnitPoly P 𝓛 f l)) / evaluationHom2 c (tailCoords z) (exists_shift_large_norm_denominator P 𝓛 g) = z.t f l
    have hk : ∀ i : FactorIndex s r φ, ((of_single (coordFactorIndex l) 1 + of_single (unitFactorIndex (P.shape f).real)
        (-(P.shape f).e l).toNat : FactorIndex s r φ → ℕ)) i ≤ weight13 g := fun i => by
      have h1 := indicatorExponent_le (coordFactorIndex l) i 1
      have h2 := indicatorExponent_le (unitFactorIndex (φ := φ) (P.shape f).real) i (-(P.shape f).e l).toNat
      have := hW l
      simp only [Pi.add_apply]
      omega
    rw [hfr _ _ hk]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_indicator, hEvalU, hEvalX,
      inverseUnitPoly, map_mul, map_pow, eval_unitCoord, pow_one]
    rw [div_eq_iff (mul_ne_zero (hU.1 l) (pow_ne_zero _ (hu _)))]
    linear_combination (-z.t f l) * (hloc l).1 - z.u (P.shape f).real ^ ((P.shape f).e l).toNat * (hloc l).2
  · show evaluationHom2 c (tailCoords z) (scaledPoly P 𝓛 g 0 (kindOneTerm P j f i)) / evaluationHom2 c (tailCoords z) (exists_shift_large_norm_denominator P 𝓛 g) = z.y j f (none, i)
    rw [hDeltaEval, eval_shapeCoord c z P j f (hj j).1 i]
  · cases o with
    | none =>
      show evaluationHom2 c (tailCoords z) (scaledPoly P 𝓛 g 0 (size (P.shape f).real)) / evaluationHom2 c (tailCoords z) (exists_shift_large_norm_denominator P 𝓛 g) = z.v (P.shape f).real
      rw [hDeltaEval, eval_sizeCoord c z hWitness]
    | some q =>
      show evaluationHom2 c (tailCoords z) (scaledPoly P 𝓛 g 0 (triangular j f q)) / evaluationHom2 c (tailCoords z) (exists_shift_large_norm_denominator P 𝓛 g) = z.b j f q
      rw [hDeltaEval, eval_localPart c z j f (hj j).2.1]
  · cases o with
    | none =>
      show evaluationHom2 c (tailCoords z) (scaledPoly P 𝓛 g 0 (leadingCoordPowerPoly P 𝓛 e t f)) / evaluationHom2 c (tailCoords z) (exists_shift_large_norm_denominator P 𝓛 g) = z.β none f
      rw [hDeltaEval, leadingCoordPowerPoly, map_pow, eval_genericCoord, hLocCond]
    | some j' =>
      show evaluationHom2 c (tailCoords z) (scaledPoly P 𝓛 g (stageExponents P D W j' f) (stageProductPoly P 𝓛 D T j' f)) / evaluationHom2 c (tailCoords z) (exists_shift_large_norm_denominator P 𝓛 g) =
        z.β (some j') f
      obtain ⟨-, hb', -, hjLast⟩ := hj j'
      have hShapeBound := kappaWeight_le (P.shape f) D W g (hPointwise f) (by omega) (by omega) (by omega)
      have hG := (hShapeCond j').1
      have hk : ∀ i, stageExponents P D W j' f i ≤ weight13 g := fun i => by
        have h1 := indicatorExponent_le (unitFactorIndex (φ := φ) (P.shape f).real) i ((P.shape f).kindExponent D W)
        have h2 : (if (P.shape f).real then of_single sizeFactorIndex (P.G j') else 0) i ≤ P.G j' := by
          split
          · exact indicatorExponent_le _ _ _
          · exact Nat.zero_le _
        simp only [stageExponents, Pi.add_apply]
        omega
      have hProdEval : ∏ i, evaluationHom2 c (tailCoords z) (stageFactorPoly P 𝓛 i) ^ stageExponents P D W j' f i =
          z.u (P.shape f).real ^ (P.shape f).kindExponent D W * z.v (P.shape f).real ^ P.G j' := by
        unfold stageExponents
        cases hr : (P.shape f).real
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, prod_pow_indicator, hEvalU, hWitness, one_pow,
            mul_one]
        · simp only [↓reduceIte, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_indicator, hEvalU,
            hEvalV]
      have hnum : evaluationHom2 c (tailCoords z) (stageProductPoly P 𝓛 D T j' f) = (∏ l, z.x l) ^ D *
          (∏ i : Fin (s + r) with j'.val ≤ i.val, z.b j' f (i, i)) ^ (T - 2 * P.y j' - 1) := by
        rw [stageProductPoly, map_mul, map_pow, map_pow, map_prod, map_prod]
        simp only [eval_genericCoord, eval_localPart c z j' f hb']
      rw [hfr _ _ hk, hProdEval, hnum, ← hjLast, mul_assoc,
        mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (hU.2.1 _).2))]

end ArithmeticCore.FixedDegree2
