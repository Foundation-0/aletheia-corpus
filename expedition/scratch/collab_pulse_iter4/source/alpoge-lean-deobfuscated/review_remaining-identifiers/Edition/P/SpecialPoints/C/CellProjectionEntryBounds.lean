/- Reading edition
Bounds entries of cell projection vectors attached to reduced points by an explicit
polynomial expression, then absorbs it into an Ackermann level to verify the cell bound
property at every scale.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds
import P.SpecialPoints.C.ConjugateEntryBound
import P.SpecialPoints.I.IteratedGrowthBoundConversions
import P.PureShimura.C.ConjugatedStructureConstantBound

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds
open Matrix PureShimura2 PureShimura2.L
open Siegel2 (intMatrixToReal2 LaurentPoly)

theorem cell_entry_bound {D : Datum2} {R : ℕ} (hR : ScaleAtLeast65536 R) (hn : D.n ≤ R) {U : RationalSubspace D.n} {y : Vec2 D.n ℝ} {N : ℕ} {v : SquareMatrix D.n ℤ}
    {P : IntGL D.n} (hP : CellAssignment R P) (hr : D.IntegralChangeOfBasis P (1 / R) y) (o : D.TorsionMatrixCompatibility U y) (d : D.IsCellProjection U N v) (i j : Fin D.n) :
    |(v i j : ℝ)| ≤ (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) := by
  obtain ⟨hy, χ, w⟩ := hr
  obtain ⟨b, rfl⟩ : ∃ b : Fin D.n → Vec2 D.n ℤ, v = (of b)ᵀ :=
    ⟨fun i => v *ᵥ Pi.single i 1, by ext k i; simp [mulVec_single_one]⟩
  have hb : ∀ i, (of b)ᵀ *ᵥ Pi.single i 1 = b i := fun i => by ext k; simp [mulVec_single_one]
  have hBasisMem : ∀ i, matrixCentralizer (b i) ∈ U := fun i => hb i ▸ (d.2 (Pi.single i 1)).1
  have hOrthogonal : ∀ i, ∀ x ∈ U, ((N : ℚ) • matrixCentralizer (Pi.single i 1) - matrixCentralizer (b i)) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0 := fun i =>
    hb i ▸ (d.2 (Pi.single i 1)).2
  set v : SquareMatrix D.n ℤ := (of b)ᵀ with hWitness
  have r1 : ∀ x, intMatrixToReal2 v *ᵥ x ∈ project2 U := fun x => by
    rw [show intMatrixToReal2 v *ᵥ x = ∑ i, x i • countable_algebraicClosure_rat (matrixCentralizer (b i)) by ext; simp [v, countable_algebraicClosure_rat, matrixCentralizer, intMatrixToReal2, mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (PrimeFiltrationFamily.mem_real_span_iff_rho_add_central (hBasisMem i))
  have r2 : ∀ x ∈ project2 U, (((N : ℝ) • 1 - intMatrixToReal2 v)ᵀ * killingMatrix2 D.L ℝ) *ᵥ x = 0 := fun x hx =>
    PrimeFiltrationFamily.map_real_span_mem (mulVecLin _) ⊥ (fun a ha => funext fun i => by
      have := PrimeFiltrationFamily.killing_pairing_rat_cast_real ((N : ℚ) • matrixCentralizer (Pi.single i 1) - matrixCentralizer (b i)) a
      rw [hOrthogonal i a ha, Rat.cast_zero] at this
      rw [mulVecLin_apply, ← mulVec_mulVec]
      refine Eq.trans (congrArg (· ⬝ᵥ _) (funext fun k => ?_)) this
      by_cases h : k = i <;> simp [v, countable_algebraicClosure_rat, matrixCentralizer, intMatrixToReal2, h]) hx
  have hKillingZero : ((N : ℝ) • 1 - intMatrixToReal2 v)ᵀ * D.twistedKillingForm y * intMatrixToReal2 v = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have := r2 _ (PrimeFiltrationFamily.involution_mulVec_mem_real_span o (r1 (Pi.single i 1)))
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc _ (killingMatrix2 D.L ℝ)] at this
    rw [zero_mulVec, show D.twistedKillingForm y = -(killingMatrix2 D.L ℝ * twistMatrix D.L y) from rfl, mul_neg, neg_mul, neg_mulVec, this, neg_zero]
  have hNPos : (0 : ℝ) < N := Nat.cast_pos.2 d.1
  have hTwistedKillingSymm : (D.twistedKillingForm y)ᵀ = D.twistedKillingForm y := (PrimeFiltrationFamily.twisted_killing_posDef hy).1
  have u := (PrimeFiltrationFamily.twisted_killing_posDef hy).det_pos.ne'
  rw [transpose_sub, transpose_smul, transpose_one, sub_mul, sub_mul, sub_eq_zero, smul_mul_assoc, one_mul,
    smul_mul_assoc] at hKillingZero
  have s : (intMatrixToReal2 v)ᵀ * D.twistedKillingForm y = D.twistedKillingForm y * intMatrixToReal2 v := smul_right_injective _ hNPos.ne' (by
    have := congrArg transpose hKillingZero
    simp only [transpose_smul, transpose_mul, hTwistedKillingSymm, transpose_transpose, ← mul_assoc] at this
    exact this.trans hKillingZero.symm)
  have q : intMatrixToReal2 v * intMatrixToReal2 v = (N : ℝ) • intMatrixToReal2 v := by
    rw [← nonsing_inv_mul_cancel_left _ (intMatrixToReal2 v * intMatrixToReal2 v) u.isUnit, ← mul_assoc (D.twistedKillingForm y), ← s, ← hKillingZero, mul_smul_comm,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  obtain ⟨k, hkFirst, hkSecond⟩ := PureShimura2.R.trace_idempotent_eq_nat_le_card (e := (N : ℝ)⁻¹ • intMatrixToReal2 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ hNPos.ne'])
  have B := conjugate_entry_bound_holds (Fin D.n) R hR (by simpa using hn) (D.twistedKillingForm y) (intMatrixToReal2 v) (intMatrixToReal2 P.1) (intMatrixToReal2 P⁻¹.1) (P⁻¹.1 * v * P.1) χ
    ((D.n + 1) * N ^ 2) (by rw [← PureShimura2.R.intCastMatrix_mul, P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    (by simp only [PureShimura2.R.intCastMatrix_mul]) w u s (by positivity) (by
      rw [trace_smul, inv_smul_eq_iff₀ hNPos.ne'] at hkSecond
      have : (k : ℝ) ≤ D.n := by exact_mod_cast hkFirst.trans_eq (Fintype.card_fin _)
      rw [q, trace_smul, hkSecond, smul_eq_mul, smul_eq_mul]; nlinarith [mul_pos hNPos hNPos])
  have e : v = P.1 * (P⁻¹.1 * v * P.1) * P⁻¹.1 := by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
  generalize P⁻¹.1 * v * P.1 = v' at B e
  have c : ∀ l k, |(P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| ≤ (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R := fun l k => by
    have p1 : |(P.1 i k : ℝ)| ≤ R := by exact_mod_cast (hP i k).1
    have p2 : |(P⁻¹.1 l j : ℝ)| ≤ R := by exact_mod_cast (hP l j).2
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul p1 (B k l) (abs_nonneg _) (Nat.cast_nonneg _)) p2 (abs_nonneg _) (by positivity)
  calc |(v i j : ℝ)| = |∑ l, ∑ k, (P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| := by
        rw [e]; simp only [mul_apply, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    _ ≤ ∑ l : Fin D.n, ∑ k : Fin D.n, (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => c l k))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem cell_bound_le_A_two {R n : ℕ} (hn : n ≤ R) : n ^ 2 * (R * (A 1 R * (n + 1)) * R) ≤ A 2 R := by
  have x0 : R < A 1 R := lt_ack_right 6 R
  generalize hx : A 1 R = x at x0
  have h2 : A 2 R = ack 6 x := by rw [← hx]; rfl
  rw [h2]
  have a1 : n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 6 := by
    have : n + 1 ≤ x := by omega
    calc n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 2 * (x * (x * x) * x) := by gcongr <;> omega
      _ = x ^ 6 := by ring
  have a2 : x ^ 6 ≤ 2 ^ (6 * x) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := x)).le 6
  have a3 : 6 * x ≤ 2 ^ (x + 5) := by
    have := Nat.lt_two_pow_self (n := x)
    have hPowSplit : 2 ^ (x + 5) = 2 ^ x * 32 := by rw [pow_add]; norm_num
    omega
  exact a1.trans (a2.trans ((Nat.pow_le_pow_right two_pos a3).trans (PureShimuraBounds2.N.hundred_le_lam x)))

theorem cellBound_of_ground {G : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound G) : ProjectionEntryBoundsAtPeriodPoints G := fun D R b hs l U y N v ⟨P, hP, hr⟩ o d i j => by
  have c := cell_entry_bound hs.1 hs.2.1.1 hP hr o d i j
  have k : D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) ≤ b :=
    (cell_bound_le_A_two hs.2.1.1).trans ((K.aLeM g (n := 1) (by omega) R).trans l)
  have k' : (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) ≤ b * N ^ 2 := by
    have : ((D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) : ℕ) : ℝ) ≤ b := by exact_mod_cast k
    push_cast at this
    nlinarith [sq_nonneg (N : ℝ)]
  exact_mod_cast c.trans k'

theorem cellBound_scale {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : ProjectionEntryBoundsAtPeriodPoints (hxPolar F) := cellBound_of_ground (PureShimuraBounds2.N.ground_iterate99 g)

end PureShimuraBounds2.ValuationMatrixBounds
