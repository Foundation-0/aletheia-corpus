/- Reading edition
Shows that quadratic approximations for z and x together with derivative bounds produce a
constant γ approximating p by a combination of x and z within m divided by the norm.
-/

import P.Arithmetic.G.GradedConstantFactorExtraction

noncomputable section
namespace ArithmeticCore.GaussNorm.CurveData
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "A" => nuUnitBall K t
local notation "T" => tInUnitBall K t

theorem exists_p_approximation (C : CurveData K t) {ev tCoeff xCoeff hKKNonneg : A} (hEvCancels : IsConstant ev) (hJCancel : IsConstant tCoeff) (hKCancel : IsConstant xCoeff) (hZCoeffCancels : IsConstant hKKNonneg) {m : ℝ}
    (v0 : ev ≠ 0) (hj : unitBallNu tCoeff ≤ unitBallNu ev) (hm : 0 ≤ m)
    (hA : unitBallNu ((C.z - 1) ^ 2 + tCoeff * (C.z - 1) - (ev * (1 + T)) ^ 2) < unitBallNu ev ^ 2)
    (hB : unitBallNu ((C.x - T) ^ 2 + tCoeff * (C.x - T) * T - (ev * (1 + T)) ^ 2) < unitBallNu ev ^ 2)
    (h12 : unitBallNu (T * C.x' - C.x * C.t' - xCoeff * C.x * T) ≤ m)
    (hZApprox : unitBallNu (C.z' - hKKNonneg * C.z) ≤ m) :
    ∃ γ, IsConstant γ ∧ unitBallNu (C.p - (γ + xCoeff - hKKNonneg) * C.x * C.z) ≤ m / unitBallNu ev := by
  have vp : 0 < unitBallNu ev := size_pos_of_ne_zero v0
  have hT : ∀ (R : ReductionSystem K t) v, R.ρ v T ≠ 0 := fun R v e => R.rootAvoids v (by rw [e]; exact (R.G v).C.zero_mem)
  have hScaledEvSqSizeLe : unitBallNu ((ev * (1 + T)) ^ 2) ≤ unitBallNu ev ^ 2 := by
    rw [size_pow]; exact pow_le_pow_left₀ (val_nonneg2 _) (size_mul_le_left _ _) 2
  have xRenaming := C.xRenaming
  have zRenaming := C.zRenaming
  have hZSubOneBound : HasLevel 1 (C.z - 1) := by gg
  have gs' : HasLevel 1 (C.x - T) := by gg
  obtain ⟨S, hSSpec, -, hSBound⟩ := hEvCancels.exists_factor_of_le (norm_le_of_quadratic_approx hj hScaledEvSqSizeLe hA (val_nonneg2 _))
  obtain ⟨S', hSPrimeSpec, -, hSPrimeBound3⟩ := hEvCancels.exists_factor_of_le (norm_le_of_quadratic_approx (f := C.x - T) (c := tCoeff * T) (w := (ev * (1 + T)) ^ 2)
    ((size_mul_le_left _ _).trans hj) hScaledEvSqSizeLe ((congrArg unitBallNu (by ring)).trans_lt hB) (val_nonneg2 _))
  obtain ⟨J, hJSpec, hQuotientBound4, -⟩ := hEvCancels.exists_factor_of_le hj
  have hQuotientBound4 := hQuotientBound4 hJCancel
  have hSApprox := hSBound 1 hZSubOneBound
  have hSPrimeApprox := hSPrimeBound3 1 gs'
  have c1 : unitBallNu (S ^ 2 + J * S - (1 + T) ^ 2) < 1 := (hEvCancels.pow 2).hSteps (by
    rw [size_pow]; refine (congrArg unitBallNu ?_).trans_lt hA; rw [hSSpec, hJSpec]; ring)
  have c2 : unitBallNu (S' ^ 2 + J * S' * T - (1 + T) ^ 2) < 1 := (hEvCancels.pow 2).hSteps (by
    rw [size_pow]; refine (congrArg unitBallNu ?_).trans_lt hB; rw [hSPrimeSpec, hJSpec]; ring)
  have gt' := C.gt'
  obtain ⟨γ, hGammaSpec, -, hGammaReduction⟩ := C.exists_single_reduction_coeff (k := 2) (f := T) (g := C.t') (HasLevel.mono HasLevel.encoding_of_combined_input (by norm_num)) hT gt'
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C.t' - γ * T := ⟨_, rfl⟩
  have hQBound : HasLevel 2 Q := by rw [hQ]; gg
  have hXResidualIdentity : T * (C.x' - (γ + xCoeff) * C.x - Q) = (C.x - T) * Q + (T * C.x' - C.x * C.t' - xCoeff * C.x * T) := by
    linear_combination (-C.x) * hQ
  have hZResidualIdentity : (C.z * C.t' - T * C.z') - (γ - hKKNonneg) * T * C.z - Q = (C.z - 1) * Q - T * (C.z' - hKKNonneg * C.z) := by
    linear_combination (-C.z) * hQ
  have hN : unitBallNu Q * unitBallNu ev ≤ m := by
    by_contra hN
    push_neg at hN
    obtain ⟨c0, hCoeffSpec, hcSize⟩ := exists_constant_same_size Q
    have hQSizePos : 0 < unitBallNu Q := by nlinarith [val_nonneg2 Q]
    have hCoeffNeZero : c0 ≠ 0 := ne_zero_of_size_pos (by rw [hcSize]; exact hQSizePos)
    obtain ⟨q, hqSpec, -, hqBound⟩ := hCoeffSpec.exists_factor_of_le hcSize.ge
    have hqBoundAtTwo := hqBound 2 hQBound
    have hqSizeOne : unitBallNu q = 1 := by
      have h := hCoeffSpec.size_mul3 q
      rw [← hqSpec, hcSize] at h
      exact mul_left_cancel₀ hQSizePos.ne' (h.symm.trans (mul_one _).symm)
    have hCoeffEvSpec : IsConstant (c0 * ev) := hCoeffSpec.mul hEvCancels
    have hCoeffEvSizeEq : unitBallNu (c0 * ev) = unitBallNu Q * unitBallNu ev := by rw [hCoeffSpec.size_mul3, hcSize]
    have hMLtCoeffEvSize : m < unitBallNu (c0 * ev) := by rw [hCoeffEvSizeEq]; exact hN
    have hPair23Estimate := C.hPair23Estimate
    have hZResidualBound : HasLevel 2 ((C.z * C.t' - T * C.z') - (γ - hKKNonneg) * T * C.z - Q) := by gg
    have hResidualBound : unitBallNu ((C.z * C.t' - T * C.z') - (γ - hKKNonneg) * T * C.z - Q) ≤ unitBallNu (c0 * ev) := by
      rw [hZResidualIdentity, hSSpec, hqSpec]
      exact size_sub_le2 ((congrArg unitBallNu (by ring : ev * S * (c0 * q) = (c0 * ev) * (S * q))).trans_le (size_mul_le_left _ _))
        ((size_mul_le_right _ _).trans (hZApprox.trans hMLtCoeffEvSize.le))
    obtain ⟨e', ee', -, ge'⟩ := hCoeffEvSpec.exists_factor_of_le hResidualBound
    have hePrimeBound2 := ge' 2 hZResidualBound
    have r1 : unitBallNu (e' - S * q) < 1 := hCoeffEvSpec.hSteps ((congrArg unitBallNu (show (c0 * ev) * (e' - S * q) =
        -(T * (C.z' - hKKNonneg * C.z)) by linear_combination hZResidualIdentity - ee' + Q * hSSpec + ev * S * hqSpec)).trans_lt
      (by rw [val_neg4]; exact ((size_mul_le_right _ _).trans hZApprox).trans_lt hMLtCoeffEvSize))
    have gxPrime := C.gxPrime
    have hXResidualBound : HasLevel 2 (C.x' - (γ + xCoeff) * C.x - Q) := by gg
    have hXResidualSizeLeCoeffEv : unitBallNu (C.x' - (γ + xCoeff) * C.x - Q) ≤ unitBallNu (c0 * ev) := by
      rw [← C.nu_mul_eq_of_residues_ne_zero hT, hXResidualIdentity, hSPrimeSpec, hqSpec]
      exact val_add_le2 ((congrArg unitBallNu (by ring : ev * S' * (c0 * q) = (c0 * ev) * (S' * q))).trans_le (size_mul_le_left _ _))
        (h12.trans hMLtCoeffEvSize.le)
    obtain ⟨e, heSpec, -, ge⟩ := hCoeffEvSpec.exists_factor_of_le hXResidualSizeLeCoeffEv
    have heBound6 := ge 2 hXResidualBound
    have r2 : unitBallNu (T * e - S' * q) < 1 := hCoeffEvSpec.hSteps ((congrArg unitBallNu (show (c0 * ev) * (T * e - S' * q) =
        T * C.x' - C.x * C.t' - xCoeff * C.x * T by linear_combination (-T) * heSpec + hXResidualIdentity + Q * hSPrimeSpec + ev * S' * hqSpec)).trans_lt
      (h12.trans_lt hMLtCoeffEvSize))
    obtain ⟨w, hw⟩ : ∃ w, w = e * (S' + J * T) + e' * (S + J) := ⟨_, rfl⟩
    have hwBound : HasLevel 3 w := by rw [hw]; gg
    obtain ⟨R, ⟨o, hTGrowth, hq, hWGrowth, he, hGrowthE, hS, hS'⟩⟩ := C.red [(2, q), (3, w), (2, e), (2, e'), (1, S), (1, S')]
      ⟨hqBoundAtTwo, hwBound, heBound6, hePrimeBound2, hSApprox, hSPrimeApprox⟩
    have hq : R.Good 2 fun x => R.ρ x q := hq
    have hWGrowth : R.Good 3 fun x => R.ρ x w := hWGrowth
    have he : R.Good 2 fun x => R.ρ x e := he
    have hGrowthE : R.Good 2 fun x => R.ρ x e' := hGrowthE
    have hS : R.Good 1 fun x => R.ρ x S := hS
    have hS' : R.Good 1 fun x => R.ρ x S' := hS'
    have key : ∀ x, ∃ c ∈ (R.G x).C, R.ρ x q = c * R.T x ∧ R.ρ x e = c * R.ρ x S' := fun x => by
      have a1 := R.z r1 x
      have a2 := R.z r2 x
      have a3 := R.z c1 x
      have hMulLeftLe := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2 a3 hMulLeftLe
      exact CharTwoValuedField.exists_const_factor_of_relations (R.rootAvoids x) (ReductionSystem.constant_mem hQuotientBound4 x) (hS.1 x) (hS'.1 x) (hq.1 x) (he.1 x) (hGrowthE.1 x)
        (sub_eq_zero.1 a1) (sub_eq_zero.1 a2) (sub_eq_zero.1 a3) (sub_eq_zero.1 hMulLeftLe)
    choose κ hCKappa hκ using key
    have hwx : ∀ x, R.ρ x w = κ x * (1 + R.T x) ^ 3 := fun x => by
      have a1 := R.z r1 x
      have a3 := R.z c1 x
      have hMulLeftLe := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a3 hMulLeftLe
      rw [hw]
      simp only [map_add, map_mul]
      linear_combination (R.ρ x S' + R.ρ x J * R.T x) * (hκ x).2 + (R.ρ x S + R.ρ x J) * a1 +
        R.ρ x S * (R.ρ x S + R.ρ x J) * (hκ x).1 + κ x * hMulLeftLe + κ x * R.T x * a3
    obtain ⟨g, cg, hg⟩ := ReductionSystem.exists_const_of_shifted_square_growth (j := 2) (k := 3) (y := fun x => R.T x) o hTGrowth hCKappa 0 0
      (ReductionSystem.Good.up o hTGrowth (by norm_num))
      (fun x d h => by
        refine le_antisymm ?_ ?_
        · have := ((R.G x).v d).map_sub (1 + R.T x) 1
          rw [add_sub_cancel_left, map_one] at this
          exact this.trans (max_le h.le le_rfl)
        · have := ((R.G x).v d).map_sub (1 + R.T x) (R.T x)
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 h))
      (hq.congr fun x => by rw [(hκ x).1]; ring)
      (hWGrowth.congr fun x => by rw [hwx x]; ring)
    have hQSubGTSizeLtOne : unitBallNu (q - g * T) < 1 := (R.ker _).2 fun x => by
      rw [map_sub, map_mul, (hκ x).1, ← hg x]; exact sub_self _
    exact (hGammaReduction c0 q g hCoeffSpec hCoeffNeZero (by rw [← hQ, hqSpec]) cg hQSubGTSizeLtOne).ne hqSizeOne
  have mm : m ≤ m / unitBallNu ev := by rw [le_div_iff₀ vp]; nlinarith [size_le_one ev]
  have hQb : unitBallNu Q ≤ m / unitBallNu ev := by rw [le_div_iff₀ vp]; exact hN
  have hXResidualSizeLeRatio : unitBallNu (C.x' - (γ + xCoeff) * C.x - Q) ≤ m / unitBallNu ev := by
    rw [← C.nu_mul_eq_of_residues_ne_zero hT, hXResidualIdentity, hSPrimeSpec]
    refine val_add_le2 ?_ (h12.trans mm)
    calc unitBallNu (ev * S' * Q) ≤ unitBallNu ev * unitBallNu Q := (size_mul3 _ _).trans (mul_le_mul_of_nonneg_right (size_mul_le_left _ _) (val_nonneg2 _))
      _ ≤ m := by rw [mul_comm]; exact hN
      _ ≤ m / unitBallNu ev := mm
  refine ⟨γ, hGammaSpec, ?_⟩
  have hPResidualIdentity : C.p - (γ + xCoeff - hKKNonneg) * C.x * C.z =
      C.z * (Q + (C.x' - (γ + xCoeff) * C.x - Q)) - C.x * (C.z' - hKKNonneg * C.z) := by
    rw [C.hp]; ring
  rw [hPResidualIdentity]
  exact size_sub_le2 ((size_mul_le_right _ _).trans (val_add_le2 hQb hXResidualSizeLeRatio)) ((size_mul_le_right _ _).trans (hZApprox.trans mm))

end ArithmeticCore.GaussNorm.CurveData
