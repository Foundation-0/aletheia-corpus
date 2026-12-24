/- Reading edition
Defines bounded block coordinates for rational idempotents relative to a form ψ and proves
that sections with bounded denominators and Gram entries yield polynomially bounded
coordinate data.
-/

import P.PureShimura.R.RationalMatrixDenominatorBounds
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.SymplecticModel
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {T T' B d : ℕ} {a π ψ e e' : Matrix n n ℚ} {Q j : Matrix n n ℝ}
theorem trace_mul_projections_le {p p' : Matrix n n ℝ} (h : isChartPlace Q) (s : IsIntertwining Q p p) (s' : IsIntertwining Q p' p') (i : p * p = p) (i' : p' * p' = p') :
    (p * p').trace ≤ Fintype.card n ∧ ((1 - p + p') * (1 - p + p')).trace ≤ 4 * Fintype.card n := by
  have a := (h.weightedProductSum (IsIntertwining.one2.sub2 s)).1
  have b := (h.weightedProductSum (IsIntertwining.one2.sub2 s')).1
  have c := (h.weightedProductSum (s.sub2 s')).1
  have d := (h.weightedProductSum ((IsIntertwining.one2.sub2 s).sub2 s')).1
  have f := (h.weightedProductSum s).1
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, i, i', trace_sub, trace_add, trace_one, trace_mul_comm p' p] at *
  constructor <;> linarith
structure IsAdStable (ψ a : Matrix n n ℚ) (Q j : Matrix n n ℝ) (B : ℕ) (e : Matrix n n ℚ) : Prop where
  i : e * e = e
  s : IsIntertwining ψ e e
  c : a * e = e * a
  d : Db B e
  transpose_conj_eq : j * R e = R e * j
  j_sq_mul : j ^ 2 * R e = -R e
  q_mul_eq : Q * R e = R ψ * j * R e
theorem IsAdStable.selfAdjoint_cast (x : IsAdStable ψ a Q j B e) (h : isChartPlace Q) (k : ψᵀ = -ψ) (s : IsIntertwining (R ψ) j (-j)) : IsIntertwining Q (R e) (R e) := by
  have := congrArg transpose x.q_mul_eq
  rw [transpose_mul, h.1, transpose_mul, transpose_mul, ← ratReal_transpose (A := ψ), k, ratReal_neg, mul_neg, s, mul_neg (R ψ), neg_neg, ← mul_assoc, x.s.R,
    mul_assoc, ← x.transpose_conj_eq, ← mul_assoc, ← x.q_mul_eq] at this
  exact this
theorem prob (h : isChartPlace Q) (k : ψᵀ = -ψ) (u : IsUnit ψ) (s : IsIntertwining (R ψ) j (-j)) (x : IsAdStable ψ a Q j B e) (x' : IsAdStable ψ a Q j B e') (T1 : 1 ≤ T)
    (l : 4 * Fintype.card n ≤ T) (l' : B * B ≤ T) : ∃ π s, IsAdStable ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π ∧ e * π = π ∧ π * e = π ∧ e' * π = 0 ∧
      π * e' = 0 ∧ s * (e' * e) = e - π ∧ e * e' * s = e - π ∧ π.rank + (e' * e).rank = e.rank ∧ π.rank + (e * e').rank = e.rank := by
  obtain ⟨q, q0, hQSpec, d⟩ := ((one_dominated.add x.d.neg2).add x'.d).exists_scaled_integral2
  rw [← sub_eq_add_neg] at d
  have i : R e * R e = R e := cast_mul4.symm.trans (congrArg R x.i)
  have i' : R e' * R e' = R e' := cast_mul4.symm.trans (congrArg R x'.i)
  have t := x.selfAdjoint_cast h k s
  have t' := x'.selfAdjoint_cast h k s
  obtain ⟨p, p1, p2⟩ := exists_polynomial_pseudoinverse (T := T ^ 2) h (by simpa using ((IsIntertwining.one2.sub2 t).add t').smul (q : ℝ)) d (one_le_pow₀ T1) (by
    have a : (q : ℝ) ≤ T := by exact_mod_cast hQSpec.trans (by rwa [one_mul])
    have b : (4 * Fintype.card n : ℝ) ≤ T * T := by exact_mod_cast l.trans (Nat.le_mul_self T)
    simp only [ratReal_smul, ratReal_add, ratReal_sub, cast_one5, smul_mul_smul_comm, trace_smul, smul_eq_mul, Rat.cast_natCast]
    calc _ ≤ (q * q : ℝ) * (T * T) := by gcongr; exact (trace_mul_projections_le h t t' i i').2.trans b
      _ ≤ T * T * (T * T) := by gcongr
      _ = _ := by push_cast; ring)
  have H1 := ((IsIntertwining.one2.sub2 x.s).add x'.s).smul (q : ℚ)
  have H2 : Commute a ((q : ℚ) • (1 - e + e')) := (((Commute.one_right a).sub_right x.c).add_right x'.c).smul_right _
  have hCommuteScaledSum : Commute j (R ((q : ℚ) • (1 - e + e'))) := by
    simpa using (((Commute.one_right j).sub_right x.transpose_conj_eq).add_right x'.transpose_conj_eq).smul_right (q : ℝ)
  have hScaledSumMulE : (q : ℚ) • (1 - e + e') * e = (q : ℚ) • (e' * e) := by simp [add_mul, sub_mul, x.i]
  have hEMulScaledSum : e * (q : ℚ) • (1 - e + e') = (q : ℚ) • (e * e') := by simp [mul_add, mul_sub, x.i]
  have z : (1 - R e + R e') * R (1 - aeval ((q : ℚ) • (1 - e + e')) p * (q : ℚ) • (1 - e + e')) = 0 := by
    rw [smul_mul_assoc, smul_eq_zero_iff_right (by positivity)] at p1
    simpa only [ratReal_add, ratReal_sub, cast_one5, cast_zero6, cast_mul4] using congrArg R p1
  generalize (q : ℚ) • (1 - e + e') = H at *
  have c : aeval H p * H = H * aeval H p := aeval_mul_eq_mul_aeval rfl p
  have c2 : Commute a (aeval H p) := (aeval_mul_eq_mul_aeval H2.symm p).symm
  have hCommuteAeval : Commute j (R (aeval H p)) := by rw [ratReal_aeval]; exact (aeval_mul_eq_mul_aeval hCommuteScaledSum.symm _).symm
  have s1 := IsIntertwining.one2.sub2 ((H1.right_base_of_compatible_forms p).mul H1)
  rw [← c] at s1
  have hCommuteOneSubProd := (Commute.one_right a).sub_right (c2.mul_right H2)
  have hCommuteOneSubAevalMul : Commute j (R (1 - aeval H p * H)) := by simpa using (Commute.one_right j).sub_right (hCommuteAeval.mul_right hCommuteScaledSum)
  have f1 : (q : ℚ) • aeval H p * (e' * e) = e - (1 - aeval H p * H) * e := by simp [sub_mul, mul_assoc, hScaledSumMulE]
  have f2 : e * e' * (q : ℚ) • aeval H p = e - e * (1 - aeval H p * H) := by simp [mul_sub, c, ← mul_assoc, hEMulScaledSum]
  have ii : (1 - aeval H p * H) * (1 - aeval H p * H) = 1 - aeval H p * H := by rw [sub_mul, mul_assoc, p1]; simp
  generalize 1 - aeval H p * H = π, (q : ℚ) • aeval H p = σ at *
  have i0 : (1 - R e) * (1 - R e) = 1 - R e := by simp [mul_sub, sub_mul, i]
  have e1 : e * π = π := ratReal_injective (Eq.symm (by simpa [sub_mul, sub_eq_zero] using h.eq_zero_of_zsmul_eq_zero (IsIntertwining.one2.sub2 t) t' i0 i' z))
  have e2 : e' * π = 0 := ratReal_injective (by simpa using h.eq_zero_of_zsmul_eq_zero t' (IsIntertwining.one2.sub2 t) i' i0 (add_comm _ (R e') ▸ z))
  have hPiMulE : π * e = π := u.mul_left_cancel ((Eq.symm (x.s.mul s1)).trans (e1.symm ▸ s1))
  have hPiMulEPrime : π * e' = 0 := u.mul_left_cancel ((Eq.symm (x'.s.mul s1)).trans (by simp [e2]))
  have r1 : R e * R π = R π := cast_mul4.symm.trans (congrArg R e1)
  rw [hPiMulE] at f1
  rw [e1] at f2
  have r : π.rank + (e - π).rank = e.rank := by
    have := trace_eq_rank_of_idempotent (π := e - π) (by simp [mul_sub, sub_mul, x.i, e1, hPiMulE, ii])
    rw [trace_sub, trace_eq_rank_of_idempotent ii, trace_eq_rank_of_idempotent x.i, sub_eq_iff_eq_add'] at this
    exact_mod_cast this.symm
  refine ⟨π, σ, ⟨ii, s1, hCommuteOneSubProd, p2, hCommuteOneSubAevalMul, by rw [← r1, ← mul_assoc, x.j_sq_mul, neg_mul], by rw [← r1, ← mul_assoc, x.q_mul_eq, mul_assoc]⟩, e1, hPiMulE, e2, hPiMulEPrime,
    f1, f2, r ▸ congrArg _ (le_antisymm ?_ (f1 ▸ rank_mul_le_right _ _)), r ▸ congrArg _ (le_antisymm ?_ (f2 ▸ rank_mul_le_left _ _))⟩
  · simpa [mul_sub, e2] using rank_mul_le_right e' (e - π)
  · simpa [sub_mul, hPiMulEPrime] using rank_mul_le_left (e - π) e'

structure BoundedSplitting (T : ℕ) (ψ π : Matrix n n ℚ) (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ) : Prop where
  hLeftInv7 : Y * K = 1
  hKMulYEq : K * Y = π
  hDomK : Db T K
  hDomY : Db T Y
  g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T
  g' : ∀ i j, |(Y * ψ⁻¹ * Yᵀ) i j| ≤ T
variable {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ}
theorem BoundedSplitting.mono (x : BoundedSplitting T ψ π K Y) (l : T ≤ T') : BoundedSplitting T' ψ π K Y :=
  ⟨x.hLeftInv7, x.hKMulYEq, x.hDomK.mono l, x.hDomY.mono l, fun i j => (x.g i j).trans (Nat.cast_le.2 l), fun i j => (x.g' i j).trans (Nat.cast_le.2 l)⟩
theorem blockCoordinate_of_bounded_section (u : IsUnit ψ) (s : IsIntertwining ψ π π) (hLeftInv7 : Y * K = 1) (hKMulYEq : K * Y = π) (dPsi : Db T ψ) (hDomK : Db T K) (g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T)
    (f : d.factorial ≤ T) : BoundedSplitting (T ^ (6 * d + 8)) ψ π K Y := by
  have T1 : 1 ≤ T := d.factorial_pos.trans_le f
  have l : T ≤ T * T * T := (Nat.le_mul_self T).trans (Nat.le_mul_of_pos_right _ T1)
  have a : Kᵀ * ψ * K * Y = Kᵀ * ψ := by
    rw [Matrix.mul_assoc, hKMulYEq, Matrix.mul_assoc, ← s, ← Matrix.mul_assoc, ← transpose_mul, ← hKMulYEq, Matrix.mul_assoc K, hLeftInv7, Matrix.mul_one]
  have b : Kᵀ * ψ * K * (Y * ψ⁻¹ * Yᵀ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det ψ).1 u), ← transpose_mul, hLeftInv7, transpose_one]
  obtain ⟨c, c'⟩ := ((hDomK.transpose3.mul dPsi).mul hDomK).inv2 b (fun i j => (g i j).trans (Nat.cast_le.2 l)) (by simpa using f.trans l)
  have e : (T * T * T) ^ (2 * Fintype.card (Fin d) + 2) * (T * T) = T ^ (6 * d + 8) := by rw [Fintype.card_fin]; ring
  have l' : T ≤ T ^ (6 * d + 8) := Nat.le_self_pow (by omega) T
  refine ⟨hLeftInv7, hKMulYEq, hDomK.mono l', ?_, fun i j => (g i j).trans (Nat.cast_le.2 l'), fun i j => (c' i j).trans (Nat.cast_le.2
    (e ▸ Nat.le_mul_of_pos_right _ (mul_pos T1 T1)))⟩
  have := c.mul (hDomK.transpose3.mul dPsi)
  rwa [← a, ← Matrix.mul_assoc, mul_eq_one_comm.1 b, Matrix.one_mul, e] at this
theorem BoundedSplitting.trace_transfer_le {ψ' π' : Matrix n' n' ℚ} {K' : Matrix n' (Fin d) ℚ} {Y'} (x : BoundedSplitting T ψ π K Y) (x' : BoundedSplitting T ψ' π' K' Y') :
    (ψ⁻¹ * (K' * Y)ᵀ * ψ' * (K' * Y)).trace ≤ d * (d * (T * T)) := by
  rw [← Matrix.mul_assoc, trace_mul_comm, show Y * (ψ⁻¹ * (K' * Y)ᵀ * ψ' * K') = Y * ψ⁻¹ * Yᵀ * (K'ᵀ * ψ' * K') by
    simp only [transpose_mul, Matrix.mul_assoc]]
  simp only [trace, diag_apply, mul_apply (M := Y * ψ⁻¹ * Yᵀ)]
  refine le_trans (sum_le_card_nsmul _ _ (d * (T * T) : ℚ) fun i _ => le_trans (sum_le_card_nsmul _ _ (T * T : ℚ) fun l _ =>
    (le_abs_self _).trans ?_) (by simp)) (by simp)
  rw [abs_mul]
  exact mul_le_mul (x.g' _ _) (x'.g _ _) (abs_nonneg _) T.cast_nonneg
theorem IsAdStable.upper_companion (x : IsAdStable ψ a Q j B π) {K : Matrix n n' ℚ} {Y : Matrix n' n ℚ} (hLeftInv7 : Y * K = 1) (hKMulYEq : K * Y = π) :
    ∃ t : Matrix n' n' ℝ, t * t = -1 ∧ (R K)ᵀ * Q * R K = R (Kᵀ * ψ * K) * t ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  obtain ⟨-, -, -, -, a, b, c⟩ := x
  replace hLeftInv7 := congrArg R hLeftInv7
  simp only [← hKMulYEq, cast_mul4, cast_one5, ratReal_transpose] at *
  generalize R K = K, R Y = Y at *
  have k : K * Y * K = K := by rw [Matrix.mul_assoc, hLeftInv7, Matrix.mul_one]
  have e : j * K = K * (Y * j * K) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc j, k]
  refine ⟨Y * j * K, ?_, ?_, e, ?_⟩
  · rw [Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc j, ← _root_.sq, ← k, ← Matrix.mul_assoc (j ^ 2), b, Matrix.neg_mul, k,
      Matrix.mul_neg, hLeftInv7]
  · rw [Matrix.mul_assoc _ K, ← e, Matrix.mul_assoc, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc Q, c, k, Matrix.mul_assoc, k, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLeftInv7, Matrix.one_mul]
end PureShimura2.ModularFunctionBounds.SymplecticModel
