/- Reading edition
Controls the coordinates of multiplied integer lifts and bounds the failure of the
additive lift identity for each shifted input by T⁻⁹⁰¹.
-/

module
public import P.Zeta.S.SmallDigitCapData
public import P.ZeroEstimates.D.DistinguishedShiftLiftError

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace ZetaTheory.SmallDigitFold.ShiftedLiftBounds

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem repr_integer_lift_apply3 {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : ResidueVector D q) (i : D) : b.repr (lift2 b x) i = ((x i).val : ℤ) := by
  rw [ZeroEstimates.Field.lift2, b.repr_sum_self]

theorem abs_repr_mul_integer_lift_le (w : Setup2 L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ}
    (hu : NumberField.house (u : L) ≤ H) (x : ResidueVector w.D q) (i : w.D) :
    (|((w.galoisConjugateBasis 1).repr (u * lift2 (w.galoisConjugateBasis 1) x) i : ℝ)|) ≤ w.supportedSet ^ 2 * Fintype.card w.D * H * q := by
  have hHL := w.growthBound4.house
  have hc0 : 0 < w.supportedSet := by
    have h1 := (hHL 1 1).2
    have hHouseOne : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
      simpa using NumberField.house_intCast (K := L) 1
    rw [hHouseOne] at h1
    have hS : (0 : ℝ) ≤ ∑ j, (|((w.galoisConjugateBasis 1).repr 1 j : ℝ)|) := Finset.sum_nonneg fun j _ => abs_nonneg _
    by_contra hn
    push_neg at hn
    nlinarith
  set y : 𝓞 L := lift2 (w.galoisConjugateBasis 1) x with hy
  have hy1 : NumberField.house ((y : 𝓞 L) : L) ≤ w.supportedSet * (Fintype.card w.D * q) := by
    refine (hHL 1 y).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have hle : ∀ j ∈ (Finset.univ : Finset w.D), (|((w.galoisConjugateBasis 1).repr y j : ℝ)|) ≤ q := by
      intro j _
      rw [hy, repr_integer_lift_apply3]
      have hValLeQ : (x j).val ≤ q := (ZMod.val_lt (x j)).le
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hValLeQ
    calc ∑ j, (|((w.galoisConjugateBasis 1).repr y j : ℝ)|) ≤ ∑ _j : w.D, (q : ℝ) := Finset.sum_le_sum hle
      _ = Fintype.card w.D * q := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul : (((u * y : 𝓞 L)) : L) = (u : L) * (y : L) := by push_cast; rfl
  have hHouseNonneg : 0 ≤ NumberField.house ((y : 𝓞 L) : L) := NumberField.house_nonneg _
  have hu0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
  calc (|((w.galoisConjugateBasis 1).repr (u * y) i : ℝ)|) ≤ w.supportedSet * NumberField.house (((u * y : 𝓞 L)) : L) := (hHL 1 (u * y)).1 i
    _ ≤ w.supportedSet * (NumberField.house (u : L) * NumberField.house ((y : 𝓞 L) : L)) := by
        rw [hmul]; exact mul_le_mul_of_nonneg_left (NumberField.house_mul_le _ _) hc0.le
    _ ≤ w.supportedSet * (H * (w.supportedSet * (Fintype.card w.D * q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu hy1 hHouseNonneg (hu0.trans hu)) hc0.le
    _ = w.supportedSet ^ 2 * Fintype.card w.D * H * q := by ring

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)

theorem foldToWindow (v : C) :
    prob (fun o => w.galoisIntegerLift 1 (D.shiftedX v) o ≠ w.galoisIntegerLift 1 D.transfer16.X o + D.ul v * w.galoisIntegerLift 1 D.Y o) ≤ (sc.T ^ 901)⁻¹ := by
  have hc := D.hThousandLeC2
  have hR := D.width_params_exist
  have hu := D.houseBound3 v
  set u : 𝓞 L := D.ul v with huEq
  have hT := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hTenthPowLeT : w.supportedSet ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ Unit)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := D.transfer16.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hSqLeT : w.supportedSet ^ 2 ≤ sc.T := by
    rcases le_total |w.supportedSet| 1 with h | h
    · have : w.supportedSet ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc w.supportedSet ^ 2 = |w.supportedSet| ^ 2 := (sq_abs _).symm
        _ ≤ |w.supportedSet| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = w.supportedSet ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ sc.T := hTenthPowLeT
  set q : ℕ := AlgNumbers (.inr D.transfer16.j) with hq
  set r : ℝ := w.supportedSet ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, maxCoordAbs (w.galoisConjugateBasis 1) (u * w.galoisIntegerLift 1 (D.transfer16.U (.inr D.transfer16.j)) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold maxCoordAbs
    refine Finset.sup_le fun i _ => ?_
    have h := abs_repr_mul_integer_lift_le w u hu (D.transfer16.U (.inr D.transfer16.j) o) i
    have h' : (((w.galoisConjugateBasis 1).repr (u * w.galoisIntegerLift 1 (D.transfer16.U (.inr D.transfer16.j)) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : Uniform2 (pair2 D.transfer16.X fun o => (D.transfer16.T₀ o, D.transfer16.T₁ o)) := D.transfer16.exists_uniform_multiplier_of_lifts
  have hi : AuxiliaryTheory.PrimeCoordinates.Indep D.transfer16.X fun o => u * w.galoisIntegerLift 1 (D.transfer16.U (.inr D.transfer16.j)) o := by
    refine FiniteProbability.indep_of_determined_right h.linear_independent_of_cover fun o o' hPairEq => ?_
    have h1 : D.transfer16.T₁ o = D.transfer16.T₁ o' := congrArg Prod.snd hPairEq
    have h2 := D.transfer16.factorsThrough D.transfer16.j o o' h1
    simp only [Setup2.galoisIntegerLift, h2]
  have hBound := prob_integerLift_shift_ne_le (w.galoisConjugateBasis 1) h.toPaired hi hB
  refine le_trans (le_of_eq ?_) (hBound.trans ?_)
  · rfl
  have hN := D.transfer16.cardBounds.1
  have hNPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hOneLeQ : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.supportedSet ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) hOneLeT
      _ = sc.T ^ 65 * q := by ring
  have hOneLeTPowMulQ : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeT) hOneLeQ
  have hTPowPos : (0 : ℝ) < sc.T ^ 901 := by positivity
  have hc' : sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T ^ c := by
    calc sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T * (sc.T * sc.T ^ 65) * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 968 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
  rw [div_le_iff₀ hNPos, inv_mul_eq_div, le_div_iff₀ hTPowPos]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) * sc.T ^ 901 ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) * sc.T ^ 901 := by
        gcongr
        linarith
    _ = sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 * q := by ring
    _ ≤ sc.T ^ c * q := by gcongr
    _ = q * sc.T ^ c := by ring
    _ ≤ N := hN

end ZetaTheory.SmallDigitFold.ShiftedLiftBounds
