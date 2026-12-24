/- Reading edition
Computes basis coordinates of the integer lift of a ZMod vector, bounds coordinates of its
product with an element of bounded house, and bounds the probability that a shifted lift
mismatches the linear combination.
-/

module
public import P.AuxiliaryBounds.S.SphereCapSwapSetup
public import P.AuxiliaryBounds.S.SphereCapSetupData
public import P.AuxiliaryBounds.S.ShiftedLiftErrorProbability

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.ShiftedModelComparison.IntegerLiftComparison

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem repr_integerLift_apply {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : ResidueVector D q) (i : D) : b.repr (lift2 b x) i = ((x i).val : ℤ) := by
  rw [lift2, b.repr_sum_self]

theorem abs_repr_mul_integerLift_le2 (w : Setup2 L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ}
    (hu : NumberField.house (u : L) ≤ H) (x : ResidueVector w.D q) (i : w.D) :
    (|((w.galoisConjugateBasis 1).repr (u * lift2 (w.galoisConjugateBasis 1) x) i : ℝ)|) ≤ w.supportedSet ^ 2 * Fintype.card w.D * H * q := by
  have hHL := w.reduction8.house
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
      rw [hy, repr_integerLift_apply]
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

variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} {Λ : w.StructuralData sc ν AlgNumbers a tolerance2}
  {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi'} {automorphism : L ≃ₐ[ℚ] L} (construction3 : ShiftedModelComparison I automorphism)

theorem prob_shifted_lift_mismatch_le (v : construction3.C) :
    prob (fun o => w.galoisIntegerLift 1 (construction3.D.shiftedX v) o ≠ w.galoisIntegerLift 1 (X x) o + construction3.D.ul v * w.galoisIntegerLift 1 (X y) o) ≤ sc.τ / 4 := by
  obtain ⟨-, -, hDX, -, -, hEqD, -, -⟩ := construction3.hD
  rw [← hDX, ← hEqD]
  have hc := construction3.D.hThousandLeC
  have hR := construction3.D.hGood14
  have hu := construction3.D.houseBound3 v
  set u : 𝓞 L := construction3.D.ul v with huEq
  have hT := sc.hundred_le_T
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hTenthPowLeT : w.supportedSet ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (OtherIndices2 x y ⊕ Unit)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := construction3.D.frame4.card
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
  set q : ℕ := AlgNumbers y with hq
  set r : ℝ := w.supportedSet ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, maxCoordAbs (w.galoisConjugateBasis 1) (u * w.galoisIntegerLift 1 (construction3.D.frame4.U (.inr ())) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold maxCoordAbs
    refine Finset.sup_le fun i _ => ?_
    have h := abs_repr_mul_integerLift_le2 w u hu (construction3.D.frame4.U (.inr ()) o) i
    have h' : (((w.galoisConjugateBasis 1).repr (u * w.galoisIntegerLift 1 (construction3.D.frame4.U (.inr ())) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : Uniform2 (pair2 construction3.D.frame4.X fun o => (construction3.D.frame4.T₀ o, construction3.D.frame4.T₁ o)) := construction3.D.frame4.exists_uniform_multiplier_of_lifts
  have hi : Indep construction3.D.frame4.X fun o => u * w.galoisIntegerLift 1 (construction3.D.frame4.U (.inr ())) o := by
    refine FiniteProbability.indep_of_determined_right h.linear_independent_of_cover fun o o' hEq => ?_
    have h1 : construction3.D.frame4.T₁ o = construction3.D.frame4.T₁ o' := congrArg Prod.snd hEq
    have h2 := construction3.D.frame4.mono36 () o o' h1
    simp only [Setup2.galoisIntegerLift, h2]
  have hBound := prob_integerLift_shift_ne_le (w.galoisConjugateBasis 1) h.of_pair_left hi hB
  refine le_trans (le_of_eq ?_) (hBound.trans ?_)
  · rfl
  have hQNonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hOneLeQ : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.supportedSet ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) hOneLeT
      _ = sc.T ^ 65 * q := by ring
  have hOneLeTPowMulQ : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeT) hOneLeQ
  have hnum : (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := by
    calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) := by
          gcongr
          linarith
      _ = 2 * sc.T ^ 66 * q := by ring
  have hBetaPos : 0 < g.β := g.beta_pos
  have hTPowLeBeta : sc.T ^ c ≤ g.β := hR.1.2.2.2.1
  have hBetaInvLe : g.β⁻¹ ≤ sc.τ := hR.1.1.2
  have hBetaT : sc.T ^ 1000 ≤ g.β := (pow_le_pow_right₀ hOneLeT hc).trans hTPowLeBeta
  have hEightLe : 8 * sc.T ^ 66 ≤ g.β ^ 2 := by
    have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hBetaT
    have hEightLeT : (8 : ℝ) ≤ sc.T ^ 934 := by
      calc (8 : ℝ) ≤ sc.T := by linarith
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 934 := pow_le_pow_right₀ hOneLeT (by norm_num)
    calc 8 * sc.T ^ 66 ≤ sc.T ^ 934 * sc.T ^ 66 := by gcongr
      _ = sc.T ^ 1000 := by ring
      _ ≤ g.β := hBetaT
      _ = g.β * 1 := (mul_one _).symm
      _ ≤ g.β * g.β := by gcongr
      _ = g.β ^ 2 := (_root_.sq _).symm
  have hΓ : g.β ^ 3 ≤ (K.Γ : ℝ) := by
    have hOneLe : 1 ≤ cardBound := by linarith [K.cardBound_ge_hundred]
    calc g.β ^ 3 = (g.β * 1) ^ 3 := by ring
      _ ≤ (g.β * cardBound) ^ 3 := by gcongr
      _ ≤ K.Γ := K.cube_le_gamma
  have hRatio : (q : ℝ) * K.Γ ≤ AlgNumbers x := I.ratio
  have hQx : (0 : ℝ) < AlgNumbers x := by
    have : 0 < AlgNumbers x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := hnum
    _ ≤ q * g.β ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left hEightLe hQNonneg
        linarith
    _ = g.β⁻¹ / 4 * (q * g.β ^ 3) := by
        field_simp
    _ ≤ sc.τ / 4 * (q * K.Γ) := by
        have hTauLower : 0 ≤ sc.τ / 4 := by linarith [sc.eps_pos]
        exact mul_le_mul (div_le_div_of_nonneg_right hBetaInvLe (by norm_num)) (mul_le_mul_of_nonneg_left hΓ hQNonneg)
          (by positivity) hTauLower
    _ ≤ sc.τ / 4 * AlgNumbers x := by
        have hTauLower : 0 ≤ sc.τ / 4 := by linarith [sc.eps_pos]
        exact mul_le_mul_of_nonneg_left hRatio hTauLower

end ZeroEstimates.Field.Quantitative2.LowerBound.ShiftedModelComparison.IntegerLiftComparison
