/- Reading edition
Bounds the discrepancy between two lifted shear constructions by 4t and controls a
weighted sum of entropy errors by an inverse power of T.
-/

module
public import P.Zeta.L.LevelInductionHypotheses
public import P.ZeroEstimates.B.BinaryEntropySquareRootEstimates
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.PrimeCoordinates.M.ModularDigitCouplingsAndShears
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.ZeroEstimates.D.DigitShiftBijectionAndProbabilities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ShearErrorBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem shear_carry_disagreement_measure_le {Pl Rest σ : Type} [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
    {N Q Q₂ : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] [∀ α, NeZero (Q₂ α)] (u : ℤ) {t : ℝ}
    (ht : 0 ≤ t) (hN : ∀ α, (N α : ℝ) ≤ t * Q α) (hQ : ∀ α, (Q α : ℝ) ≤ t * Q₂ α)
    (hEval13 : ∀ π, |(u : ℝ)| * Q (e.lo π) ≤ t * Q (e.up π))
    {B' : SampleDomain → Box Q} {Z : SampleDomain → Box N} {D : SampleDomain → Box Q₂} (hU : Uniform2 fun o => (B' o, Z o, D o)) (α : σ) :
    prob (fun o => lift2 (shift2 (fun o => e.shearMatrix u (D o) α) (lift2 fun o => e.shearMatrix u (liftAdd (B' o) (Z o)) α)) o ≠
      lift2 (fun o => e.shearMatrix u (liftAdd (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) α) o) ≤ 4 * t := by
  classical
  have hLoNotHi : ∀ π, ¬ e.IsUpperIndex (e.lo π) := by
    rintro π ⟨π', h⟩
    have := e.injective h
    simp at this
  by_cases hα : e.IsUpperIndex α
  · obtain ⟨π, rfl⟩ := hα
    have hab : e.up π ≠ e.lo π := by
      intro h
      have := e.injective h
      simp at this
    let g : Box Q × Box N × Box Q₂ →+ ZMod (Q₂ (e.lo π)) × ZMod (Q (e.up π)) × ZMod (Q (e.lo π)) ×
        ZMod (N (e.lo π)) × ZMod (N (e.up π)) :=
      { toFun := fun p => (p.2.2 (e.lo π), p.1 (e.up π), p.1 (e.lo π), p.2.1 (e.lo π), p.2.1 (e.up π))
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := by
      rintro ⟨d, a, b, y, z⟩
      refine ⟨(Pi.single (e.up π) a + Pi.single (e.lo π) b, Pi.single (e.lo π) y + Pi.single (e.up π) z,
        Pi.single (e.lo π) d), ?_⟩
      simp [g, hab, hab.symm]
    have hPairNondeg19 : Uniform2 (pair2 (fun o => D o (e.lo π)) (pair2 (fun o => B' o (e.up π))
        (pair2 (fun o => B' o (e.lo π)) (pair2 (fun o => Z o (e.lo π)) (fun o => Z o (e.up π)))))) :=
      hU.comp (uniform_fibers_surjective_add_hom g hg)
    obtain ⟨hd, h1, hIndepDPair⟩ := nondegenerate_pair_iff.1 hPairNondeg19
    obtain ⟨ha, h2, haI⟩ := nondegenerate_pair_iff.1 h1
    obtain ⟨hb, h3, hIndep51⟩ := nondegenerate_pair_iff.1 h2
    set lowerSum : SampleDomain → ZMod (Q (e.lo π)) := fun o =>
      B' o (e.lo π) + (((Z o (e.lo π)).val : ℕ) : ZMod (Q (e.lo π))) with hScaleLe8
    set V : SampleDomain → ℤ := fun o => ((Z o (e.up π)).val : ℤ) + u * ((lowerSum o).val : ℤ) with hV
    have hUpperQPos : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQLoPos : (0 : ℝ) < Q (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQTwoPos : (0 : ℝ) < Q₂ (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have pb : prob (fun o => (((B' o (e.lo π) + ((((Z o (e.lo π)).val : ℤ)) : ZMod (Q (e.lo π)))).val : ℤ) ≠
        ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ))) ≤ t := by
      refine (FiniteProbability.shift_wraparound_prob_le hb (hIndep51.mono (fun _ _ h => h) ?_) (b := N (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [pair2, Prod.mk.injEq] at h
        simp [h.1]
      · intro o
        have := ZMod.val_lt (Z o (e.lo π))
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ hQLoPos]; linarith [hN (e.lo π)]
    have pa : prob (fun o => (((D o (e.lo π) + ((((lowerSum o).val : ℤ)) : ZMod (Q₂ (e.lo π)))).val : ℤ) ≠
        ((D o (e.lo π)).val : ℤ) + ((lowerSum o).val : ℤ))) ≤ t := by
      refine (FiniteProbability.shift_wraparound_prob_le hd (hIndepDPair.mono (fun _ _ h => h) ?_) (b := Q (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [pair2, Prod.mk.injEq] at h
        simp [hScaleLe8, h.2.1, h.2.2.1]
      · intro o
        have := ZMod.val_lt (lowerSum o)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ hQTwoPos]; linarith [hQ (e.lo π)]
    have pc : prob (fun o => (((B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π)))).val : ℤ) ≠
        ((B' o (e.up π)).val : ℤ) + V o)) ≤ 2 * t := by
      refine (FiniteProbability.shift_wraparound_prob_le ha (haI.mono (fun _ _ h => h) ?_) (b := N (e.up π) + |(u : ℝ)| * Q (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [pair2, Prod.mk.injEq] at h
        simp [hV, hScaleLe8, h.1, h.2.1, h.2.2]
      · intro o
        have hz := ZMod.val_lt (Z o (e.up π))
        have hx := ZMod.val_lt (lowerSum o)
        have hz' : ((Z o (e.up π)).val : ℝ) ≤ N (e.up π) := by exact_mod_cast hz.le
        have hx' : ((lowerSum o).val : ℝ) ≤ Q (e.lo π) := by exact_mod_cast hx.le
        simp only [hV]
        push_cast
        calc |((Z o (e.up π)).val : ℝ) + (u : ℝ) * ((lowerSum o).val : ℝ)|
            ≤ |((Z o (e.up π)).val : ℝ)| + |(u : ℝ) * ((lowerSum o).val : ℝ)| := abs_add_le _ _
          _ ≤ N (e.up π) + |(u : ℝ)| * Q (e.lo π) := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((Z o (e.up π)).val : ℝ)),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((lowerSum o).val : ℝ))]
            exact add_le_add hz' (mul_le_mul_of_nonneg_left hx' (abs_nonneg _))
      · rw [div_le_iff₀ hUpperQPos]; linarith [hN (e.up π), hEval13 π]
    refine le_trans (FiniteProbability.prob_mono (B := fun o =>
      ((((D o (e.lo π) + ((((lowerSum o).val : ℤ)) : ZMod (Q₂ (e.lo π)))).val : ℤ) ≠
        ((D o (e.lo π)).val : ℤ) + ((lowerSum o).val : ℤ)) ∨
      (((B' o (e.lo π) + ((((Z o (e.lo π)).val : ℤ)) : ZMod (Q (e.lo π)))).val : ℤ) ≠
        ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ))) ∨
      (((B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π)))).val : ℤ) ≠ ((B' o (e.up π)).val : ℤ) + V o)) ?_) ?_
    · intro o hNonzero
      by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨⟨hFactorEq, hIdentity⟩, hConsequence⟩ := hcon
      apply hNonzero
      have hX1 : e.shearMatrix u (liftAdd (B' o) (Z o)) (e.up π) =
          B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π))) := by
        rw [PairDecomposition.shear_matrix_up]
        simp only [liftAdd, hV, hScaleLe8]
        push_cast
        ring
      have hUpperVal : (((e.shearMatrix u (liftAdd (B' o) (Z o)) (e.up π)).val : ℤ)) = ((B' o (e.up π)).val : ℤ) + V o := by
        rw [hX1]; exact hConsequence
      have hLowerVal : ((lowerSum o).val : ℤ) = ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ) := by
        have := hIdentity
        simp only [Int.cast_natCast] at this
        exact this
      have hLoCoordEq : (liftAdd (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) (e.lo π) =
          D o (e.lo π) + ((((lowerSum o).val : ℤ)) : ZMod (Q₂ (e.lo π))) := by
        simp only [liftAdd, Pi.add_apply]
        rw [hLowerVal]
        push_cast
        ring
      have hR : e.shearMatrix u (liftAdd (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) (e.up π) =
          e.shearMatrix u (D o) (e.up π) + ((((B' o (e.up π)).val : ℤ) + V o : ℤ) : ZMod (Q₂ (e.up π))) := by
        rw [PairDecomposition.shear_matrix_up, PairDecomposition.shear_matrix_up, hLoCoordEq, hFactorEq]
        simp only [liftAdd, Pi.add_apply, hV]
        push_cast
        ring
      simp only [lift2, shift2]
      rw [hUpperVal, hR]
    · refine (ZeroEstimates.PairConstruction.prob_or_le_add _ _).trans ?_
      refine (add_le_add (ZeroEstimates.PairConstruction.prob_or_le_add _ _) pc).trans ?_
      linarith
  · have hX1 : ∀ o, e.shearMatrix u (liftAdd (B' o) (Z o)) α =
        B' o α + ((((Z o α).val : ℤ)) : ZMod (Q α)) := by
      intro o
      rw [e.shear_matrix_of_not_upper u _ α hα]
      simp [liftAdd]
    have hDs : ∀ o, e.shearMatrix u (D o) α = D o α := fun o => e.shear_matrix_of_not_upper u _ α hα
    have hX2 : ∀ o, e.shearMatrix u (liftAdd (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) α =
        D o α + ((B' o α).val : ZMod (Q₂ α)) + ((Z o α).val : ZMod (Q₂ α)) := by
      intro o
      rw [e.shear_matrix_of_not_upper u _ α hα]
      rfl
    let g : Box Q × Box N × Box Q₂ →+ ZMod (Q α) × ZMod (N α) :=
      { toFun := fun p => (p.1 α, p.2.1 α)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := by
      rintro ⟨a, z⟩
      exact ⟨(Pi.single α a, Pi.single α z, 0), by simp [g]⟩
    have hPairNondeg19 : Uniform2 (pair2 (fun o => B' o α) (fun o => Z o α)) := hU.comp (uniform_fibers_surjective_add_hom g hg)
    obtain ⟨hb, -, hIndep51⟩ := nondegenerate_pair_iff.1 hPairNondeg19
    have hQPos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have pb : prob (fun o => (((B' o α + ((((Z o α).val : ℤ)) : ZMod (Q α))).val : ℤ) ≠
        ((B' o α).val : ℤ) + ((Z o α).val : ℤ))) ≤ t := by
      refine (FiniteProbability.shift_wraparound_prob_le hb (hIndep51.mono (fun _ _ h => h) (fun o o' h => by simp [h])) (b := N α) ?_).trans ?_
      · intro o
        have := ZMod.val_lt (Z o α)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ hQPos]; linarith [hN α]
    refine le_trans (FiniteProbability.prob_mono ?_) (pb.trans (by linarith))
    intro o hNonzero
    by_contra hcon
    apply hNonzero
    have hConCopy := hcon
    simp only [lift2, shift2]
    rw [hX1, hConCopy, hDs, hX2]
    congr 1
    push_cast
    ring_nf


theorem weighted_entropy_error_le_inv_pow {T T₃ M e₂ τ : ℝ} (c c₂ c' : ℕ) (hc : 8 * c₂ + 40 ≤ c) (hc' : 8 * c₂ + 40 ≤ c')
    (hT : 100 ≤ T) (hTThreeNonneg : 0 ≤ T₃) (hT₃ : T₃ ≤ 2 * T) (hM : M ≤ T) (he0 : 0 ≤ e₂)
    (he : e₂ ≤ (T ^ c')⁻¹) (hTauNonneg : 0 ≤ τ) (hτ : τ ≤ (T ^ c)⁻¹) :
    √M * (50 * e₂ + 4 * entropyScale ((T ^ c)⁻¹ + τ) T₃) +
      M * (20 * e₂ + 20 * entropyScale (2 * (4 * (T ^ c)⁻¹) + 2 * τ) T₃) ≤ (T ^ c₂)⁻¹ := by
  have hOneLeT : (1:ℝ) ≤ T := by linarith
  have hTPos : (0:ℝ) < T := by linarith
  have hSqrtNonneg : ∀ a b : ℝ, 0 ≤ entropyScale a b := fun a b => Real.sqrt_nonneg _
  set P : ℝ := T ^ (c₂ + 3) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ hOneLeT
  have hP0 : 0 < P := by linarith
  set s : ℝ := P⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hP0
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hP1
  set y : ℝ := (T ^ c)⁻¹ with hy
  have hy0 : 0 ≤ y := by positivity
  have hPowProductLe : P ^ 4 * T ^ 28 ≤ T ^ c := by
    rw [hP, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hOneLeT (by omega)
  have hConstLeTPow : (405:ℝ) ≤ T ^ 28 := by
    calc (405:ℝ) ≤ 100 ^ 28 := by norm_num
      _ ≤ T ^ 28 := pow_le_pow_left₀ (by norm_num) hT 28
  have hFortyTSqLe : 40 * T ^ 2 ≤ T ^ c := by
    have h3 : 40 * T ^ 2 ≤ T ^ 3 := by nlinarith [pow_pos hTPos 2]
    exact h3.trans (pow_le_pow_right₀ hOneLeT (by omega))
  have hTenYLe : 10 * y ≤ 2 * (s / 3) ^ 4 := by
    have h1 : y ≤ (P ^ 4 * T ^ 28)⁻¹ := inv_anti₀ (by positivity) hPowProductLe
    have h2 : 10 * (P ^ 4 * T ^ 28)⁻¹ ≤ 2 * (s / 3) ^ 4 := by
      have ha : 0 < (P ^ 4)⁻¹ := by positivity
      have hb : (T ^ 28)⁻¹ ≤ 1 / 405 := by rw [one_div]; exact inv_anti₀ (by norm_num) hConstLeTPow
      have e1 : (P ^ 4 * T ^ 28)⁻¹ = (P ^ 4)⁻¹ * (T ^ 28)⁻¹ := mul_inv _ _
      have e2 : (s / 3) ^ 4 = (P ^ 4)⁻¹ / 81 := by rw [hs, div_pow, inv_pow]; norm_num
      rw [e1, e2]
      nlinarith
    linarith
  have hyT : 10 * y * T₃ ^ 2 ≤ 1 := by
    have h1 : y ≤ (40 * T ^ 2)⁻¹ := inv_anti₀ (by positivity) hFortyTSqLe
    have h2 : T₃ ^ 2 ≤ 4 * T ^ 2 := by nlinarith
    have h3 : y * (40 * T ^ 2) ≤ 1 := by
      calc y * (40 * T ^ 2) ≤ (40 * T ^ 2)⁻¹ * (40 * T ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 10 * y → entropyScale x T₃ ≤ s := by
    intro x hx0 hx
    have h4 : x ≤ 2 * (s / 3) ^ 4 := hx.trans hTenYLe
    have hxh : x ≤ 1 / 2 := by
      have : (s / 3) ^ 4 ≤ (1 / 3) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      norm_num at this
      linarith
    have hXMulTThreeLeSqrt : x * T₃ ≤ √x := by
      have hx2 : x * T₃ ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hx (sq_nonneg T₃)).trans hyT
      have hsq : √x * T₃ ≤ 1 := by
        have e : √x * T₃ = √(x * T₃ ^ 2) := by rw [Real.sqrt_mul hx0, Real.sqrt_sq hTThreeNonneg]
        rw [e]
        calc √(x * T₃ ^ 2) ≤ √1 := Real.sqrt_le_sqrt hx2
          _ = 1 := Real.sqrt_one
      calc x * T₃ = √x * (√x * T₃) := by rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √x * 1 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
        _ = √x := mul_one _
    have := ZeroEstimates.entropy_error_le hx0 (by positivity : 0 ≤ s / 3) hxh h4 hXMulTThreeLeSqrt
    linarith
  have hf1 := key (y + τ) (by positivity) (by linarith)
  have hf2 := key (2 * (4 * y) + 2 * τ) (by positivity) (by linarith)
  have hETwoLeS : e₂ ≤ s := he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
  have hSqrtMLeT : √M ≤ T := by
    calc √M ≤ √T := Real.sqrt_le_sqrt hM
      _ ≤ √(T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq hTPos.le
  have hA : 0 ≤ 50 * e₂ + 4 * entropyScale (y + τ) T₃ := by have := hSqrtNonneg (y + τ) T₃; positivity
  have hB : 0 ≤ 20 * e₂ + 20 * entropyScale (2 * (4 * y) + 2 * τ) T₃ := by
    have := hSqrtNonneg (2 * (4 * y) + 2 * τ) T₃; positivity
  have hP' : P = T ^ c₂ * T ^ 3 := by rw [hP, pow_add]
  have hMulTLeCube : 94 * T ≤ T ^ 3 := by nlinarith [pow_pos hTPos 2]
  have hc0 : 0 < (T ^ c₂)⁻¹ := by positivity
  have hfin : 94 * (T * s) ≤ (T ^ c₂)⁻¹ := by
    rw [hs, hP', mul_inv]
    have h1 : 94 * (T * (T ^ 3)⁻¹) ≤ 1 := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_one (by positivity)]; exact hMulTLeCube
    calc 94 * (T * ((T ^ c₂)⁻¹ * (T ^ 3)⁻¹)) = (T ^ c₂)⁻¹ * (94 * (T * (T ^ 3)⁻¹)) := by ring
      _ ≤ (T ^ c₂)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = (T ^ c₂)⁻¹ := mul_one _
  calc √M * (50 * e₂ + 4 * entropyScale (y + τ) T₃) + M * (20 * e₂ + 20 * entropyScale (2 * (4 * y) + 2 * τ) T₃)
      ≤ T * (50 * s + 4 * s) + T * (20 * s + 20 * s) :=
        add_le_add (mul_le_mul hSqrtMLeT (by linarith) hA hTPos.le) (mul_le_mul hM (by linarith) hB hTPos.le)
    _ = 94 * (T * s) := by ring
    _ ≤ (T ^ c₂)⁻¹ := hfin


end ZetaTheory.ShearErrorBounds
