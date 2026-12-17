/- Reading edition
Establishes sheared joint nondegeneracy, a mismatch probability bound at most τ/8, and
logarithmic cardinality bounds on product residue spaces for families of modulus-indexed
random variables.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.M.ModularShearAndCarryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ShearCoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem shear_coupling_and_log_card_bounds : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (E.P ^ r))
      (H : ∀ i, SampleDomain → ResidueVector E.w.D (E.complementModulus r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      Uniform2 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      Uniform2 (pair2 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (pair2 (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω))) ∧
      Uniform2 (pair2 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (fun ω (i : ι) => E.addLiftedResidues (E.liftWithHighMod r (D i) (H i) E.top)
            (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) ∧
      Uniform2 (pair2 (fun ω (i : ι) => E.liftWithHighMod r (D i) (H i) E.top ω)
          (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) ∧
      (∀ i, prob (fun o => E.upper_companion r (X i) o ≠ E.upper_companion r (E.addLiftedResidues (E.liftWithHighMod r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o) ≤ E.sc.τ / 8) ∧
      (∀ i, prob (fun o => E.w.galoisIntegerLift 1 (E.addLiftedResidues (E.liftWithHighMod r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o ≠
          1 * E.w.galoisIntegerLift 1 (E.liftWithHighMod r (D i) (H i) E.top) o +
            lift2 (E.w.galoisConjugateBasis 1) (X i o - fun j => (((D i o j).val : ℕ) : ZMod (q i)))) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i : ι, ResidueVector E.w.D (q i))) ≤ E.sc.T ^ 2 ∧
      Real.log (Fintype.card (ι → ResidueVector E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  intro κ
  refine ⟨κ + 8, fun E hE ι _ _ m r q _ X D H hι hr hDCond hq hU => ?_⟩
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hrc : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have hZCubeLeFifth : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ hOneLeZ (by norm_num)
    exact_mod_cast le_trans (le_trans hr hZCubeLeFifth) (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.complementModulus r := by
    simp only [ZeroDensityData2.top, ZeroDensityData2.complementModulus, ← pow_add, Nat.add_sub_cancel' hrc]
  have h1 := ModularCoupling.nondegenerate_update_unimodular X D H hU
  have h3 : Uniform2 (pair2 (fun ω (i : ι) => E.liftWithHighMod r (D i) (H i) E.top ω)
      (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) := by
    have key := Locality.nondegenerate_comp_equiv h1 (ModularCoupling.compressSlotsEquiv (D := E.w.D) q hN)
    convert key using 1
    funext ω
    ext i j <;> simp [ModularCoupling.compressSlotsEquiv, ModularCoupling.mixedRadixEquiv2,
      ModularCoupling.slotCompression, ZeroDensityData2.liftWithHighMod, ZeroDensityData2.upper_companion, ModularCoupling.coord_reduce_integer_lift]
  have h2 : Uniform2 (pair2 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
      (fun ω (i : ι) => E.addLiftedResidues (E.liftWithHighMod r (D i) (H i) E.top)
        (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) := by
    have key := Locality.nondegenerate_comp_equiv h3 (ModularCoupling.modularShiftSwapEquiv (D := E.w.D) q E.top)
    convert key using 1
    funext ω
    ext i j <;> simp [ModularCoupling.modularShiftSwapEquiv, ZeroDensityData2.addLiftedResidues]
  obtain ⟨hcR, hZT, _⟩ := hE
  have hZPos : (0 : ℝ) < E.Z := by linarith [E.hundred_le]
  have hFiveLeP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.primeBound
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have hLogPNonneg : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hdP : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    have hp : ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    calc (Fintype.card E.w.D : ℝ) * Real.log E.P = Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) := by
          rw [Real.log_pow]
      _ ≤ Real.log E.Z := Real.log_le_log (pow_pos (by linarith) _) hp
      _ ≤ E.Z := by linarith [Real.log_le_sub_one_of_pos hZPos]
  have hT : E.Z ^ (κ + 8) ≤ E.sc.T := hZT
  have hZLeT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hOneLeZ (by omega)) hT
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
  have hCardLeZ : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1l : 1 ≤ Real.log (E.P : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    nlinarith
  have hCardLeTauUps : 16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    obtain ⟨⟨⟨_, hInvBetaLeTau⟩, hW⟩, _⟩ := E.width_params_exist
    obtain ⟨_, _, hTPowLeBeta, hBetaLeLo, _⟩ := hW
    have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
    have hExpNeZero : E.depth6 ≠ 0 := by omega
    have hTLeBeta : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ hOneLeT hExpNeZero) hTPowLeBeta
    have hOneLeBeta : (1 : ℝ) ≤ E.g.β := le_trans hOneLeT hTLeBeta
    have hOneLeBetaT : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ hOneLeBetaT hExpNeZero) hBetaLeLo
    have hLoSqLe : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.hLoLower
      simpa [ZeroDensityData2.Υ] using this
    have hBetaPos : 0 < E.g.β := by linarith
    have hτ : E.g.β⁻¹ ≤ E.sc.τ := hInvBetaLeTau
    have hInvBetaPos : 0 < E.g.β⁻¹ := inv_pos.2 hBetaPos
    have hsq : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have key : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
    have hSixteenTLe : 16 * E.sc.T ≤ E.sc.T ^ 2 := by nlinarith [E.sc.hundred_le_T]
    calc 16 * (Fintype.card E.w.D : ℝ) ≤ 16 * E.sc.T := by linarith
      _ ≤ E.sc.T ^ 2 := hSixteenTLe
      _ ≤ E.g.β * E.sc.T ^ 2 := by nlinarith
      _ = E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 := key.symm
      _ ≤ E.sc.τ * E.Υ := by
        apply mul_le_mul hτ (le_trans hsq hLoSqLe) (by positivity) (le_trans hInvBetaPos.le hτ)
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · intro i
    have hXD : Uniform2 (pair2 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
        (fun ω (i : ι) => D i ω)) := by
      obtain ⟨hA, hBC, hI⟩ := nondegenerate_pair_iff.1 h1
      exact nondegenerate_pair_iff.2 ⟨hA, Locality.nondegenerate_fst_of_pair hBC,
        hI.mono (Locality.factors_through_self _) (Locality.fst_factors_through_pair _ _)⟩
    have hw1 := ModularCoupling.prob_integer_lift_add_ne_le (E.w.galoisConjugateBasis 1) (q := fun _ => E.P ^ r) hXD i
    have hTorAux := ModularCoupling.prob_integer_lift_add_ne_le (E.w.galoisConjugateBasis 1) (N := fun _ => E.top) h3 i
    have hDvdAux := ModularCoupling.measure_or_le_add4 hw1 hTorAux
    have hdvd : E.P ^ r ∣ E.top := ⟨E.complementModulus r, hN⟩
    refine le_trans (ModularCoupling.measure_mono7 ?_) (le_trans hDvdAux ?_)
    · intro o hOProperty
      by_contra hc
      push_neg at hc
      obtain ⟨e1, e2⟩ := hc
      apply hOProperty
      funext j
      have c1 := congrArg (fun t => (E.w.galoisConjugateBasis 1).repr t j) e1
      have c2 := congrArg (fun t => (E.w.galoisConjugateBasis 1).repr t j) e2
      simp only [map_add, Finsupp.add_apply, ZeroEstimates.Field.repr_integerLift] at c1 c2
      simp only [Pi.sub_apply] at c1 c2
      have hValSplit : (((X i o j).val : ℕ) : ℤ) =
          ((X i o j - (((D i o j).val : ℕ) : ZMod (q i))).val : ℤ) + ((D i o j).val : ℤ) := by
        rw [← c1, sub_add_cancel]
      have hCastEq : ((((E.liftWithHighMod r (D i) (H i) E.top o j).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = D i o j := by
        simp only [ZeroDensityData2.liftWithHighMod]
        rw [ModularCoupling.zmod_val_cast_of_dvd hdvd, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val]
        simp only [ZeroDensityData2.upper_companion, ZeroEstimates.Field.Quantitative2.Setup2.galoisIntegerLift]
        exact ModularCoupling.coord_reduce_integer_lift _ _ _
      simp only [ZeroDensityData2.upper_companion, ZeroDensityData2.addLiftedResidues, coordReduce, ZeroEstimates.Field.Quantitative2.Setup2.galoisIntegerLift, ZeroEstimates.Field.repr_integerLift, Pi.sub_apply]
      rw [hValSplit, c2, Int.cast_add, Int.cast_add, hCastEq]
      push_cast [ZMod.natCast_zmod_val]
      ring
    · have hOneLeUps : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have hUpsPos : (0 : ℝ) < E.Υ := by linarith
      have hQNonneg2 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have htop : (0 : ℝ) < E.top := by   exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hS : ((E.P ^ r : ℕ) : ℝ) *     (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast (hDCond i).2.1
      have hUpsilonBound : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
      have hPowNonneg : (0 : ℝ) ≤ ((E.P ^ r  : ℕ) : ℝ) := by positivity
      have hUpsLeSq : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
      have hPowUpsLeQ : ((E.P ^ r : ℕ) : ℝ) * E.Υ ≤ q i := le_trans (mul_le_mul_of_nonneg_left hUpsLeSq hPowNonneg) hS
      have e1 : (Fintype.card E.w.D :     ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ hQNonneg2 hUpsPos]
        nlinarith [mul_le_mul_of_nonneg_left hPowUpsLeQ hCardNonneg]
      have e2 : (Fintype.card E.w.D :     ℝ) * q i / E.top ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ htop hUpsPos]
        nlinarith [mul_le_mul_of_nonneg_left hUpsilonBound hCardNonneg]
      have hCardRatioLe : 2 * ((Fintype.card E.w.D : ℝ) / E.Υ) ≤ E.sc.τ / 8 := by
        rw [← mul_div_assoc, div_le_div_iff₀ hUpsPos (by norm_num)]
        linarith
      push_cast at e1 e2 ⊢
      linarith
  · intro i
    have hw := ModularCoupling.prob_integer_lift_add_ne_le (E.w.galoisConjugateBasis 1) (N := fun _ => E.top) h3 i
    have htop : (0 : ℝ) < E.top := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hUpsilonBound : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
    have hQNonneg2 : (0 : ℝ) ≤ q i := by positivity
    have hCardQLe : (Fintype.card E.w.D : ℝ) * q i / E.top ≤ E.sc.τ / 8 := by
      rw [div_le_div_iff₀ htop (by norm_num)]
      have hTauNonneg : 0 ≤ E.sc.τ := E.sc.tauPos.le
      nlinarith [mul_le_mul_of_nonneg_left hUpsilonBound hTauNonneg, mul_le_mul_of_nonneg_left hCardLeTauUps hQNonneg2]
    simp only [one_mul]
    exact le_trans hw hCardQLe
  ·
    have hκ : E.Z ^ κ ≤ E.Z ^ (κ + 8) := pow_le_pow_right₀ hOneLeZ (by omega)
    have hXNondeg : Uniform2 (fun o (i : ι) => X i o) :=
      Locality.nondegenerate_fst_of_pair (E' := fun ω => ((fun i : ι => D i ω), fun i : ι => H i ω)) hU
    refine (ZeroEstimates.Field.Split2.entropy_and_log_card_le hXNondeg (S := E.sc.T) (by linarith [E.sc.hundred_le_T]) ?_ ?_).2
    · intro i
      have hLoSqLe : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
      have hqt : q i ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ hLoSqLe) (hq i)
      have hQNonneg2 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have hLogQLe : Real.log (q i) ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
        calc Real.log (q i) ≤ Real.log (E.top : ℝ) := Real.log_le_log hQNonneg2 (by exact_mod_cast hqt)
          _ = ⌈E.Z ^ 5⌉₊ * Real.log E.P := by simp [ZeroDensityData2.top, Real.log_pow]
      have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hZPowLe : E.Z ^ 5 + 1 ≤ 2 * E.Z ^ 5 := by nlinarith [one_le_pow₀ (n := 5) hOneLeZ]
      calc (Fintype.card E.w.D : ℝ) * Real.log (q i)
          ≤ (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log E.P) := by gcongr
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
        _ ≤ (2 * E.Z ^ 5) * E.Z := by gcongr; linarith
        _ ≤ E.Z ^ (κ + 8) := by
          have : 2 * E.Z ^ 5 * E.Z ≤ E.Z ^ 7 := by
            have : (2 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
            nlinarith [pow_pos hZPos 6]
          exact le_trans this (pow_le_pow_right₀ hOneLeZ (by omega))
        _ ≤ E.sc.T := hT
    · exact le_trans hι (le_trans hκ hT)
  ·
    have hcard : Real.log (Fintype.card (ι → ResidueVector E.w.D (E.P ^ r))) =
        Fintype.card ι * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P)) := by
      simp [Fintype.card_pi, ZMod.card, Real.log_pow]
      left
      ring
    rw [hcard]
    calc (Fintype.card ι : ℝ) * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P))
        ≤ E.Z ^ κ * (E.Z ^ 3 * E.Z) := by gcongr
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + 5) := pow_le_pow_right₀ hOneLeZ (by omega)

end ZetaTheory.ZeroDensityData2.ShearCoupling

end
