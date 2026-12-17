/- Reading edition
Relates integer lifts under negation, bounds the exceptional rate of zero coordinates, and
uses residue preservation to compare transformed gathered sums within 1/Zᵏ.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.A.AffineLiftPartitionStability
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.Zeta.N.NegativeLiftNondegeneracyAndCarryError
public import P.Zeta.P.PairExtensionNondegeneracyLemmas
public import P.Zeta.M.MixedRadixShiftedAssembly

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.NegatedGatherBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.RealizationSystem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem integer_lift_neg_of_coords_ne_zero {D O : Type} [Fintype D] [CommRing O] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (x : D → ZMod q) (hx : ∀ j, x j ≠ 0) :
    lift2 b (-x) = -lift2 b x + ∑ j, (q : ℤ) • b j := by
  simp only [ZeroEstimates.Field.lift2]
  have h : ∀ j, (((-x) j).val : ℤ) = (q : ℤ) - ((x j).val : ℤ) := by
    intro j
    have hNegValEq : ((-x) j).val = q - (x j).val := by
      rw [Pi.neg_apply]
      haveI : NeZero (x j) := ⟨hx j⟩
      exact ZMod.val_neg_of_ne_zero (x j)
    rw [hNegValEq, Nat.cast_sub (ZMod.val_le (x j))]
  simp only [h, sub_smul, Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 800000 in
theorem dist_gather_neg_le {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ} (R : RealizationSystem w sc c B)
    {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (hz : prob (fun o => ∃ j, X o j = 0) ≤ sc.τ / 8) :
    dist (R.evalOrZero a q (fun o => -X o)) (R.evalOrZero a q X) ≤ sc.e * sc.T ^ 2 := by
  have hXZ : Uniform2 (pair2 X (fun _ : SampleDomain => ())) :=
    Locality.nondegenerate_comp_equiv hX (Equiv.prodPUnit (ResidueVector w.D q)).symm
  have hX' : Uniform2 (fun o => -X o) := Locality.nondegenerate_comp_equiv hX (Equiv.neg (ResidueVector w.D q))
  have hU : Uniform2 (fun _ : SampleDomain => ()) := Locality.nondegenerate_snd_of_pair hXZ
  have hH : H (fun _ : SampleDomain => ()) ≤ sc.T ^ 2 := by
    rw [Uniform2.H hU]; simp only [Fintype.card_unit, Nat.cast_one, Real.log_one]; positivity
  have hpr : prob (fun o => w.galoisIntegerLift 1 (fun o => -X o) o ≠ (-1 : 𝓞 L) * w.galoisIntegerLift 1 X o +
      ∑ j, (q : ℤ) • w.galoisConjugateBasis 1 j) ≤ sc.τ / 8 := by
    refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono ?_) hz
    intro o ho
    by_contra hNonzero
    push Not at hNonzero
    apply ho
    change ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (-X o) = -1 * ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (X o) + ∑ j, (q : ℤ) • w.galoisConjugateBasis 1 j
    rw [integer_lift_neg_of_coords_ne_zero (w.galoisConjugateBasis 1) (X o) hNonzero, neg_one_mul]
  have h := R.dist_shift_box_add_partition_le hc ha hq hq hXZ hX' hH (-1) (Or.inr (Or.inl rfl))
    (fun _ : Unit => ∑ j, (q : ℤ) • w.galoisConjugateBasis 1 j) hpr
  simpa only [partitionElement_const, box_zero] using h

theorem zero_coord_exception_rate_le : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ (e : ℕ) (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)),
    Uniform2 X → prob (fun o => ∃ j, X o j = 0) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE e X hX => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.width_params_exist.1
  obtain ⟨-, -, hTPowLeBeta, hBetaAux, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hc1 : 1 ≤ E.depth6 := le_trans (by norm_num) hcR
  have hTLeBeta : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) hTPowLeBeta
  have hBetaPos : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hBetaAux
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hLoLower
    simp only [ZeroDensityData2.Υ, Nat.cast_pow]
    exact this
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.primeBound
    have hPowLe := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have hDataZ : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have hOneLeBetaMulT : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have hBetaTFourthLeUpsilonSq : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans hY
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hOneLeTauMulBeta : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ hBetaPos.le
    rwa [inv_mul_cancel₀ hBetaPos.ne'] at this
  have hPe : 1 ≤ E.P ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
  have hUpsilonSqLeModulus : (E.Υ : ℝ) ^ 2 ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    have : E.Υ ^ 2 ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_left _ hPe
    exact_mod_cast this
  have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
  have hTwoLeModulus : 2 ≤ E.P ^ e * E.Υ ^ 2 := by
    have h4 : (100 : ℝ) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 4]
    have : (2 : ℝ) ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hValOne : (1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  haveI : NeZero (1 : ZMod (E.P ^ e * E.Υ ^ 2)) := ⟨fun h => by rw [h, ZMod.val_zero] at hValOne; exact absurd hValOne (by norm_num)⟩
  have hneg1 : (-1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = E.P ^ e * E.Υ ^ 2 - 1 := by
    rw [ZMod.val_neg_of_ne_zero, hValOne]
  have himp : ∀ o, (∃ j, X o j = 0) →
      ∃ j ∈ (Finset.univ : Finset E.w.D), E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val := by
    rintro o ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hj, zero_sub, hneg1]
  refine (ZeroEstimates.FrameShift.prob_mono10 himp).trans ?_
  refine (ZeroEstimates.Field.PairEstimates2.prob_exists_finset_le_sum _ _).trans ?_
  have hj : ∀ j, prob (fun o => E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val) ≤
      1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    intro j
    have hSubOneNondegenerate : Uniform2 (fun o => X o j - 1) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (E.P ^ e * E.Υ ^ 2)) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have h1 := Uniform2.comp hX (uniform_fibers_surjective_add_hom _ hs)
      have h2 := Locality.nondegenerate_comp_equiv h1 (Equiv.subRight (1 : ZMod (E.P ^ e * E.Υ ^ 2)))
      convert h2 using 1
      funext o
      rfl
    have := ZeroEstimates.FrameShift.prob_le_val_le hSubOneNondegenerate (E.P ^ e * E.Υ ^ 2 - 1)
    rwa [Nat.sub_sub_self (by omega), Nat.cast_one] at this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hUpsilonPos : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast hOneLeUpsilon
  calc (Fintype.card E.w.D : ℝ) * (1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ))
        ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 4) := by
        apply mul_le_mul hd _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) (hBetaTFourthLeUpsilonSq.trans hUpsilonSqLeModulus)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h3 : 8 * (E.g.β * E.sc.T) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 3]
        have h4 : 0 < E.sc.T := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hOneLeTauMulBeta (by positivity : (0:ℝ) ≤ (E.g.β * E.sc.T) ^ 4 / E.g.β)]

theorem nondegenerate_extended_family (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (hReEq4 : r ≤ e)
    (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (H H' : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (hU : Uniform2 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.jointlyNondegenerate (PairExtension.extendPoints (q := fun _ => E.P ^ e) (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X)
      (fun ω j => -X ω j) T) := by
  have h0 : Uniform2 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) :=
    Locality.nondegenerate_fst_of_pair (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU
  have hp := ShiftedAssembly.nondegenerate_add_assembled E r e X Y H T hReEq4 h0
  let f : ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × (ResidueVector E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → ResidueVector E.w.D (E.P ^ e))) ≃
      ResidueVector E.w.D (E.P ^ e * E.Υ ^ 4) × ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → ResidueVector E.w.D (E.P ^ e)) :=
    { toFun := fun p => (p.2.1, -p.1, p.2.2)
      invFun := fun p => (-p.2.1, p.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact PairExtension.nondegenerate_extendFamily E _ _ T (Locality.nondegenerate_comp_equiv hp f)

theorem residue_extended_neg_eq (E : ZeroDensityData2 L) {r e : ℕ} (hReEq4 : r ≤ e) (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2))
    (H' : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (o : SampleDomain) :
    E.upper_companion r (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) o = E.upper_companion r (fun ω j => -X ω j) o := by
  have hPowDvdMulFourth : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ hReEq4) _
  funext j
  conv_lhs => rw [ShearTransform.reduction_apply_eq_nat_cast]
  simp only [ZeroDensityData2.liftWithHighMod]
  rw [PairExtension.nat_cast_val_eq_cast_hom_pow hPowDvdMulFourth, map_natCast]
  push_cast
  rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]

end ZetaTheory.ZeroDensityData2.NegatedGatherBounds

namespace ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem dist_transformed_negated_gathers_le : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : GaloisWeightFamily L) (b : ι → GaloisWeightFamily L)
      (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
      (H H' : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.SizeParams m s₀ (E.P ^ e) → E.SizeParams m s₀ (E.P ^ e * E.Υ ^ 2) → E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.SizeParams m (b z) (E.P ^ e)) →
      E.liftStable m r (E.Z ^ k')⁻¹ s₀ → E.liftStable m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.liftStable m r (E.Z ^ k')⁻¹ (b z)) →
      E.AdmissibleModulus m r (E.P ^ e) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 4) →
      Uniform2 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.evalOrZero s₀ _ (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T))
          (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.evalOrZero s₀ _ X ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hConstantsSpec⟩ := ZeroDensityData2.dist_mapRefl_gatheredSum_of_agree (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, hz⟩ := NegatedGatherBounds.zero_coord_exception_rate_le (L := L)
  obtain ⟨c₃, he⟩ := PerturbationTransfer.error_mul_T_sq_le_inv_pow (L := L) (k + 1)
  refine ⟨k', max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hcard _ hReEq4 _ hF0 hParams4 _ hSize9
    hF2 hSizePos2 hR1 hRb hS hFourthPower2 hU => ?_⟩
  have hc : 1 ≤ E.depth6 := le_trans (by omega) hE.1
  have hModulusCondition : E.SizeParams m s₀ (E.P ^ e * E.Υ ^ 4) := ⟨hF0.1, hF0.2.1, hF0.2.2.1, hF0.2.2.2.1, hSize9.2.2.2.2⟩
  have hS2 : E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 2) := PairExtension.admissible_modulus_mul_upsilon_sq E hS hFourthPower2
  have hJ1 := PairExtension.nondegenerate_extend_paired_family E hReEq4 X Y H H' T hU
  have hJ2 := NegatedGatherBounds.nondegenerate_extended_family E hReEq4 X Y H H' T hU
  have hSizeAll : ∀ i, E.SizeParams m (PairExtension.prependTwoProfiles s₁ s₀ b i)
      (PairExtension.prependTwoModuli (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact hSize9
    · exact hModulusCondition
    · exact hF2 z
  have hSizeAll2 : ∀ i, E.SizeParams m (PairExtension.prependTwoProfiles s₁ s₀ b i)
      (PairExtension.prependTwoModuli (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact hSize9
    · exact hParams4
    · exact hF2 z
  have h1 : dist (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.evalOrZero s₀ _ (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T))
      (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.evalOrZero s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [PairExtension.gather_pair_add_family_eq_extend E m s₁ s₀ b _ _ _ _ _ T hSizeAll hJ1, PairExtension.gather_pair_add_family_eq_extend E m s₁ s₀ b _ _ _ _ _ T hSizeAll2 hJ2]
    refine hConstantsSpec E (hE.mono (by omega)) m r _ _ _ _ _ (PairExtension.card_le_pow_two_of_fixed_squares E hcard) hSizeAll hSizeAll2 ?_ ?_ ?_ hJ1 hJ2 ?_
    · rintro (_ | _ | z)
      · exact hR1
      · exact hSizePos2
      · exact hRb z
    · rintro (_ | _ | z)
      · exact hFourthPower2
      · exact hFourthPower2
      · exact hS
    · rintro (_ | _ | z)
      · exact hFourthPower2
      · exact hS2
      · exact hS
    · intro i
      have hτ : 0 < E.sc.τ := E.sc.tauPos
      have h0 : ∀ o, E.upper_companion r (PairExtension.extendPoints (q := fun _ => E.P ^ e)
          (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
          E.upper_companion r (PairExtension.extendPoints (q := fun _ => E.P ^ e) (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o := by
        intro o
        rcases i with _ | _ | z
        · rfl
        · exact NegatedGatherBounds.residue_extended_neg_eq E hReEq4 X H' o
        · rfl
      have hMapFormula : (fun o => E.upper_companion r (PairExtension.extendPoints (q := fun _ => E.P ^ e)
          (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o ≠
          E.upper_companion r (PairExtension.extendPoints (q := fun _ => E.P ^ e) (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o) = fun _ => False := by
        funext o
        simp only [h0 o, ne_eq, not_true_eq_false]
      rw [hMapFormula]
      simp only [prob, Set.ofPred_false, measureReal_empty]
      linarith
  have hX : Uniform2 X := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_fst_of_pair
    (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU)
  have hn := NegatedGatherBounds.dist_gather_neg_le E.ℛ hc (PairExtension.shift_chain_of_integer_lifts E hParams4) hParams4.2.2.2.2 hX
    (hz E (hE.mono (by omega)) e X hX)
  have h2 : dist (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.evalOrZero s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T))
      (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.evalOrZero s₀ _ X ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T)) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S _ _).trans ?_
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hn
  have h3 := he E (hE.mono (by omega))
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hfin : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have hu : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    have hzi : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    nlinarith
  linarith [dist_triangle
    (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.evalOrZero s₀ _ (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T))
    (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.evalOrZero s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T))
    (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.evalOrZero s₀ _ X ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T))]

end ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates

end
