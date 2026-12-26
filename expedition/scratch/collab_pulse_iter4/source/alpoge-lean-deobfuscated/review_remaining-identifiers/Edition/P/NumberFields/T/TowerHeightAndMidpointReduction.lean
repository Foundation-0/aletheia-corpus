/- Reading edition
Derive a midpoint pairing bound from approximate invariance and bound c R
log(2R) by 2 c R². The tower-height and weighted-filtration arguments use
these estimates to control the value and construct frame evaluation data.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2
import P.Arithmetic.I.IndependentApproximationAndNearFixednessPart2
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.M.MetricConeInnerProductsAndAddition

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace RenamedShearBound

theorem is_unit_prime_cast_zmod_prime_pow {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hQNeP : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hQNeP)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end RenamedShearBound

theorem layered_shear_renaming_reduction : chainShearConsequence := by
  intro hMost hInitApp hInput hMainApp A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hEmbedding, -, -, -, hComponentSpec, -, -, -, -, -, -, -, -, -, -, -, -, scaleBound, hComponent,
    -, -, -, -, offsetBound3, -, hLowerBound35, -⟩ := witt_coordinate_laws
  have hAux : HasBoundedFibers.IndependentApproximation := HasBoundedFibers.isWindowWeight.PrimePowerApproximation.exists_indep_modular_approximation witt_coordinate_laws
  have hInit := hInitApp K dep τ hN hS
  have sl := hInput K dep τ hN hS
  have hπ : 0 < K.π := hN.piBound2.1
  let e₀ : IsPlaneNorm dep × K.C ↪ LayeredIndex K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have hZero : JointLawApproximation (R.Z ∘ e₀) (K.shiftedHeight (budget K dep ∘ Sum.inr)) 0 :=
    hEmbedding R.Z (K.shiftedHeight (budget K dep)) 0 R.hCoordFamily e₀
  have hSizeBound47 := ((hMainApp K hN).2 (R.Z ∘ e₀) (budget K dep ∘ Sum.inr) hZero hInit.card.2.2).1
    (fun α => (hInit.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : IsPlaneNorm dep × K.C → IntegerObservable := fun β ω => map_mem2 (hSumEstimate4 (chainPowerSum K dep τ u)) R.Z (base_proof K dep τ β.1, β.2) ω
  have hEst : IsAdapted L (renameFamily2 g R.F) (K.π / 4) :=
    offsetBound3 _ _ _ (hComponentSpec _ _ _ hoff fun (β : IsPlaneNorm dep × K.C) v => v (base_proof K dep τ β.1, β.2))
  change K.S.ForMostGoodPrimes 1 _
  refine (hMost K.S).mono ((hMost K.S).ne q) le_rfl fun P hP hPMost => ?_
  obtain ⟨E₀, hEZero⟩ := hSizeBound47 P hP
  obtain ⟨E, hE, hind⟩ :=
    hAux _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.dependsRight α.1 α.2) R.hDisjoint7 hEZero
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    RenamedShearBound.is_unit_prime_cast_zmod_prime_pow hPMost n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : SignedDigitExpansion dep → (ChainLayerIndex K dep → ℤ) → ℤ := fun β => (sl.integralCoeffs u β).choose
  let Y : PrimeCoordinates.Locality.localConfig R.I → K.C → ChainLayerIndex K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (extend2 R.I c)
  let w : IsPlaneNorm dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ scaledCeiling K τ (G.SignedDigitExpansion.slot α.1.1)
  let s : PrimeCoordinates.Locality.localConfig R.I → IsPlaneNorm dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : PrimeCoordinates.Locality.localConfig R.I →
      (IsPlaneNorm dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (IsPlaneNorm dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := PrimeCoordinates.Indep.uniform_and_indep_fiberwise_equiv hE.1 hind e
  let E₁ : IsPlaneNorm dep × K.C → SampleDomain → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (PrimeCoordinates.restrictTo R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.integralCoeffs u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (PrimeCoordinates.restrictTo R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => PrimeCoordinates.Locality.apply_extend_restrict (R.dependsLeft x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (PrimeCoordinates.restrictTo R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (PrimeCoordinates.restrictTo R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((chainPowerSum K dep τ u (fun α => R.Z (α, I) ω) (base_proof K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (PrimeCoordinates.restrictTo R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have hEOneBound : ModApprox ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have hEOneBoundF : ModApprox ((P.1 : ℕ) ^ n) (renameFamily2 g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    scaleBound _ _ _ E₁ _ (K.π / 4) hEOneBound hEst
  have hloc : ∀ β, Loc (renameFamily2 g R.F β) := fun β => (R.hCoordFamily.1 (base_proof K dep τ β.1, β.2)).rename2 g
  have hInverseComponent := hComponent _ (renameFamily2 g R.F) E₁ _ hEOneBoundF hloc g⁻¹
  have hRenameInv : renameFamily2 g⁻¹ (renameFamily2 g R.F) = R.F := by
    funext β
    change rename2 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hRenameInv] at hInverseComponent
  refine ⟨fun α => rename2 g⁻¹ (E₁ α), hLowerBound35 _ _ _ _ _ hInverseComponent (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => rename2 g ((fun α => rename2 g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change rename2 (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace

namespace FrobeniusValueBound
variable {A : LocalExpansionData} {q : Nat.Primes}
theorem midpoint_pairing_lower_bound (midpoint : BusemannDistance) {c : ℝ} (slotDegree : LocalFiltrationValueLaws A c) {U T : A.M.F} {h : finiteRenamingGroup}
    {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.isFiniteBasic U) (component2 : LocalModels.IsIntegerStep U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * norm2 U.centerByFirstMoment ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2)
    (c₁ : A.B.mapVector q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.mapVector q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.bracket2 q).b T ((A.bracket2 q).centeredLift (μ • U)) - ε * B - 2 * θ * B * norm2 T.centerByFirstMoment ≤
      (A.bracket2 q).b T ((A.bracket2 q).centeredLift ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have hNPos : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * norm2 U.centerByFirstMoment := mul_nonneg μ.2 (normOf_nonneg _)
  have hBNonneg30 : 0 ≤ B := s0.trans hB
  have hNuEquivariant : ∀ y z : A.M.F, (A.bracket2 q).centeredLift (h • y) = h • (A.bracket2 q).centeredLift y ∧
      (A.bracket2 q).b (h • z) (h • (A.bracket2 q).centeredLift y) = (A.bracket2 q).b z ((A.bracket2 q).centeredLift y) :=
          fun y z => A.placeData_actOn q h y z _
  have norm : norm2 (h • U).centerByFirstMoment = norm2 U.centerByFirstMoment := by
    rw [← (A.bracket2 q).dist_centeredLift_origin, ← (A.bracket2 q).dist_centeredLift_origin, (hNuEquivariant U U).1,
        ← _root_.dist_smul h ((A.bracket2 q).centeredLift U),
      (A.height_smul_origin_fixed q h IntegrableChain.o).2]
  have cross : ∀ w Θ : A.M.F, A.isFiniteBasic w → A.isFiniteBasic Θ → LocalModels.IsIntegerStep w R → LocalModels.IsIntegerStep Θ R → norm2 Θ.centerByFirstMoment =
      norm2 U.centerByFirstMoment →
      A.B.mapVector q ((N : ℝ≥0) • w) Θ ≤ η → A.B.localPairingDefect q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 :=
          fun w Θ f f' l l' e hc => by
    refine (slotDegree.cross q w Θ R N μ f f' l l' hNPos).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.bracket2 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.modularAction h) component2 (FiltrationApproximation.isIntegerStep_actOn component2 h) norm c₁)
    (cross (h • U) U (fin.modularAction h) fin (FiltrationApproximation.isIntegerStep_actOn component2 h) component2 rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + norm2 (μ • U).centerByFirstMoment * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by
        ring, Real.sqrt_sq (by positivity), Filtration2.centerByFirstMoment_smul, normOf_smul]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2))
        (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toEquivariantModel.actOn_smul h μ U).symm
  have distBound2 := (abs_le.1 (((A.bracket2 q).centeredLift_bounds T (h • T)).2.2.2.2 ((A.bracket2 q).centeredLift (μ • h • U)) IntegrableChain.o
    ((A.bracket2 q).centeredLift_bounds _ T).2.1 (A.bracket2 q).height_origin)).1
  rw [(A.bracket2 q).busemann_origin, (A.bracket2 q).busemann_origin, (A.bracket2 q).dist_centeredLift_origin, Filtration2.centerByFirstMoment_smul, normOf_smul, norm] at distBound2
  have hScaledPairEq : (A.bracket2 q).b (h • T) ((A.bracket2 q).centeredLift (μ • h • U)) =
      (A.bracket2 q).b T ((A.bracket2 q).centeredLift (μ • U)) := by
    rw [swap, (hNuEquivariant (μ • U) T).1, (hNuEquivariant (μ • U) T).2]
  have prod := mul_le_mul ((Filtration2.dist_centerByFirstMoment_le (L := A.M.Sub Unit) A.mass2 T (h • T)).trans hT) hB s0
      (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) hBNonneg30
  have := mul_le_mul_of_nonneg_left err (normOf_nonneg T.centerByFirstMoment)
  rw [mul_smul, smul_box μ]
  linarith
end FrobeniusValueBound

theorem midpoint_averaging_reduction : frobeniusValueBoundReduction := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, hRSpec⟩ := R.replicate2
  have all := (gram K dep τ hN hS).all
  have hWeightNonneg : 0 ≤ weightDist K.S (initialWeight2 K dep τ) 0 := Real.sqrt_nonneg _
  generalize weightDist K.S (initialWeight2 K dep τ) 0 = g at hRSpec all hWeightNonneg
  have hNAux := hN.qpow_pos
  have hLamPos := hN.eventually_lam_pos
  have hErrorBound := hN.errorBound_pos 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.L_pos
    rw [← hN.Q_pow_thirteen_mul_L]
    ring
  have preliminary_input_proof : 100 * K.invLogPow 60 ≤ K.lam := (hN.hundred_mul_invLogPow_le (by norm_num)).trans_eq ValueContext.Admissible6.invLogPow_zero
  have hLamLeQPow : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left hLamPos.le (hN.one_le_lam_pow 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * norm2 (R.U l).centerByFirstMoment ≤
      m * (g / √2 ^ l + 2 * K.invLogPow 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (hRSpec l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have hThetaPos : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.invLogPow 29) ^ 2 := by
      rw [hB, hθ, ValueContext.Admissible6.invLogPow_eq]
      field_simp
    have h₃ : 100 ≤ K.invLogPow 29 := le_trans (by linarith [hN.one_le_invLogPow (i := 30) (by norm_num)])
      (hN.hundred_mul_invLogPow_le (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.eta_le_one K.S.inv_sq_pos.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.bracket2 q).b T (R.point2 q m) - l * (ε * B + 2 * θ * B * norm2 T.centerByFirstMoment) ≤
      (A.bracket2 q).b T ((A.bracket2 q).centeredLift ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, ReductionData4.point2]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * norm2 (R.U l).centerByFirstMoment ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self hWeightNonneg (root l).1]
      have step := FrobeniusValueBound.midpoint_pairing_lower_bound midpoint K.S.additionLawsExistIff.twist (hRSpec l lt.le).1.1
          (hRSpec l lt.le).1.2.1 hThetaPos
        (hθ ▸ (div_le_one (hN.prime_pow_real_pos 25)).2 (hN.one_le_lam_pow 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2
            (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.bracket2 q).abs_busemann_le T ((A.bracket2 q).centeredLift ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.bracket2 q).dist_centeredLift_origin, Filtration2.centerByFirstMoment_smul, normOf_smul] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.invLogPow 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have hTSpec := normOf_nonneg T.centerByFirstMoment
  have hJ0LeQSq : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have hBNonneg30 : 0 ≤ B := hB ▸ by positivity
  have tot : (A.bracket2 q).b T (R.point2 q m) ≤ m *
      ((K.lam + 2 * K.invLogPow 2) * norm2 T.centerByFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left
        ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) hTSpec
    have h₂ := mul_le_mul_of_nonneg_right hJ0LeQSq (show 0 ≤ ε * B + 2 * θ * B * norm2 T.centerByFirstMoment by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * norm2 T.centerByFirstMoment) =
        m * (2 * K.invLogPow 2 * norm2 T.centerByFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, ValueContext.Admissible6.invLogPow_eq]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have hMLogLeL : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.xs2.1]
  have hErrorBoundTwo := hN.errorBound_pos 2
  have fst : K.L * (K.lam + 2 * K.invLogPow 2) ≤ K.invLogPow 11 * K.J := by
    have h₁ : K.L * K.lam = K.invLogPow 13 * K.J := by rw [← ValueContext.Admissible6.invLogPow_zero, ValueContext.Admissible6.L_mul_invLogPow]
    have h₂ : K.L * K.invLogPow 2 = K.invLogPow 15 * K.J := ValueContext.Admissible6.L_mul_invLogPow 2
    have h₃ := mul_le_mul_of_nonneg_right
        (hN.hundred_mul_invLogPow_le (i := 11) (j := 13) (by norm_num)) hN.j_pos.le
    have h₄ := mul_le_mul_of_nonneg_right
        (hN.hundred_mul_invLogPow_le (i := 11) (j := 15) (by norm_num)) hN.j_pos.le
    have h₅ := mul_pos (hN.errorBound_pos 11) hN.j_pos
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.invLogPow 2) * norm2 T.centerByFirstMoment +
        (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.invLogPow 2) * norm2 T.centerByFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right hMLogLeL (by positivity)
    _ = K.L * (K.lam + 2 * K.invLogPow 2) * norm2 T.centerByFirstMoment + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.Q_pow_thirteen_mul_L]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst hTSpec) le_rfl

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.E (IsAdapted renameFamily2)

namespace TowerHeightBound2

theorem mul_log_two_mul_le_two_mul_sq {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hLogTwoRLe : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left hLogTwoRLe hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

end TowerHeightBound2

theorem tower_height_reduction : valueBoundConsequence := by
  intro lattice hOther A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.bracket2 q).relativeVolume (R.point2 q m) = 0 := ((A.bracket2 q).centeredLift_bounds _ 0).2.1
  have slotDegree := K.S.additionLawsExistIff.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := slotDegree.box q (R.point2 q m) y z K.S.depth5 hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := TowerHeightBound2.mul_log_two_mul_le_two_mul_sq K.S.additionLawsExistIff.nonneg K.S.one_le
    have hSizeLogCost := hK.sizeLogCost
    simp only [IntervalDimensionModel.sizeLogCost] at hSizeLogCost
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, hgSpec⟩ := hg
    have hRenameFix : renameFamily2 g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => PrimeCoordinates.Renaming.rename_eq_of_disjoint hgSpec hdisj.symm (R.dependsLeft x.1 x.2)
    have hRenameRel : IsAdapted (renameFamily2 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [hRenameFix]
      have h0 : IsAdapted (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [IsAdapted, PrimeCoordinates.prob]
      exact h0.trans hK.piBound2.1.le
    have hd := hfix g hRenameRel
    have e1 := (slotDegree.inv q g (g⁻¹ • R.point2 q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (slotDegree.distBound2 q (g⁻¹ • R.point2 q m) (R.point2 q m) ((A.height_smul_origin_fixed q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.point2 q m) (R.point2 q m) = dist (g • R.point2 q m) (R.point2 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hLogQNonneg : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ norm2 y.centerByFirstMoment := dist_nonneg
    have preliminary_input_proof : 0 ≤ K.invLogPow 60 := (hK.errorBound_pos 60).le
    have hThreeMLogQLeJ : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.hundred_mul_pow_le_pow (i := 0) (j := 13) (by norm_num)
      have hL := hK.Q_pow_thirteen_mul_L
      have hLp := hK.L_pos
      have hThreeKLLe : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.xs2.1]
    have hLogQDistLe : Real.log ((q : ℕ) : ℝ) * (norm2 y.centerByFirstMoment * dist (g⁻¹ • R.point2 q m) (R.point2 q m)) ≤
        K.invLogPow 60 * K.J * norm2 y.centerByFirstMoment := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (norm2 y.centerByFirstMoment * dist (g • R.point2 q m) (R.point2 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (norm2 y.centerByFirstMoment * (m * (3 * K.invLogPow 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) hLogQNonneg
        _ = K.invLogPow 60 * norm2 y.centerByFirstMoment * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.invLogPow 60 * norm2 y.centerByFirstMoment * K.J := mul_le_mul_of_nonneg_left hThreeMLogQLeJ (mul_nonneg preliminary_input_proof hn)
        _ = K.invLogPow 60 * K.J * norm2 y.centerByFirstMoment := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := hOther K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.D_nonneg hy.1
    simp only [LocalExpansionData.localFiltrationValue]
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem exists_weighted_expansion_point (hR : layeredChainIndexLaws) (hG : layeredWeightEstimates) (hK' : hasBoundedWittRepresentatives) (hLemma : ValueRepresentation)
    (hB : ProfileRenaming) (hD : representationMetricEstimates) {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : LocalGeodesicModel K dep τ) (hK : K.Std)
    (hS : RectangleRepresentation K dep τ) (s t : SignedDigitExpansion dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.isFiniteBasic y ∧ K.UniformlyBounded y ∧ K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep s t) y (K.invLogPow 60) 100 1 ∧
      A.D y ≤ K.affineHeight2 a.finiteBlockFiltration (G.wt dep s t) + K.invLogPow 60 * K.lam * K.J ∧ norm2 y.centerByFirstMoment ≤ K.Q * K.lam ∧
      A.localFiltrationValue a.q a.Λ y ≤ 2 * K.invLogPow 9 * K.lam * K.J := by
  have hN := hK.num
  have hRAtK := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).weightBound11 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.qpow_pos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.hundred_mul_pow_le_pow (by norm_num)
  obtain ⟨y, hYSpec, hrp, hYBound⟩ := hK' K hK a.F a.finiteBlockFiltration (G.wt dep s t) a.hCoordFamily
    (fun α => (a.size α).1) hRAtK.card.2.2 hsum
  have hSizeBound47 : K.S.StructuralData a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.finiteBlockFiltration a.hCoordFamily hRAtK.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have hDiagonalEstimate := (hD K hN a.F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep s t) (G.wt dep s t) y y (K.invLogPow 60) (K.invLogPow 60)
    100 100 1 1 hSizeBound47 hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.hundred_mul_pow_le_pow_nat (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have hUnitWeightEstimate : K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.invLogPow 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (hLemma K hN a.F (K.indexedBlockRow (IsPlaneNorm dep))).mono _ y _ _ _ _ _ _ hrp (hN.errorBound_antitone (by norm_num))
      (by norm_num) (hN.one_le_Q_pow 10)
  have hYUnitBound := a.auxiliary_structure_of_components 1 s t y one_pos hst hUnitWeightEstimate
  simp only [Nat.cast_one, one_mul] at hYUnitBound
  have hInvLogPowLeLam : K.invLogPow 60 ≤ K.lam := (hN.errorBound_antitone (Nat.zero_le 60)).trans_eq ValueContext.Admissible6.invLogPow_zero
  have hLamLeScaled : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.hundred_le_Q, hN.eventually_lam_pos]
  have hInvLogMulLe : K.invLogPow 60 * K.lam * K.J ≤ K.invLogPow 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.errorBound_antitone (by norm_num)) hN.eventually_lam_pos.le) hN.j_pos.le
  refine ⟨y, hrp.1.1, hYSpec, hrp, hYBound, ?_, ?_⟩
  · have := (abs_le.1 hDiagonalEstimate).2
    linarith
  · unfold LocalExpansionData.localFiltrationValue
    linarith

theorem weighted_filtration_data_construction : frameEvaluationReduction := by
  intro hR hG hK' hLemma hB hD hEstimateInput hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : SignedDigitExpansion dep → ℝ≥0, ∃ y : A.M.F, A.isFiniteBasic y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.UniformlyBounded y ∧ K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep s t) y (K.invLogPow 60) 100 1 ∧
      A.D y ≤ K.affineHeight2 a.finiteBlockFiltration (G.wt dep s t) + K.invLogPow 60 * K.lam * K.J ∧ norm2 y.centerByFirstMoment ≤ K.Q * K.lam ∧
      A.localFiltrationValue a.q a.Λ y ≤ 2 * K.invLogPow 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := exists_weighted_expansion_point hR hG hK' hLemma hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (hEstimateInput K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : SignedDigitExpansion dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.invLogPow 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.invLogPow 4 * K.J) ≤ A.constrainedValue a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.one_le_invLogPow (i := 4) (by norm_num)
      linarith
  choose level2 hPairLeft2 hPairRight3 hTail18 using hl
  exact ⟨⟨x, level2, hxf, hxr, fun s t b => ⟨hPairLeft2 s t b, hPairRight3 s t b⟩, hTail18⟩⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
