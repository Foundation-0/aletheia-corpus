/- Reading edition
Shows that the partition element of an injectively decoded pair equals that of the pair
itself. Used to split residue variables into prime-power digits and quotients for Gram
estimates.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics
public import P.AuxiliaryBounds.G.GaloisDigitSplittingQuantitative
public import P.AuxiliaryBounds.C.ConeMassDigitDecomposition
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.PrimeCoordinates.FiniteProbability ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_mod_digit_split (w : Setup2 L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {q : ℕ} [NeZero q] {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (_ : Nonempty Θ) (E : SampleDomain → ZMod ((P : ℕ) ^ n))
      (Q : SampleDomain → Θ) (dec : ZMod ((P : ℕ) ^ n) × Θ → ResidueVector w.D q),
      Function.Injective dec ∧ Uniform2 (pair2 E Q) ∧
        w.nearResidues P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (w.galoisIntegerLift β X) ∧
        prob (fun o => X o ≠ dec (E o, Q o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  let equivUnitFun : ∀ Γ : Type, Γ ≃ (Unit → Γ) := fun Γ =>
    { toFun := fun x _ => x, invFun := fun g => g (), left_inv := fun _ => rfl,
      right_inv := fun g => funext fun u => by cases u; rfl }
  have hNondegUnit : Uniform2 (fun o (_ : Unit) => X o) := nondegenerate_comp_equiv hX (equivUnitFun _)
  obtain ⟨Θ, hF, hD, hN, E, Q, dec, hinj, hEQNondeg, hU, -, hpr⟩ :=
    exists_independent_residue_decoder w (β := β) (σ := Unit) (q := fun _ => q) (X := fun _ => X) hNondegUnit (loc_const ())
      (indep_const_unit hNondegUnit.1) hP (n := n) (fun _ => hm)
  have hUp : Uniform2 (pair2 (E ()) (Q ())) := by
    exact nondegenerate_comp_equiv hU (Equiv.piUnique fun α : Unit => ZMod ((P : ℕ) ^ n) × Θ α)
  refine ⟨Θ (), hF (), hD (), hN (), E (), Q (), dec (), hinj (), hUp, ⟨nondegenerate_fst_of_pair hUp, le_trans (prob_mono ?_) (hpr ())⟩,
    hpr ()⟩
  intro o hNotMem heq
  apply hNotMem
  show E () o = w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (X o))
  rw [heq, hEQNondeg]

theorem partitionElement_injective_decode {K : Type} [Field K] (W : EquivariantModel K) {Γ Γ' Θ : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Θ] [DecidableEq Θ] [Fintype Γ'] [DecidableEq Γ'] (dec : Γ × Θ → Γ') (hDecInj : Function.Injective dec)
    (E : SampleDomain → Γ) (Q : SampleDomain → Θ) :
    partitionValue W (fun o => dec (E o, Q o)) = partitionValue W (pair2 E Q) := by
  refine partitionElement_eq_of_refines (fun o o' h => ?_) (fun o o' h => ?_)
  · have h' : (E o, Q o) = (E o', Q o') := h
    show dec (E o, Q o) = dec (E o', Q o')
    rw [h']
  · exact hDecInj h

theorem Setup2.gram_partition_cone_eq_mass (w : Setup2 L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) {Δ : Type} {Z : SampleDomain → Δ}
    (hIndepPairZ : Indep E Z) : pairing2 (partitionValue (w.A.res P) (pair2 E Z)) (w.toBase5.cone2 P n a E) = ZeroEstimates.Cone.mass2 P n a :=
  w.toBase5.gram_partition_cone_eq_mass P hP ha hE hIndepPairZ

theorem Setup2.VanishingWeights.exists_digit_gram_close (w : Setup2 L) {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc β q a) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n sc.τ E (w.galoisIntegerLift β X) →
      dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n a E) ≤ sc.e) :
    ∃ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n a E) ≤ sc.e ∧
      |pairing2 (partitionValue (w.A.res P) X) (w.toBase5.cone2 P sc.n a E) - totalWeight5 sc.n a| ≤
        (norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.SubFamily := J.supported4 hP
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have he1 := sc.power_bound
  have hTPos : 0 < sc.T := by linarith
  have hτ := sc.eps_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hLoLeP : sc.lo ≤ P := (sc.bounded2 P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hPLeY _
  have hYPowNonneg : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (le_trans hP0 hPLeY) _
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hJHat := J.hat
  have hYPowLeTauQ : sc.Y ^ sc.n ≤ sc.τ * q := by
    have hYPowLeScaled : sc.Y ^ sc.n ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
      have : (1 : ℝ) ≤ 10 * (Fintype.card w.D : ℝ) := by linarith
      nlinarith
    linarith
  have hScaleProp := sc.tLe
  have heTMulLeOne : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hTPos] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one hTPos]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have hPPowLeQ : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, _, _, _, E, auxMap, dec, hinj, hPairNondeg, hApprox, hDecodeBound⟩ := exists_mod_digit_split w (β := β) hSp hX hPPowLeQ
  have hPPowDivQLeTau : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (⟨hApprox.1, le_trans hApprox.2 hPPowDivQLeTau⟩), ?_⟩
  have hSevenLeP : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  have hIndepE : Indep E auxMap := (nondegenerate_pair_iff.mp hPairNondeg).2.2
  have hProjProp := w.gram_partition_cone_eq_mass P hSevenLeP J.toBoundedStep (nondegenerate_fst_of_pair hPairNondeg) hIndepE
  rw [cone_mass_eq_totalWeight w.uniform_zilber_pink_of_reduction P J.toBoundedStep.1 J.supp hLoLeP, ← partitionElement_injective_decode (w.A.res P) dec hinj E auxMap] at hProjProp
  have hLocDec : Loc (fun o => dec (E o, auxMap o)) := hPairNondeg.1.comp dec
  have hcard : Real.log (Fintype.card (ResidueVector w.D q)) ≤ sc.T := by
    rw [w.card_copy_sum]; push_cast; rw [Real.log_pow]; exact J.q_le
  have hEDivTLe : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ hTPos]; nlinarith
  have hEOverTFourthLe : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) hEDivTLe 4
  have hPPowDivQLeHalf : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have hResBound := partition_dist_le_of_disagreement (w.A.res P) hX.1 hLocDec hDecodeBound hPPowDivQLeHalf hcard
  have hErrBound := errorBound_le_two_e_div_T hT he he1 (by positivity) (le_trans hPPowDivQLeTau hScaleProp)
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.toBase5.cone2 P sc.n a E := ⟨_, rfl⟩
  rw [← hc]
  rw [← hc] at hProjProp
  have hnc : norm2 (c) ≤ norm2 (J.Y X) + sc.e := by
    have hDistTri := dist_triangle (c) (w.reduce2 P (J.Y X)) 0
    have hDistLeE : dist (c) (w.reduce2 P (J.Y X)) ≤ sc.e := by
      have h0 := hQ E ⟨hApprox.1, le_trans hApprox.2 hPPowDivQLeTau⟩
      rw [← hc] at h0
      exact (dist_comm _ _).le.trans h0
    have hr : norm2 (w.reduce2 P (J.Y X)) = norm2 (J.Y X) := (w.reduceAt_firstMoment_and_norm hSp (J.Y X)).2
    have hr' : dist (w.reduce2 P (J.Y X)) 0 = norm2 (J.Y X) := hr
    calc norm2 (c) = dist (c) 0 := rfl
      _ ≤ dist (c) (w.reduce2 P (J.Y X)) + dist (w.reduce2 P (J.Y X)) 0 := hDistTri
      _ ≤ sc.e + norm2 (J.Y X) := add_le_add hDistLeE hr'.le
      _ = norm2 (J.Y X) + sc.e := add_comm _ _
  have habs := AuxiliaryTheory.MetricCone.abs_inner_sub_le_norm_mul_dist (c) (partitionValue (w.A.res P) X)
    (partitionValue (w.A.res P) fun o => dec (E o, auxMap o))
  rw [inner_comm (c), inner_comm (c), hProjProp] at habs
  have hdist : dist (partitionValue (w.A.res P) X) (partitionValue (w.A.res P) fun o => dec (E o, auxMap o)) ≤ 4 * sc.e / sc.T := by
    have : 2 * entropyScale ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := hResBound
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have hNormAddENonneg : 0 ≤ norm2 (J.Y X) + sc.e := by have := normOf_nonneg (J.Y X); linarith
  calc _ ≤ norm2 (c) * dist (partitionValue (w.A.res P) X)
        (partitionValue (w.A.res P) fun o => dec (E o, auxMap o)) := habs
    _ ≤ (norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hdist dist_nonneg hNormAddENonneg

end ZeroEstimates.Field.Quantitative2
