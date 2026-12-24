/- Reading edition
Bounds the probability that shearing at modulus q differs from shearing at a smaller
modulus q2 followed by lifting, by the coordinate mismatch probability plus |κ|·|D|·q′/q2.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.ZeroEstimates.G.GaloisIntegerLiftBounds
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ShearModulusCompatibility
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prob_shear_reduce_mismatch_le (w : Setup2 L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' q₂ : ℕ} [NeZero q]
    [NeZero q'] [NeZero q₂] (hq₂ : q₂ ≤ q) (X : SampleDomain → ResidueVector w.D q') (inputFamily : κ → SampleDomain → ResidueVector w.D q)
    (lifted3 : κ → SampleDomain → ResidueVector w.D q₂) (hU' : Uniform2 (pair2 X fun o k => lifted3 k o)) :
    prob (fun o => (fun k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o) ≠
             fun k j => (((w.shiftByIntegralVector 1 (lifted3 k) (fun o' => -w.galoisIntegerLift 1 X o') o j).val : ℕ) : ZMod q)) ≤
      prob (fun o => ∃ k j, ((lifted3 k o j).val : ℕ) ≠ (inputFamily k o j).val) +
        Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
  classical
  have hrep : ∀ (t : ResidueVector w.D q') (j : w.D), (w.galoisConjugateBasis 1).repr (-lift2 (w.galoisConjugateBasis 1) t) j = -((t j).val : ℤ) := by
    intro t j
    rw [map_neg, Finsupp.neg_apply, w.repr_integerLift2]
  refine (FiniteProbability.event_measure_le_add_of_imp_or (B := fun o => ∃ k j, ((lifted3 k o j).val : ℕ) ≠ (inputFamily k o j).val)
    (C := fun o => ∃ x ∈ (Finset.univ : Finset (κ × w.D)), (lifted3 x.1 o x.2).val < (X o x.2).val) ?_).trans ?_
  · intro o h1 h2 h
    apply h
    funext k j
    have e1 : (lifted3 k o j).val = (inputFamily k o j).val := by
      by_contra hNonzero
      exact h1 ⟨k, j, hNonzero⟩
    have e2 : (X o j).val ≤ (lifted3 k o j).val := by
      by_contra hlt
      exact h2 ⟨(k, j), Finset.mem_univ _, lt_of_not_ge hlt⟩
    simp only [Setup2.shiftByIntegralVector, Setup2.galoisIntegerLift, shiftByElement, coordReduce, Pi.add_apply, hrep]
    have hy : lifted3 k o j = (((lifted3 k o j).val : ℕ) : ZMod q₂) := (ZMod.natCast_zmod_val _).symm
    have hx : inputFamily k o j = (((lifted3 k o j).val : ℕ) : ZMod q) := by
      rw [e1, ZMod.natCast_zmod_val]
    have h3 : lifted3 k o j + (((-((X o j).val : ℤ)) : ℤ) : ZMod q₂) =
        (((lifted3 k o j).val - (X o j).val : ℕ) : ZMod q₂) := by
      rw [Nat.cast_sub e2]
      conv_lhs => rw [hy]
      push_cast
      ring
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)), hx,
      Nat.cast_sub e2]
    push_cast
    ring
  · gcongr
    refine (IntegerLiftShift.prob_exists_finset_le_sum _ _).trans ?_
    have hp := nondegenerate_pair_iff.1 hU'
    have hProbLtLe : ∀ x : κ × w.D, prob (fun o => (lifted3 x.1 o x.2).val < (X o x.2).val) ≤ (q' : ℝ) / q₂ := by
      intro x
      have hE : Uniform2 fun o => lifted3 x.1 o x.2 :=
        IntegerLiftShift.nondegenerate_coord_family (((nondegenerate_family_iff (E := fun k o => lifted3 k o)).1 hp.2.1).1 x.1) x.2
      have hI : Indep (fun o => lifted3 x.1 o x.2) (fun o => X o x.2) :=
        hp.2.2.symm.mono (fun o o' e => by simp only at e; rw [show lifted3 x.1 o = lifted3 x.1 o' from congrFun e x.1])
          (fun o o' e => by rw [e])
      have hb := FiniteProbability.prob_le_of_card_filter_le2 (E := fun o => lifted3 x.1 o x.2) (Z := fun o => X o x.2) hE hI
        (fun (u : ZMod q') (v : ZMod q₂) => v.val < u.val) (m := q') (fun o => by
          have hsub : (Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card ≤
              (Finset.range (X o x.2).val).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun v hvMem => ?_) (fun v _ v' _ e => ZMod.val_injective _ e)
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hvMem
            simpa using hvMem
          rw [Finset.card_range] at hsub
          have h4 : ((Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card : ℝ) ≤ q' := by
            exact_mod_cast hsub.trans (ZMod.val_lt _).le
          convert h4)
      rwa [ZMod.card] at hb
    calc ∑ x ∈ (Finset.univ : Finset (κ × w.D)), prob (fun o => (lifted3 x.1 o x.2).val < (X o x.2).val)
        ≤ ∑ _x ∈ (Finset.univ : Finset (κ × w.D)), (q' : ℝ) / q₂ := Finset.sum_le_sum fun x _ => hProbLtLe x
      _ = Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        ring

end ZetaTheory.RealizationSystem.ShearModulusCompatibility
