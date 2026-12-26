/- Reading edition
Expresses modular subtraction as a transvection, bounds the coordinates of the negative
integer lift and proves that subtraction preserves joint nondegeneracy with the second
family.
-/

module

public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.D.DominatedProfileSignedShiftStability
public import P.Zeta.M.ModularVectorCouplingsAndTranslations
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.ZeroEstimates.G.GaloisIntegerLiftBounds
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Moduli

theorem card_div_upsilon_le (E : ZeroDensityData2 L) (hc : 1 ≤ E.depth6) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ≤ E.sc.τ / 8 := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hInvBetaLeTau : E.g.β⁻¹ ≤ E.sc.τ := E.width_params_exist.1.1.2
  have hTPowLeBeta : E.sc.T ^ E.depth6 ≤ E.g.β := E.width_params_exist.1.2.2.2.1
  have hBetaTPowLeLo : (E.g.β * E.sc.T) ^ E.depth6 ≤ E.sc.lo := E.width_params_exist.1.2.2.2.2.1
  have hOneLeBeta : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hTPowLeBeta
  have hBetaTLeLo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hBetaTPowLeLo
  have hLoSqLeUpsilon : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hLoLower
    unfold ZeroDensityData2.Υ
    push_cast
    exact this
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.primeBound) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have hBetaPos : 0 < E.g.β := by linarith
  have hTauNonneg : 0 ≤ E.sc.τ := le_trans (inv_pos.2 hBetaPos).le hInvBetaLeTau
  have hlo : 0 < E.sc.lo := by nlinarith
  have hUpsilonPos : (0 : ℝ) < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) hLoSqLeUpsilon
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * (E.Υ : ℝ) :=
    mul_le_mul hInvBetaLeTau (le_trans (pow_le_pow_left₀ (by positivity) hBetaTLeLo 2) hLoSqLeUpsilon) (by positivity) hTauNonneg
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = (E.g.β⁻¹ * E.g.β) * E.g.β * E.sc.T ^ 2 := by ring
  rw [inv_mul_cancel₀ hBetaPos.ne', one_mul] at h2
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hOneLeBeta
  rw [div_le_div_iff₀ hUpsilonPos (by norm_num)]
  nlinarith

theorem modular_sub_eq_transvection (E : ZeroDensityData2 L) {q q' : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (Y : SampleDomain → ResidueVector E.w.D q') :
    subCastVal X Y = E.w.shiftByIntegralVector 1 X ((fun y => -lift2 (E.w.galoisConjugateBasis 1) y) ∘ Y) := by
  funext o j
  show X o j - (((Y o j).val : ℕ) : ZMod q) =
    X o j + (((E.w.galoisConjugateBasis 1).repr (-lift2 (E.w.galoisConjugateBasis 1) (Y o)) j : ℤ) : ZMod q)
  rw [map_neg, Finsupp.neg_apply, E.w.repr_integerLift2 1]
  push_cast
  ring

theorem max_coord_neg_lift_le (E : ZeroDensityData2 L) {q : ℕ} [NeZero q] (y : ResidueVector E.w.D q) :
    maxCoordAbs (E.w.galoisConjugateBasis 1) (-lift2 (E.w.galoisConjugateBasis 1) y) ≤ q := by
  unfold maxCoordAbs
  refine Finset.sup_le fun j _ => ?_
  rw [map_neg, Finsupp.neg_apply, E.w.repr_integerLift2 1, Int.natAbs_neg, Int.natAbs_natCast]
  exact (ZMod.val_lt _).le

theorem nondegenerate_pair_of_joint {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, SampleDomain → ResidueVector D (q i)} {Y : ∀ i, SampleDomain → ResidueVector D (q' i)}
    (h : Uniform2 (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) (i : ι) : Uniform2 (pair2 (X i) (Y i)) := by
  obtain ⟨hX, hY, hXY⟩ := nondegenerate_pair_iff.1 (show Uniform2 (pair2 (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
  exact nondegenerate_pair_iff.2 ⟨(nondegenerate_family_iff.1 hX).1 i, (nondegenerate_family_iff.1 hY).1 i,
    hXY.mono (fun ω ω' e => congrFun e i) (fun ω ω' e => congrFun e i)⟩

theorem nondegenerate_modular_sub_pair {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, SampleDomain → ResidueVector D (q i)} {Y : ∀ i, SampleDomain → ResidueVector D (q' i)}
    (h : Uniform2 (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) :
    Uniform2 (pair2 (fun ω i => subCastVal (X i) (Y i) ω) (fun ω i => Y i ω)) := by
  have h' := Uniform2.pair_add_function_of_snd (show Uniform2 (pair2 (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
    (fun y i j => -(((y i j).val : ℕ) : ZMod (q i)))
  have e : (fun ω i => subCastVal (X i) (Y i) ω) =
      fun ω => (fun i => X i ω) + (fun y i j => -(((y i j).val : ℕ) : ZMod (q i))) (fun i => Y i ω) := by
    funext ω i j
    simp only [subCastVal, Pi.add_apply, sub_eq_add_neg]
  rw [e]
  exact h'

end Moduli

end ZetaTheory.ZeroDensityData2

end
