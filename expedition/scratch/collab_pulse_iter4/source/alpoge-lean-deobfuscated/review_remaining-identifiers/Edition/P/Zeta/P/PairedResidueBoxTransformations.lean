/- Reading edition
Defines paired coordinate transformations and carry indicators, proves the rescaled box
map is balanced, and constructs corresponding graded families and weight transfers.
-/

module

public import P.Zeta.P.PairedResidueBoxShears
public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.I.IntegerGridProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

open Classical

variable (w : ZeroEstimates.Setup2)

def HasUniformWeightApproximations (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U zc : ℝ) : Prop :=
  ∀ P : WeightSystem, P.withinBounds m k₀ k₁ →
    (∀ (Q : ℕ) [NeZero Q], lo ≤ Real.log Q → Real.log Q ≤ U → Nonempty (w.VanishingWeights sc Q (P.toBoundedStep h η))) ∧
      ∀ (q : ℕ) [NeZero q], zc ≤ Real.log q → Real.log q ≤ U →
        ∃ ζ : CellStableFamily w sc q (P.toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ

variable {σ : Type} [Fintype σ] [DecidableEq σ]

structure HasLocalProductExpansion (sc : InfiniteDepthScaling) (h η : ℝ) (P : σ → WeightSystem) (q : σ → ℕ) [∀ α, NeZero (q α)] (D R o ε : ℝ) where
  ζ : ∀ α, CellStableFamily w sc (q α) ((P α).toBoundedStep h η)
  good : ∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)
  y : StructuralData w (Box q)
  rat : HasUniformPathApproximation y R D o
  controlled_approx_of_same_point : ControlledApprox y (StructuralData.stack fun α => (ζ α).toStructuralData) (ε * Real.sqrt (Fintype.card σ))

variable {w}

def NestedPowerBound (sc : InfiniteDepthScaling) (h η : ℝ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : StructuralData w (Box q)) (P₁ : σ → WeightSystem)
    (q₁ : σ → ℕ) [∀ α, NeZero (q₁ α)] (δ₁ : ℝ) : Prop :=
  ∀ J : ∀ α, w.VanishingWeights sc (q₁ α) ((P₁ α).toBoundedStep h η),
    Le liftAdd y (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (δ₁ * Real.sqrt (Fintype.card σ))

namespace PairDecomposition

variable {Pl Rest : Type} [Fintype Pl] [DecidableEq Pl] (e : PairDecomposition Pl Rest σ) {q : σ → ℕ}

def auxiliaryIndex2 (v : ℤ) (X : Box q) (π : Pl) : ℤ :=
  (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ)

def shearCarryIndicator (v : ℤ) (X : Box q) : Pl → Fin 2 := fun π => if e.auxiliaryIndex2 v X π = 0 then 0 else 1

def scaledModuli (a : ℕ) (q : σ → ℕ) : σ → ℕ := fun α =>
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then a * q α else q α / a
  | Sum.inr _ => q α

def AdmissibleScale (a : ℕ) (q : σ → ℕ) : Prop := 1 ≤ a ∧ ∀ π, a ∣ q (e.lo π)

def recoveredLowerValue (a : ℕ) (X' : Box (e.scaledModuli a q)) (π : Pl) : ℕ :=
  a * (X' (e.lo π)).val + (X' (e.up π)).val % a

def recoveredUpperValue (a : ℕ) (w : ℤ) (X' : Box (e.scaledModuli a q)) (π : Pl) : ℤ :=
  (((X' (e.up π)).val / a : ℕ) : ℤ) - ((X' (e.lo π)).val : ℤ) - w * (e.recoveredLowerValue a X' π : ℤ)

def ex (a : ℕ) (w : ℤ) (X' : Box (e.scaledModuli a q)) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then ((e.recoveredUpperValue a w X' π : ℤ) : ZMod (q α)) else ((e.recoveredLowerValue a X' π : ℕ) : ZMod (q α))
  | Sum.inr _ => ((X' α).val : ZMod (q α))

theorem card_rescaled_box [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) :
    Fintype.card (Box (e.scaledModuli a q)) = Fintype.card (Box q) := by
  haveI : Fintype Rest := Fintype.ofInjective (fun j => e (Sum.inr j)) fun j j' h => Sum.inr_injective (e.injective h)
  simp only [Box, Fintype.card_pi, ZMod.card]
  rw [← e.prod_comp (fun α => e.scaledModuli a q α), ← e.prod_comp (fun α => q α), Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [scaledModuli, Equiv.symm_apply_apply, Fin.prod_univ_two]
  congr 1
  refine Finset.prod_congr rfl fun π _ => ?_
  have hd : a ∣ q (e (Sum.inl (π, 1))) := ha.2 π
  simp only [show (1 : Fin 2) ≠ 0 from by decide, if_true, if_false]
  rw [mul_comm a, mul_assoc, Nat.mul_div_cancel' hd]

theorem ex_injective [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q)
    (w : ℤ) : Function.Injective (e.ex (q := q) a w) := by
  intro X Y hXY
  have ha0 : 0 < a := ha.1
  have hLoEq : ∀ π, e.scaledModuli a q (e.lo π) = q (e.lo π) / a := fun π => by
    simp [scaledModuli, lo, Equiv.symm_apply_apply]
  have hUpEq : ∀ π, e.scaledModuli a q (e.up π) = a * q (e.up π) := fun π => by
    simp [scaledModuli, up, Equiv.symm_apply_apply]
  have hCoordLt : ∀ (Z : Box (e.scaledModuli a q)) (π : Pl), e.recoveredLowerValue a Z π < q (e.lo π) := fun Z π => by
    have h1 : (Z (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (hLoEq π)
    have h2 : (Z (e.up π)).val % a < a := Nat.mod_lt _ ha0
    have h3 : a * ((Z (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a h1
    have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    simp only [recoveredLowerValue]
    nlinarith
  have hL : ∀ π, e.recoveredLowerValue a X π = e.recoveredLowerValue a Y π := fun π => by
    have h := congrFun hXY (e.lo π)
    have hs : e.symm (e.lo π) = Sum.inl (π, 1) := e.symm_apply_apply _
    simp only [ex, hs, show (1 : Fin 2) ≠ 0 from by decide, if_false] at h
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (hCoordLt X π), ZMod.val_cast_of_lt (hCoordLt Y π)] at h'
  have hPointwise : ∀ π, (X (e.lo π)).val = (Y (e.lo π)).val ∧ (X (e.up π)).val % a = (Y (e.up π)).val % a :=
    fun π => by
      have h := hL π
      simp only [recoveredLowerValue] at h
      have hx : (X (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hy : (Y (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have e1 : (a * (X (e.lo π)).val + (X (e.up π)).val % a) / a = (X (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hx, add_zero]
      have e2 : (a * (Y (e.lo π)).val + (Y (e.up π)).val % a) / a = (Y (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hy, add_zero]
      have hLoValEq : (X (e.lo π)).val = (Y (e.lo π)).val := by rw [← e1, ← e2, h]
      refine ⟨hLoValEq, ?_⟩
      rw [hLoValEq] at h
      omega
  have hU : ∀ π, (X (e.up π)).val = (Y (e.up π)).val := fun π => by
    have h := congrFun hXY (e.up π)
    have hs : e.symm (e.up π) = Sum.inl (π, 0) := e.symm_apply_apply _
    simp only [ex, hs, if_true] at h
    have hLPi := hL π
    obtain ⟨hlo, hUpMod⟩ := hPointwise π
    simp only [recoveredUpperValue, hLPi, hlo, Int.cast_sub] at h
    have h2 : (((X (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) = (((Y (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) := by
      have h3 := sub_left_injective (sub_left_injective h)
      exact_mod_cast h3
    have hXDivLt : (X (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (hUpEq π))
    have hYDivLt : (Y (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (hUpEq π))
    have h4 := congrArg ZMod.val h2
    rw [ZMod.val_cast_of_lt hXDivLt, ZMod.val_cast_of_lt hYDivLt] at h4
    rw [← Nat.div_add_mod (X (e.up π)).val a, ← Nat.div_add_mod (Y (e.up π)).val a, h4, hUpMod]
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact ZMod.val_injective _ (hU π)
    · exact ZMod.val_injective _ (hPointwise π).1
  · have h := congrFun hXY (e (Sum.inr j))
    simp only [ex, Equiv.symm_apply_apply] at h
    have hq : e.scaledModuli a q (e (Sum.inr j)) = q (e (Sum.inr j)) := by simp [scaledModuli, Equiv.symm_apply_apply]
    have hx : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have hy : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have h4 := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy] at h4
    exact ZMod.val_injective _ h4

theorem ex_balanced [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) (w : ℤ) :
    isBalancedMap (e.ex (q := q) a w) := by
  have hb : Function.Bijective (e.ex (q := q) a w) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨e.ex_injective ha w, e.card_rescaled_box ha⟩
  exact AuxiliaryTheory.PrimeCoordinates.uniform_fibers_equiv (Equiv.ofBijective _ hb)

def rescalingCarry (a : ℕ) (w : ℤ) (X' : Box (e.scaledModuli a q)) (π : Pl) : ℤ :=
  ((a : ℤ) * (((e.ex a w X' (e.up π)).val : ℤ) + w * ((e.ex a w X' (e.lo π)).val : ℤ)) +
      ((e.ex a w X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ)) / ((a : ℤ) * q (e.up π))

def rescalingCarryClass (a : ℕ) (w : ℤ) (X' : Box (e.scaledModuli a q)) : Pl → Fin 3 := fun π =>
  if e.rescalingCarry a w X' π = 0 then 0 else if e.rescalingCarry a w X' π = 1 then 1 else 2

def nonLowerPart {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.isLower α then 0 else X α

def maskedBox {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.isLower α then X α else 0

def transformedFamily2 [∀ α, NeZero (q α)] (v : ℤ) (y : StructuralData w (Box q)) : StructuralData w (Box q) :=
  reweight 1 (e.shearCarryIndicator v) (comap2 (e.shearMatrix v) (e.shear_matrix_balanced v) y)

def transformedShearFamily [∀ α, NeZero (q α)] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) (t : ℝ≥0)
    (R : ℕ) {a : ℕ} (ha : e.AdmissibleScale a q) [∀ α, NeZero (e.scaledModuli a q α)] (y : StructuralData w (Box q)) :
    StructuralData w (Box (e.scaledModuli a q)) :=
  doubleReweightAndCut 1 e.nonLowerPart e.maskedBox
    (reweight 1 (e.rescalingCarryClass a wi)
      (comap2 (e.ex a wi) (e.ex_balanced ha wi)
        (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.transformedFamily2 (ν v) y)))

def squareInterp (h η lam : ℝ) (k : ℤ) : ℝ≥0 := Real.toNNReal (h * Real.exp ((k + 1) * η) / lam)

def transferPairedWeights (P : σ → WeightSystem) (f : σ → ℤ → ℕ) (φ : ℤ → ℝ≥0) : σ → WeightSystem := fun α j k =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        (if i = 0 then P α j k - φ k else P α j k + φ k)
      else P α j k
  | Sum.inr _ => P α j k

end PairDecomposition

end ZetaTheory.WeightedStepFiberCompatibility
