/- Reading edition
Shows that subtracting a constant preserves the centered local parameter under a
regularity hypothesis and proves a generated subring lies in the associated local ring.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Arithmetic.G.GeneratedSubringsAndResidueReduction

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V IsLocalRing

namespace LocalParameterTranslation
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem gen_le_compare {U : ValuationSubring L} (hf : f ∈ U) : gen W.toSubring {f} ≤ localizedCoordinateSubring W f U := fun x hx =>
  Subring.subset_closure ⟨f, .inl rfl, hf, 1, one_mem _, map_one _, by
    rw [one_mul]
    exact mem_integralClosureOfGenerator_iff.2 (isIntegral_algebraMap (R := gen W.toSubring {f}) (x := ⟨x, hx⟩))⟩

theorem centered_eq_of_sub_constant [IsAlgClosed K] [hasGraphSizeBound K L] (P : Place2 K L) (a : K) (h : P.1 (f - algebraMap K L a) ≤ 1) :
    centerAt P f = centerAt P (f - algebraMap K L a) := by
  have e : P.ev f = a + P.ev (f - algebraMap K L a) := P.ev_eq_of_residue (by
    rw [map_add, ← sub_sub]
    exact P.valuation_sub_ev_lt_one h)
  rw [centerAt, e, map_add, ← sub_sub]

end LocalParameterTranslation

theorem local_parameter_result_of_basic_data (h : WithFiniteGeneration) : CurveHeightHypotheses.markedLocalData := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hNuSpec i
  obtain ⟨hOneLeITwo, hAlphaAddThreeLe, hV, hb, hs⟩ := h.basic K L W hW
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q ν
  have on := ν.memCover i
  have lw := h.valuationBounds K L W hW f ν.tr
  have lb := lw _ (hb (ν.points9 i)).1
  have hQ : isAboveMarked ν i (Q i) := (ν.centre i).symm
  have only : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b.localizedCoordinateSubring f = markedSubring ν i → b = ν.points9 i := fun b hbCover e =>
    by_contra fun ne => ν.off i (huniq _ b on hbCover e.symm (Ne.symm ne)).1
  have hMarkedSubV : ∀ z ∈ markedSubring ν i, z ∈ (ν.points9 i).1.V ∧ (ν.points9 i).2.1 ((ν.points9 i).1.reduce2 z) ≤ 1 := fun z hz =>
    ((hb _).2 z).2.1.1 (lb.2.2.1 hz)
  have hAboveBounded : ∀ P, isAboveMarked ν i P → ∀ z ∈ markedSubring ν i, P.1 z ≤ 1 ∧ P.ev z ∈ W := fun P e z hz =>
    ((hs P).2 z).2.1.1 ((lw _ (hs P).1).2.2.1 (e.ge hz))
  have small : ∀ P, isAboveMarked ν i P → ∀ z ∈ markedSubring ν i,
      (W.valuation (P.ev z) < 1 ↔ (ν.points9 i).2.1 ((ν.points9 i).1.reduce2 z) < 1) := fun P e z hz =>
    ⟨fun s => (((hb _).2 z).2.2.1 ((((lw _ (hs P).1).2.2.2.2.2.2.2.1 _ (hb _).1).1 e z (e.ge hz)).2
      (((hs P).2 z).2.2.2 ⟨(hAboveBounded P e z hz).1, s⟩))).2,
    fun s => (((hs P).2 z).2.2.1 (((lb.2.2.2.2.2.2.2.1 _ (hs P).1).1 e.symm z hz).2
      (((hb _).2 z).2.2.2 ⟨(hMarkedSubV z hz).1, s⟩))).2⟩
  have hMarkedIff : ∀ z, z ∈ markedSubring ν i ↔ z ∈ (ν.points9 i).1.V ∧ ∀ P : Place2 K L, isAboveMarked ν i P → P.1 z ≤ 1 := fun z =>
    ⟨fun hz => ⟨(hMarkedSubV z hz).1, fun P e => (hAboveBounded P e z hz).1⟩, fun hz =>
      h.locality K L W hW f ν.tr _ (hb (ν.points9 i)).1 ((hb _).2 f).1 z (fun b hbCover e => only b hbCover e ▸ hz.1) hz.2⟩
  obtain ⟨a, a1, o⟩ := hNuSpec.1 (ν.points9 i) (.inr ⟨i, rfl⟩)
  have haMemW : a ∈ W := (W.valuation_le_one_iff _).1 a1.le
  have hDiffValNeZero : (ν.points9 i).1.reduce2 (f - algebraMap K L a) ≠ 0 := fun e => by simp [e, Place2.ord2] at o
  have lt : (ν.points9 i).2.1 ((ν.points9 i).1.reduce2 (f - algebraMap K L a)) < 1 := (Place2.order_pos_iff_valuation_lt_one _ hDiffValNeZero).1 (by omega)
  have hDiffMemV : f - algebraMap K L a ∈ (ν.points9 i).1.V := sub_mem on.1 (((ν.points9 i).1.above a).2 haMemW)
  have fb : f ∈ (ν.points9 i).ring := by
    have := add_mem (((hb _).2 _).2.1.2 ⟨hDiffMemV, lt.le⟩) (((hb (ν.points9 i)).1 a).2 haMemW)
    rwa [sub_add_cancel] at this
  have hAlgebraMapMem : ∀ c ∈ W, algebraMap K L c ∈ markedSubring ν i := fun c hc => LocalParameterTranslation.gen_le_compare fb (algebraMap_mem_gen hc)
  have hfMemMarked : f ∈ markedSubring ν i := LocalParameterTranslation.gen_le_compare fb (mem_gen_of_mem rfl)
  have ce : ∀ P, isAboveMarked ν i P → ∀ z ∈ markedSubring ν i, centerAt P z ∈ markedSubring ν i := fun P e z hz =>
    sub_mem hz (hAlgebraMapMem _ (hAboveBounded P e z hz).2)
  have hSubMem7 := sub_mem hfMemMarked (hAlgebraMapMem a haMemW)
  have red : ∀ P, isAboveMarked ν i P → (ν.points9 i).1.reduce2 (centerAt P f) = (ν.points9 i).1.reduce2 (f - algebraMap K L a) :=
    fun P e => by
      obtain ⟨hCenterEq, hCoeffMemW⟩ := hAboveBounded P e _ hSubMem7
      rw [LocalParameterTranslation.centered_eq_of_sub_constant P a hCenterEq, centerAt, (ν.points9 i).1.reduce_sub5 hDiffMemV (((ν.points9 i).1.above _).2 hCoeffMemW),
        (ν.points9 i).1.reduce_algebraMap3 ⟨_, hCoeffMemW⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 ((small P e _ hSubMem7).2 lt)), map_zero, sub_zero]
  have par := fun P (e : isAboveMarked ν i P) => ((h.residueGluingAndLifting K L W hW f m Q ν).2 _ on (ν.off i) P e).2 _ (ce P e f hfMemMarked)
    (by rw [red P e, o]) (P.valuation_sub_ev_lt_one (hAboveBounded P e f hfMemMarked).1)
  have away : ∀ P, isAboveMarked ν i P → P ≠ Q i → P.1 (centerAt (Q i) f) = 1 := fun P e ne =>
    (hAboveBounded P e _ (ce _ hQ f hfMemMarked)).1.eq_of_not_lt fun s => ne ((par _ hQ).2 P e s)
  refine ⟨⟨(par _ hQ).1, ce _ hQ f hfMemMarked, by rw [red _ hQ, o]⟩, only, hMarkedIff,
    fun P e => ⟨(par P e).1, fun ne => ⟨away P e ne, ?_⟩⟩,
    fun z hz => ⟨(hAboveBounded _ hQ z hz).2, (hMarkedIff _).2 ⟨?_, fun P e => ?_⟩, (hMarkedSubV z hz).2, small _ hQ z hz⟩⟩
  · rintro ⟨j, rfl⟩
    exact ne (congrArg Q (ν.inj (only _ (ν.memCover j) ((ν.centre j).trans e))))
  · rw [← ValuationSubring.valuation_le_one_iff, map_div₀, (ν.points9 i).1.reduce_ne_zero_iff.1 ((red _ hQ).trans_ne hDiffValNeZero),
      div_one, ValuationSubring.valuation_le_one_iff]
    exact (hMarkedSubV _ (ce _ hQ z hz)).1
  · rw [map_div₀]
    by_cases ne : P = Q i
    · subst ne
      have hQParam := (par _ hQ).1
      have u0 : centerAt (Q i) f ≠ 0 := fun e => by simp [e, Place2.ord2] at hQParam
      refine div_le_one_of_le₀ ?_ zero_le
      rw [(Q i).v_eq_sum_V u0, hQParam]
      exact DivisorTheory.lt_one_iff_le_exp_neg_one.1 ((Q i).valuation_sub_ev_lt_one (hAboveBounded _ hQ z hz).1)
    · rw [away P e ne, div_one]
      exact (hAboveBounded P e _ (ce _ hQ z hz)).1

end ArithmeticCore.Pipeline.CurveHeightHypotheses
