/- Reading edition
Combines the distinguished input and auxiliary copies into one indexed family, establishes
the required nondegeneracy properties, and shows that all indexed frame terms have equal
norm.
-/

module
public import P.Zeta.W.WeightedBoxSumCombinations
public import P.Zeta.C.CopyFrameUniformSizeParameters

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameEstimates.CopyFrameInputFamily
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section TargetApproximation

variable {E : ZeroDensityData2 L}

def modulusOf (F : E.CopyFrame) (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance instNeZeroFrameModulus (F : E.CopyFrame) (i : Option (Fin F.M)) : NeZero (modulusOf F i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def digitsOf (F : E.CopyFrame) : ∀ i : Option (Fin F.M), SampleDomain → ResidueVector E.w.D (modulusOf F i)
  | none => F.X
  | some k => F.coords3 k

theorem copy_frame_nondegeneracy (F : E.CopyFrame) :
    Uniform2 F.X ∧ E.jointlyNondegenerate F.coords3 ∧ (∀ k, Uniform2 (E.addLiftedResidues F.X (F.coords3 k))) ∧ E.jointlyNondegenerate (digitsOf F) := by
  have hU := F.exists_uniform_multiplier_of_lifts
  obtain ⟨hX, hXs, -⟩ := (AuxiliaryTheory.PrimeCoordinates.nondegenerate_pair_iff (E := F.X) (E' := fun ω k => F.coords3 k ω)).1 hU
  refine ⟨hX, hXs, fun k => ?_, ?_⟩
  · let e : (ResidueVector E.w.D F.q × (Fin F.M → ResidueVector E.w.D F.q₁)) ≃ (ResidueVector E.w.D F.q × (Fin F.M → ResidueVector E.w.D F.q₁)) :=
      { toFun := fun p => (fun j => p.1 j + (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        invFun := fun p => (fun j => p.1 j - (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := Locality.nondegenerate_comp_equiv hU e
    exact ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_pair_iff (E := E.addLiftedResidues F.X (F.coords3 k)) (E' := fun ω k => F.coords3 k ω)).1 h).1
  · let e : (ResidueVector E.w.D F.q × (Fin F.M → ResidueVector E.w.D F.q₁)) ≃ (∀ i : Option (Fin F.M), ResidueVector E.w.D (modulusOf F i)) :=
      { toFun := fun p i => Option.rec (motive := fun i => ResidueVector E.w.D (modulusOf F i)) p.1 (fun k => p.2 k) i
        invFun := fun f => (f none, fun k => f (some k))
        left_inv := fun p => rfl
        right_inv := fun f => by funext i; cases i <;> rfl }
    have h := Locality.nondegenerate_comp_equiv hU e
    have hCoordFunEq : (fun o i => digitsOf F i o) = fun ω => e (F.X ω, fun k => F.coords3 k ω) := by
      funext o i
      cases i <;> rfl
    show Uniform2 (fun o i => digitsOf F i o)
    rw [hCoordFunEq]
    exact h

end TargetApproximation

theorem copy_term_norm_eq : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, ∀ j, norm2 (F.gatheredCopy j) = F.evalNorm := by
  obtain ⟨witness, h3⟩ := ZetaTheory.ZeroDensityData2.CopyFrameEstimates.UniformSizeParameters.uniform_copy_frame_size_params (L := L)
  refine ⟨witness, fun E hE F j => ?_⟩
  have hSizeParams : E.SizeParams F.m F.c F.q := (h3 E hE F).1 F.c (by simp) F.q (by simp)
  have hFrameParams : ShiftChainCondition E.w E.sc E.depth6 E.B F.m F.c := ⟨hSizeParams.1, hSizeParams.2.1, E.g, E.width_params_exist, E.hAdmit, hSizeParams.2.2.2.1⟩
  obtain ⟨hX, -, hNondegAt, -⟩ := copy_frame_nondegeneracy F
  obtain ⟨g, hg⟩ := AuxiliaryTheory.PrimeCoordinates.Uniform2.conj hX (hNondegAt j)
  unfold CopyFrame.gatheredCopy CopyFrame.evalNorm
  rw [← hg, ← (E.ℛ.eqv hFrameParams hSizeParams.2.2.2.2) g F.X hX]
  have h := EquivariantModel.inner_actOn (A := E.w.W) g (E.ℛ.evalOrZero F.c F.q F.X) (E.ℛ.evalOrZero F.c F.q F.X)
  rw [MetricCone.inner_self, MetricCone.inner_self, ← EquivariantModel.smul_eq_actOn] at h
  exact (pow_left_inj₀ (MetricCone.normOf_nonneg _) (MetricCone.normOf_nonneg _) two_ne_zero).1 h

end ZetaTheory.ZeroDensityData2.CopyFrameEstimates.CopyFrameInputFamily

end
