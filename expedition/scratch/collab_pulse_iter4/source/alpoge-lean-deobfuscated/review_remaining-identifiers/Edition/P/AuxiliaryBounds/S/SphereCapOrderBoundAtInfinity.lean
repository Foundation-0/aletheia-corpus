/- Reading edition
Uses injective reindexing and preservation of joint nondegeneracy to establish a
quantitative order bound at infinity for the reduced filtration under the stated
hypotheses.
-/

module
public import P.AuxiliaryBounds.S.SphereCapSwapSetup
public import P.AuxiliaryBounds.S.ShiftedModelReductionInvariants
public import P.AuxiliaryBounds.R.ReducedMixtureGramBounds
public import P.AuxiliaryBounds.S.SphereCapOrderBounds
public import P.AuxiliaryBounds.R.RestrictedNondegeneracy
public import P.ZeroEstimates.D.DependentModulusUpdates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.FreshPositionEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

theorem log_one_add_le_sq3 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have hTPos4 : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hTPos4
  push_cast at h2
  nlinarith

theorem nondegenerate_rotate_triple {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {Z : SampleDomain → (A × B) × C} (h : Uniform2 Z) :
    Uniform2 (fun o => ((Z o).2, (Z o).1.1, (Z o).1.2)) := by
  let e : (A × B) × C ≃ C × A × B :=
    { toFun := fun s => (s.2, s.1.1, s.1.2)
      invFun := fun s => ((s.2.1, s.2.2), s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Locality.nondegenerate_comp_equiv h e

theorem nondegenerate_add_function_prod {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [AddGroup A] {Z : SampleDomain → (A × B) × C}
    (h : Uniform2 Z) (f : B → A) : Uniform2 (pair2 (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) := by
  let e : (A × B) × C ≃ (A × C) × B :=
    { toFun := fun s => ((s.1.1 + f s.1.2, s.2), s.1.2)
      invFun := fun s => ((s.1.1 - f s.2, s.2), s.1.2)
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  have h2 : Uniform2 (pair2 (pair2 (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) (fun o => (Z o).1.2)) :=
    Locality.nondegenerate_comp_equiv h e
  exact Locality.nondegenerate_fst_of_pair h2

variable {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

def insertFreshPosition (pos : κ → ν) (α₀ : κ) (y : ν) : Option (Option {α // α ≠ α₀}) → ν :=
  fun β => β.elim y fun β' => β'.elim (pos α₀) fun α => pos α.1

theorem insert_fresh_position_injective {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ} {y : ν} (hy : y ∉ Set.range pos) :
    Function.Injective (insertFreshPosition pos α₀ y) := by
  intro β β' h
  rcases β with _ | _ | a <;> rcases β' with _ | _ | b <;> (try simp only [insertFreshPosition, Option.elim] at h)
  all_goals first
    | rfl
    | exact absurd (Set.mem_range.mpr ⟨_, h.symm⟩) hy
    | exact absurd (Set.mem_range.mpr ⟨_, h⟩) hy
    | exact absurd (hpos h) (Ne.symm b.2)
    | exact absurd (hpos h) a.2
    | exact congrArg (fun z => some (some z)) (Subtype.ext (hpos h))

theorem nondegenerate_split_with_extra_coordinate (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)] {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ}
    {y : ν} (hy : y ∉ Set.range pos) (X : ∀ γ, SampleDomain → ResidueVector D (AlgNumbers γ)) (h : Uniform2 (fun o γ => X γ o)) :
    Uniform2 (fun o => ((X (pos α₀) o, X y o), fun α : {α // α ≠ α₀} => X (pos α.1) o)) := by
  have h1 := ZeroEstimates.Field.Quantitative2.LowerBound.Restrict2.nondegenerate_comp_injective AlgNumbers (insertFreshPosition pos α₀ y) (insert_fresh_position_injective hpos hy) X h
  let e : (∀ β, ResidueVector D (AlgNumbers (insertFreshPosition pos α₀ y β))) ≃
      ((ResidueVector D (AlgNumbers (pos α₀)) × ResidueVector D (AlgNumbers y)) × ∀ α : {α // α ≠ α₀}, ResidueVector D (AlgNumbers (pos α.1))) :=
    { toFun := fun t => ((t (some none), t none), fun α => t (some (some α)))
      invFun := fun s β => match β with
        | none => s.1.2
        | some none => s.1.1
        | some (some α) => s.2 α
      left_inv := fun t => by funext β; rcases β with _ | _ | a <;> rfl
      right_inv := fun _ => rfl }
  exact Locality.nondegenerate_comp_equiv h1 e

end ZeroEstimates.Field.Quantitative2.LowerBound.FreshPositionEstimates

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ShiftedModelComparison.exists_threshold_order_infty_le (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2) (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi'),
    ∀ (automorphism : L ≃ₐ[ℚ] L) (construction3 : ShiftedModelComparison I automorphism) (q : ℕ), 2 * betaScaleIndex sc g ≤ q →
      (w.res p).filtrationDefect construction3.E.cur.D.supportFiltration OnePoint.infty q ≤ construction3.E.thetaError (6 * construction3.E.hThirdOpposite * √sc.T) := by
  obtain ⟨c₂, hc₂⟩ := gram_upper_bound_after_transvection hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF _ w sc g cardBound σ p κ hKappaMem hDegreeNegSum K ν nuData hNuAux AlgNumbers logLevelCount a tolerance2 Λ X x y lo hi pos α₀ lo' hi' I automorphism construction3 q hq
  have hx0 : pos α₀ = x := I.hPosEqX
  subst hx0
  have hHundredLeT : 100 ≤ sc.T := by
    rw [K.T_eq]
    have h := K.cardBound_ge_hundred
    calc (100 : ℝ) ≤ cardBound := h
      _ ≤ cardBound ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
  have hTPos4 : 0 < sc.T := by linarith
  have hC : 1 < Fintype.card construction3.C := by
    have hKerNeTop : RingHom.ker p.1.ι ≠ ⊤ := RingHom.ker_ne_top _
    haveI : Nontrivial (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr hKerNeTop
    have hpos : 0 < Fintype.card construction3.C := Fintype.card_pos_iff.mpr ⟨construction3.D.c₀⟩
    have h1 := construction3.D.card_eq
    haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker p.1.ι)
    omega
  obtain ⟨w₀, hw₀⟩ := Fintype.exists_ne_of_one_lt_card hC construction3.D.c₀
  have hu : p.1.ι (construction3.D.ul w₀) ≠ 0 := by
    intro h0
    have hτ : construction3.E.frame4.τ = σ := construction3.hE.1
    have key : p.1.ι (construction3.E.frame4.τ • construction3.E.ul w₀) = p.1.ι (construction3.E.frame4.τ • construction3.E.ul construction3.E.c₀) := by
      rw [hτ, K.frob, K.frob, construction3.E.ul_base_zero, construction3.hCoeffEq23, h0, map_zero]
    have := construction3.E.inj key
    rw [construction3.hAuxEq5] at this
    exact hw₀ this
  have hh : Real.log (1 + NumberField.house ((construction3.D.ul w₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    FreshPositionEstimates.log_one_add_le_sq3 hHundredLeT (NumberField.house_nonneg _) (construction3.D.houseBound3 w₀)
  have hDX : construction3.D.frame4.X = X (pos α₀) := construction3.hD.2.2.1
  have hDUInrEqX : construction3.D.frame4.U (.inr ()) = X y := construction3.hD.2.2.2.2.2.1
  have hEXEqXPos : construction3.E.frame4.X = X (pos α₀) := construction3.hE.2.2.1
  have hT := FreshPositionEstimates.nondegenerate_split_with_extra_coordinate AlgNumbers I.hPosInjective (α₀ := α₀) I.hYNotInRange X I.exists_uniform_multiplier_of_lifts
  have hUpdatedPairNondegenerate : Uniform2 (fun o => ((fun α : {α // α ≠ α₀} => Function.update X (pos α₀) (construction3.D.shiftedX w₀) (pos α.1) o),
      construction3.D.frame4.X o, construction3.D.Y o)) := by
    have h := FreshPositionEstimates.nondegenerate_rotate_triple hT
    have e1 : ∀ α : {α // α ≠ α₀}, Function.update X (pos α₀) (construction3.D.shiftedX w₀) (pos α.1) = X (pos α.1) :=
      fun α => Function.update_of_ne (I.hPosInjective.ne α.2) _ _
    simp only [e1, CapData.Y, hDX, hDUInrEqX]
    exact h
  have hUpdatedXNondegenerate : Uniform2 (fun t α => Function.update X (pos α₀) (construction3.D.shiftedX w₀) (pos α) t) := by
    have hb := FreshPositionEstimates.nondegenerate_add_function_prod hT
      (fun b => coordReduce (w.galoisConjugateBasis 1) (AlgNumbers (pos α₀)) (construction3.D.ul w₀ * lift2 (w.galoisConjugateBasis 1) b))
    have hShiftedXEq : construction3.D.shiftedX w₀ = fun o => X (pos α₀) o + coordReduce (w.galoisConjugateBasis 1) (AlgNumbers (pos α₀)) (construction3.D.ul w₀ * lift2 (w.galoisConjugateBasis 1) (X y o)) := by
      funext o
      simp only [CapData.shiftedX, CapData.Y, hDX, hDUInrEqX]
      rfl
    have hb' : Uniform2 (pair2 (construction3.D.shiftedX w₀) (ModulusSelection3.outsideOutputs (fun α => X (pos α)) α₀)) := by
      rw [hShiftedXEq]; exact hb
    have h2 := ModulusSelection3.nondegenerate_update_of_injective (fun α => X (pos α)) α₀ hb'
    have hUpdateCompEq := Function.update_comp_eq_of_injective' X I.hPosInjective α₀ (construction3.D.shiftedX w₀)
    have he : (fun t α => Function.update X (pos α₀) (construction3.D.shiftedX w₀) (pos α) t) =
        fun t α => Function.update (fun i => X (pos i)) α₀ (construction3.D.shiftedX w₀) α t := by
      funext t α; exact congrFun (congrFun hUpdateCompEq α) t
    rw [he]; exact h2
  have hus : construction3.shiftedModelPoint w₀ = K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli fun α => I.ok.2 (pos α))
      (fun α => Function.update X (pos α₀) (construction3.D.shiftedX w₀) (pos α)) := construction3.hFamilyOnPositions _ hUpdatedXNondegenerate
  have hfo := hc₂ c ((le_max_left _ _).trans hc) cF w sc g cardBound σ p κ K α₀ (fun α => AlgNumbers (pos α))
    (K.extension_of_admissible_moduli fun α => I.ok.2 (pos α)) I.pos_mem (fun α => Function.update X (pos α₀) (construction3.D.shiftedX w₀) (pos α))
    (AlgNumbers y) construction3.D.frame4.X construction3.D.Y I.hYAdmissible2 (by exact_mod_cast I.ratio) hUpdatedPairNondegenerate (construction3.D.ul w₀) hu hh
    (by show Function.update X (pos α₀) (construction3.D.shiftedX w₀) (pos α₀) = _; rw [Function.update_self]; rfl)
  have hθ : pairing2 (w.restrictValue p (construction3.shiftedModelPoint w₀)) (construction3.E.residuePartitionElement construction3.E.frame4.X) ≤ 6 * construction3.E.hThirdOpposite * √sc.T := by
    rw [hus, hEXEqXPos, ← hDX]
    exact hfo
  have hθ₀ : 0 ≤ 6 * construction3.E.hThirdOpposite * √sc.T := by
    have hTNegNineNonneg := zpow_nonneg hTPos4.le (-9 : ℤ)
    unfold CapData.hThirdOpposite
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hTNegNineNonneg)) (Real.sqrt_nonneg _)
  obtain ⟨V₀, hVZero, hpr, hxn⟩ := construction3.controlled_approx_second_model w₀
  have hMismatchProbLe : prob (fun o => V₀ o ≠ construction3.E.frame4.V none o + construction3.E.ul w₀ * construction3.E.frame4.V (some (.inr ())) o) ≤ sc.τ / 4 := by
    rw [construction3.hCoeffEq23]; exact hpr
  exact construction3.E.order_le_capOrderBound w₀ V₀ hVZero hMismatchProbLe (construction3.shiftedModelPoint w₀) hxn _ hθ₀ hθ q hq

end ZeroEstimates.Field.Quantitative2.LowerBound
