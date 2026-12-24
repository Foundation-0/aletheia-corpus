/- Reading edition
Extends a coordinate family by one independent index through a product equivalence and
bounds the reduction distance after an admissible change at one coordinate.
-/

module
public import P.AuxiliaryBounds.R.ResidueLiftPointMap
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.P.PerturbationDataMonotonicity
public import P.AuxiliaryBounds.T.TwoCoordinateProfileReindexing
public import P.AuxiliaryBounds.S.SlotExtensionOfUniformFamilies
public import P.AuxiliaryBounds.C.CapPointPerturbationDistance
public import P.AuxiliaryBounds.B.BoundedConjugateResidueRepresentatives
public import P.AuxiliaryBounds.G.GridScaleBandProfiles
public import P.AuxiliaryBounds.P.PrimePowerBandProfileExtension
public import P.AuxiliaryBounds.M.ModifiedCoordinateIntegerLiftTransfer

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PairingTheory

variable {w : Setup2 L} {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev extendModuliByUnit (N : κ → ℕ) (tailSize : ℕ) : κ ⊕ Unit → ℕ := Sum.elim N fun _ => tailSize

instance instNeZeroExtendedModuli (N : κ → ℕ) [∀ α, NeZero (N α)] (tailSize : ℕ) [NeZero tailSize] : ∀ γ, NeZero (extendModuliByUnit N tailSize γ)
  | .inl α => inferInstanceAs (NeZero (N α))
  | .inr _ => inferInstanceAs (NeZero tailSize)

def coordinateVectors {N : κ → ℕ} {tailSize : ℕ} (coordFamily2 : ∀ α, SampleDomain → ResidueVector w.D (N α)) (Z : SampleDomain → ResidueVector w.D tailSize) :
    ∀ γ, SampleDomain → ResidueVector w.D (extendModuliByUnit N tailSize γ)
  | .inl α => coordFamily2 α
  | .inr _ => Z

def appendCoordinateEquiv (N : κ → ℕ) (tailSize : ℕ) : ((∀ α, ResidueVector w.D (N α)) × ResidueVector w.D tailSize) ≃ ∀ γ, ResidueVector w.D (extendModuliByUnit N tailSize γ) where
  toFun := fun q γ => match γ with
    | .inl α => q.1 α
    | .inr _ => q.2
  invFun := fun f => (fun α => f (.inl α), f (.inr ()))
  left_inv := fun _ => rfl
  right_inv := fun f => by
    funext γ
    cases γ <;> rfl

theorem nondegenerate_append_coordinate {N : κ → ℕ} [∀ α, NeZero (N α)] {tailSize : ℕ} [NeZero tailSize] {coordFamily2 : ∀ α, SampleDomain → ResidueVector w.D (N α)}
    {Z : SampleDomain → ResidueVector w.D tailSize} (h : Uniform2 fun o => ((fun α => coordFamily2 α o), Z o)) : Uniform2 fun o γ => coordinateVectors coordFamily2 Z γ o := by
  have h' := Locality.nondegenerate_comp_equiv h (appendCoordinateEquiv (w := w) N tailSize)
  convert h' using 2 with o
  funext γ
  cases γ <;> rfl

end PairingTheory

theorem dist_reduction_single_update_le (hH : BandApproximantExists L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (α₀ : κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : K.U.IsAdmissibleExtension N)
      (hN' : K.U.IsAdmissibleExtension N'), (∀ α, K.IsAdmissibleModulus2 (N α)) → (∀ α, K.IsAdmissibleModulus2 (N' α)) → (∀ α, α ≠ α₀ → N' α = N α) →
    ∀ (coordFamily2 : ∀ α, SampleDomain → ResidueVector w.D (N α)) (lifts2 : ∀ α, SampleDomain → ResidueVector w.D (N' α)),
      (∀ α, α ≠ α₀ → HEq (lifts2 α) (coordFamily2 α)) →
    ∀ (tailSize : ℕ) [NeZero tailSize] (Z : SampleDomain → ResidueVector w.D tailSize), K.IsAdmissibleModulus2 tailSize → tailSize * K.Γ ≤ 2 * N α₀ →
      Uniform2 (fun o => ((fun α => coordFamily2 α o), Z o)) → Uniform2 (fun o α => lifts2 α o) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      prob (fun o => w.galoisIntegerLift 1 (lifts2 α₀) o ≠ w.galoisIntegerLift 1 (coordFamily2 α₀) o + m * w.galoisIntegerLift 1 Z o) ≤ sc.τ / 4 →
      dist (w.restrictValue p (K.U.sumAdmissibleExtensions N' hN' lifts2)) (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨c₂, hc₂, hR⟩ := exists_shift_data_threshold hH
  refine ⟨c₂, fun c hc cF w sc g cardBound σ p κ _ _ K α₀ N N' _ _ hN hN' hS hS' hNN' coordFamily2 lifts2 hUpdatedFamily tailSize _ Z hZBound hZAux hU hU'
    m hm hLift26 hpr => ?_⟩
  let extendedN : κ ⊕ Unit → ℕ := PairingTheory.extendModuliByUnit N tailSize
  let extendedNPrime : κ ⊕ Unit → ℕ := PairingTheory.extendModuliByUnit N' tailSize
  let X : ∀ γ, SampleDomain → ResidueVector w.D (extendedN γ) := PairingTheory.coordinateVectors coordFamily2 Z
  let X' : ∀ γ, SampleDomain → ResidueVector w.D (extendedNPrime γ) := PairingTheory.coordinateVectors lifts2 Z
  let x : κ ⊕ Unit := .inl α₀
  let y : κ ⊕ Unit := .inr ()
  have hxy : x ≠ y := Sum.inl_ne_inr
  have hX : Uniform2 fun o γ => X γ o := PairingTheory.nondegenerate_append_coordinate hU
  have hFamilyNondegenerate : Uniform2 fun o α => coordFamily2 α o := Locality.nondegenerate_fst_of_pair (E := fun o α => coordFamily2 α o) (E' := Z) hU
  have hXNondegenerate : ∀ γ, Uniform2 (X γ) := (nondegenerate_family_iff.1 hX).1
  have hXPrimeNondegenerate : ∀ γ, Uniform2 (X' γ) := by
    rintro (α | _)
    · exact (nondegenerate_family_iff.1 hU').1 α
    · exact Locality.nondegenerate_snd_of_pair (E := fun o α => coordFamily2 α o) (E' := Z) hU
  have hHundredLeCardBound : (100 : ℝ) ≤ cardBound := K.cardBound_ge_hundred
  have hOneLeT : 1 ≤ sc.T := by
    rw [K.T_eq]
    exact one_le_pow₀ (by linarith)
  have hTPowLeBeta : sc.T ^ c ≤ g.β := K.hGood14.1.2.2.2.1
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta
  have hτ : 0 ≤ sc.τ / 4 := by
    have := le_trans (inv_pos.2 g.beta_pos).le K.hGood14.1.1.2
    positivity
  have hQ : (extendedN y : ℝ) * sc.T ^ c ≤ extendedN x := by
    show (tailSize : ℝ) * sc.T ^ c ≤ N α₀
    have h3 : (100 : ℝ) ^ 3 ≤ cardBound ^ 3 := pow_le_pow_left₀ (by norm_num) hHundredLeCardBound 3
    have hb2 : 1 ≤ g.β ^ 2 := one_le_pow₀ hOneLeBeta
    have h2 : (2 : ℝ) ≤ g.β ^ 2 * cardBound ^ 3 := by nlinarith
    have hΓ : 2 * sc.T ^ c ≤ (K.Γ : ℝ) := by
      have e : (g.β * cardBound) ^ 3 = g.β * (g.β ^ 2 * cardBound ^ 3) := by ring
      have := K.cube_le_gamma
      rw [e] at this
      nlinarith [g.beta_pos]
    have h := (Nat.cast_le (α := ℝ)).2 hZAux
    push_cast at h
    nlinarith [Nat.cast_nonneg (α := ℝ) tailSize, pow_nonneg (le_trans zero_le_one hOneLeT) c]
  have hν : (Fintype.card (κ ⊕ Unit) : ℝ) ≤ cardBound ^ 4 + 2 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    push_cast
    have := K.card
    have : cardBound ≤ cardBound ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hK : K.IsAdmissibleProfileFamily extendedN _ := PrimePowerBandProfiles.extended_band_family_of_prime_powers K extendedN (by rintro (α | _); exacts [hS α, hZBound])
  have hK' : K.IsAdmissibleProfileFamily extendedNPrime _ := PrimePowerBandProfiles.extended_band_family_of_prime_powers K extendedNPrime (by rintro (α | _); exacts [hS' α, hZBound])
  obtain ⟨lo, hi, hlo, hLoLeHi, hhi, hIntervalAux, hDimensionModel⟩ := BandProfiles.nonempty_interval_dimension_model K α₀
  obtain ⟨frame4, hConstruction⟩ := TwoCoordinateReindexing.exists_merge_witness K K.cTwoLeCF (by omega) hK hν hX hxy hQ σ le_rfl
    (le_mul_of_one_le_right g.beta_pos.le (one_le_pow₀ hOneLeT)) (TwoCoordinateReindexing.interlace_of_singleRectangleChange hDimensionModel)
    (TwoCoordinateReindexing.band_gap_bound_of_window hDimensionModel hOneLeT hlo le_rfl (Or.inr rfl)) (TwoCoordinateReindexing.eq_off_of_singleRectangleChange hDimensionModel)
  have hModelConsequence := TwoCoordinateReindexing.window_property_of_activity hConstruction hDimensionModel
  obtain ⟨C, hCf, hCProp, c₀, ul, hUl, hcard, -, hCAux, hinj, hneg, hHouseBound⟩ := BoundedResidueRepresentatives.exists_bounded_residue_reps K
  obtain ⟨D, hD, hF, -⟩ := hR c hc w sc g K.hGood14 _ _ _ _ _ frame4 {σ • m} (by simp) p lo hi hlo hLoLeHi hhi hModelConsequence C
    (by rw [← hcard]; exact hIntervalAux) c₀ ul hUl hcard hCAux (by rw [hConstruction.1]; exact hinj)
    (by rw [hConstruction.1]; exact hneg) hHouseBound
  subst hD
  obtain ⟨Λ, hΛ, -⟩ := K.good (κ ⊕ Unit) extendedN Sum.inl Sum.inl_injective hN
  obtain ⟨Λ', hLambda, -⟩ := K.good (κ ⊕ Unit) extendedNPrime Sum.inl Sum.inl_injective hN'
  have e₀ : Λ.point2 X = K.U.sumAdmissibleExtensions N hN coordFamily2 := hΛ X hFamilyNondegenerate
  have e₁ : Λ'.point2 X' = K.U.sumAdmissibleExtensions N' hN' lifts2 := hLambda X' hU'
  have hx := TwoCoordinateReindexing.good_combined_point_update K hK hX hConstruction Λ (X x) (hXNondegenerate x)
  rw [Function.update_eq_self] at hx
  have hx' := CoordinateLiftTransfer.transfer_to_modified_coordinate_family K hK hX hConstruction hK'
    (by rintro (α | _) h; exacts [hNN' α (fun e => h (by rw [e])), rfl]) Λ' X' hXPrimeNondegenerate
    (by rintro (α | _) h; exacts [hUpdatedFamily α (fun e => h (by rw [e])), HEq.rfl])
  have hVn : ∀ o, D.frame4.V none o = w.galoisIntegerLift 1 (coordFamily2 α₀) o := fun o => by
    show w.galoisIntegerLift 1 D.frame4.X o = _
    rw [hConstruction.2.2.1]
    rfl
  have hUnitComponent : ∀ o, D.frame4.V (some (.inr ())) o = w.galoisIntegerLift 1 Z o := fun o => by
    show w.galoisIntegerLift 1 (D.frame4.U (.inr ())) o = _
    rw [hConstruction.2.2.2.2.2.1]
    rfl
  have key := CapPerturbation.local_map_dist_le D m (by rw [hConstruction.1, hF]; exact Finset.mem_singleton_self _)
    (by rw [hConstruction.1]; exact hm) hLift26 (w.galoisIntegerLift 1 (X x)) (w.galoisIntegerLift 1 (X' x)) (by exact (hXNondegenerate x).1.comp fun q => lift2 (w.galoisConjugateBasis 1) q)
    (by exact (hXPrimeNondegenerate x).1.comp fun q => lift2 (w.galoisConjugateBasis 1) q)
    (by
      have hA : ∀ o, ¬ (w.galoisIntegerLift 1 (X x) o ≠ D.frame4.V none o) := fun o h => h (by rw [hVn]; rfl)
      have h0 : prob (fun o => w.galoisIntegerLift 1 (X x) o ≠ D.frame4.V none o) = 0 := Locality.prob_eq_zero hA
      rw [h0]
      exact hτ)
    (by
      refine le_trans (le_of_eq ?_) hpr
      congr 1
      funext o
      rw [hVn, hUnitComponent]
      rfl)
    _ _ hx hx'
  rw [e₀, e₁] at key
  exact key

end ZeroEstimates.Field.Quantitative2.LowerBound
