/- Reading edition
Develops linearity, congruence and Galois transport for integrated degree of filtrations,
identifies the integrated valuation with the first moment, and deduces that the
Galois-summed Gram pairing factors as card D times moments.
-/

module
public import P.AuxiliaryBounds.G.GaloisActionOnFiltrations
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.Auxiliary.I.IntegratedDegreeOfStepFiltrations
public import P.Auxiliary.F.FiniteStepFiltrationStructure
public import P.Auxiliary.I.IntegratedDegreeOfFiltrations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open MeasureTheory

namespace ZeroEstimates.Field.ConjugatePairing.GaloisAveragedGram
open AuxiliaryTheory MetricCone ValuedLattice CompleteValuedLattice

variable {Λ : Type*} [CompleteValuedLattice Λ]

theorem integratedDegree_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Λ → ℝ) (h0 : ∀ i, f i ⊥ = 0)
    {x : Filtration2 Λ} (hx : (Set.range x.step).Finite) :
    Filtration2.integratedDegree (fun S => ∑ i ∈ s, f i S) x = ∑ i ∈ s, Filtration2.integratedDegree (f i) x := by
  have hSumBotZero : (fun S => ∑ i ∈ s, f i S) ⊥ = 0 := by simp [h0]
  rw [FiltrationCost.integratedDegree_eq_integral_of_int (FiltrationCost.integrable_centered_step_of_finite hSumBotZero hx),
    Finset.sum_congr rfl fun i _ => FiltrationCost.integratedDegree_eq_integral_of_int (FiltrationCost.integrable_centered_step_of_finite (h0 i) hx),
    ← integral_finset_sum s fun i _ => FiltrationCost.integrable_centered_step_of_finite (h0 i) hx]
  congr 1
  funext a
  split_ifs <;> simp [Finset.sum_sub_distrib]

theorem integratedDegree_congr_steps {f g : Λ → ℝ} {x : Filtration2 Λ} (hs : ∀ a, f (x.step a) = g (x.step a)) (ht : f ⊤ = g ⊤) :
    Filtration2.integratedDegree f x = Filtration2.integratedDegree g x := by
  unfold Filtration2.integratedDegree
  simp only [hs, ht]

theorem integratedDegree_val_eq_firstMoment (x : Filtration2 Λ) : Filtration2.integratedDegree (fun S => val S) x = x.mean2 := by
  have h := Filtration2.inner_eq_indicator_extension x (Filtration2.indicator2 ⊤)
  simp only [Filtration2.inner_indicator_indicator, inf_top_eq] at h
  rw [← h, inner_comm, Filtration2.inner_indicator_top]

end ZeroEstimates.Field.ConjugatePairing.GaloisAveragedGram

namespace ZeroEstimates.Field.ConjugatePairing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ValuedLattice CompleteValuedLattice

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem integratedDegree_galois_transport (f : h.W.M.Sub Unit → ℝ) (σ : L ≃ₐ[ℚ] L) (u : h.W.M.F) :
    Filtration2.integratedDegree f (h.galoisAction4 σ u) = Filtration2.integratedDegree (fun T => f (h.galoisAct3 σ Unit T)) u := by
  unfold Filtration2.integratedDegree Ext.galoisAction4
  simp only [Filtration2.step_map, OrderHom.coe_mk, h.galoisAction_top σ]
  rfl

theorem val_conj_bot_inf_eq_zero (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub Unit) : val (h.galoisAct3 σ Unit ⊥ ⊓ S) = 0 := by
  refine le_antisymm ((val_mono inf_le_left).trans ?_) (val_nonneg _)
  rw [FiniteRankModel.val_eq_dim, h.dim_galoisTransport, ← FiniteRankModel.val_eq_dim, val_bot]

theorem finsum_gram_conj_eq_card_mul_moments
    (hDisjointGen : ∀ (I J : Finset CoordSlot), Disjoint I J → ∀ (S T : h.W.M.Sub Unit),
      SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F I) Unit S → SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F J) Unit T →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, FiniteRankModel.size2 (S ⊓ h.galoisAct3 σ Unit T) = Fintype.card h.D * FiniteRankModel.size2 S * FiniteRankModel.size2 T)
    (I J : Finset CoordSlot) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.isFiniteBasic y) (hu : h.isFiniteBasic u)
    (hyI : ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F I) Unit (y.step a))
    (hStepGen : ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, pairing2 y (h.galoisAction4 σ u) = Fintype.card h.D * y.mean2 * u.mean2 := by
  classical
  haveI : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨a0, ha0⟩ := RealFiltrations.exists_step_eq_top_of_finite_range hy.1
  obtain ⟨stepIndex, hStepEqTop⟩ := RealFiltrations.exists_step_eq_top_of_finite_range hu.1
  have hGeneratedTopI : SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F I) Unit ⊤ := ha0 ▸ hyI a0
  have hGeneratedTopJ : SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F J) Unit ⊤ := hStepEqTop ▸ hStepGen stepIndex
  have hst : ∀ S T, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F I) Unit S → SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F J) Unit T →
      ∑ σ, val (h.galoisAct3 σ Unit T ⊓ S) = Fintype.card h.D * val S * val T := by
    intro S T hS hT
    rw [Finset.sum_congr rfl fun σ _ => by rw [inf_comm, FiniteRankModel.val_eq_dim], ← finsum_eq_sum_of_fintype,
      FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim]
    exact hDisjointGen I J hIJ S T hS hT
  have inner : ∀ S, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F I) Unit S →
      ∑ σ, Filtration2.integratedDegree (fun T => val (h.galoisAct3 σ Unit T ⊓ S)) u = Fintype.card h.D * val S * u.mean2 := by
    intro S hS
    have key := GaloisAveragedGram.integratedDegree_finset_sum Finset.univ (fun σ T => val (h.galoisAct3 σ Unit T ⊓ S))
      (fun σ => val_conj_bot_inf_eq_zero h σ S) hu.1
    beta_reduce at key
    rw [← key, GaloisAveragedGram.integratedDegree_congr_steps (g := fun T => (Fintype.card h.D * val S) * val T)
      (fun a => hst S _ hS (hStepGen a)) (hst S ⊤ hS hGeneratedTopJ), Filtration2.integratedDegree_const_mul, GaloisAveragedGram.integratedDegree_val_eq_firstMoment]
  have hip : ∀ σ S, pairing2 (Filtration2.indicator2 S) (h.galoisAction4 σ u) = Filtration2.integratedDegree (fun T => val (h.galoisAct3 σ Unit T ⊓ S)) u := by
    intro σ S
    rw [inner_comm, Filtration2.inner_eq_indicator_extension, integratedDegree_galois_transport]
    simp only [Filtration2.inner_indicator_indicator]
  have hInfBotValZero : ∀ σ, Filtration2.integratedDegree (fun T => val (h.galoisAct3 σ Unit T ⊓ (⊥ : h.W.M.Sub Unit))) u = 0 := by
    intro σ
    simp [Filtration2.integratedDegree, val_bot]
  rw [Finset.sum_congr rfl fun σ _ => Filtration2.inner_eq_indicator_extension y (h.galoisAction4 σ u)]
  simp_rw [hip]
  have key := GaloisAveragedGram.integratedDegree_finset_sum Finset.univ
    (fun σ S => Filtration2.integratedDegree (fun T => val (h.galoisAct3 σ Unit T ⊓ S)) u) hInfBotValZero hy.1
  beta_reduce at key
  rw [← key, GaloisAveragedGram.integratedDegree_congr_steps (g := fun S => (Fintype.card h.D * u.mean2) * val S)
    (fun a => by rw [inner _ (hyI a)]; ring) (by rw [inner _ hGeneratedTopI]; ring),
    Filtration2.integratedDegree_const_mul, GaloisAveragedGram.integratedDegree_val_eq_firstMoment]
  ring

end ZeroEstimates.Field.ConjugatePairing
