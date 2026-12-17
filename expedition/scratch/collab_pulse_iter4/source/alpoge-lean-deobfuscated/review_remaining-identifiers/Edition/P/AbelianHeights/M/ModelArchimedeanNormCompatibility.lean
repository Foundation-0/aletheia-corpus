/- Reading edition
Identifies the archimedean form norm with model norms, shows fields are finite over
coordinate subfields and finitely generated, establishing compatibility of model norms.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.K.KaehlerTopFormCoordinates
public import P.AbelianHeights.G.GenericExtensionOfModelEvaluations
public import P.AbelianHeights.C.ComplexPolynomialZeroSetsAreNull
public import P.AbelianHeights.A.ArchimedeanSquaredNormScaling
public import P.AbelianHeights.C.CommonRingEnlargementOfModels
public import P.AbelianHeights.T.TopFormModelsFromFiniteGeneration

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Module

namespace ModelNormCompat

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem archimedeanFormNorm_eq_model (m : ImportedTopFormModel L F g) {φ : F} {x : Fin g → F} (hφ : (m.coeff : F) = φ)
    (hx : ∀ j, (m.coord j : F) = x j) (σ : L →+* ℂ) : archimedeanFormNorm σ φ x = m.archSqNorm2 σ := by
  have hR := generic_model_evaluation_extension volume_mv_polynomial_zeros_eq_zero
  have key : ∀ m' : ImportedTopFormModel L F g, (m'.coeff : F) = φ → (∀ j, (m'.coord j : F) = x j) →
      m'.archSqNorm2 σ = m.archSqNorm2 σ := by
    intro m' h₁ h₂
    obtain ⟨n, n', hmn, hc₁, hFirstCoeffEq, hFirstAux5, hc₂, hSecondAux5, heq⟩ := common_ring_enlargement g L F m m'
    rw [hR g L F m n hmn hc₁ hFirstCoeffEq σ, hR g L F m' n' hFirstAux5 hc₂ hSecondAux5 σ]
    refine (hR g L F n n' heq.le (fun j => ?_) ?_ σ).symm
    · rw [← hc₁ j, ← hc₂ j, hx j, h₂ j]
    · rw [← hFirstCoeffEq, ← hSecondAux5, hφ, h₁]
  unfold archimedeanFormNorm
  refine le_antisymm (iInf₂_le m ⟨hφ, hx⟩) (le_iInf₂ fun m' h => (key m' h.1 h.2).ge)

theorem finiteDimensional_adjoin3 (m : ImportedTopFormModel L F g) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))) F := by
  set E := IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))
  haveI : Algebra.IsAlgebraic E F := m.isTranscendenceBasis.isAlgebraic_field
  obtain ⟨S, hS⟩ := m.ringFinitelyGenerated
  have hL : IntermediateField.adjoin L (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    haveI := m.isFractionRing
    have mem : ∀ r : m.ring, (r : F) ∈ IntermediateField.adjoin L (S : Set F) := fun r =>
      IntermediateField.algebra_adjoin_le_adjoin L (S : Set F) (by rw [hS]; exact r.2)
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := m.ring) f
    exact div_mem (mem a) (mem b)
  have hE : IntermediateField.adjoin E (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ IntermediateField.adjoin L (S : Set F) := by rw [hL]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin L (S : Set F) ≤ (IntermediateField.adjoin E (S : Set F)).restrictScalars L :=
      IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin E (S : Set F) hs
    exact hle hf
  have hfin := IntermediateField.finiteDimensional_adjoin (K := E) (S := (S : Set F))
    fun s _ => (Algebra.IsAlgebraic.isAlgebraic s).isIntegral
  rw [hE] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem exists_finite_generators2 {x : Fin g → F} (hx : IsFiniteTranscendenceBasis2 L x) :
    ∃ S : Finset F, IntermediateField.adjoin L (S : Set F) = ⊤ := by
  classical
  set E := IntermediateField.adjoin L (Set.range x)
  haveI : FiniteDimensional E F := hx.2
  let b := Module.finBasis E F
  refine ⟨Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F), ?_⟩
  rw [eq_top_iff]
  intro f _
  set A := IntermediateField.adjoin L ((Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F) : Finset F) : Set F)
  have hEMem : ∀ e : E, (e : F) ∈ A := fun e =>
    IntermediateField.adjoin.mono L (Set.range x) _ (fun y ⟨j, hj⟩ => by simp [← hj]) e.2
  have hbMem : ∀ i, (b i : F) ∈ A := fun i => IntermediateField.subset_adjoin L _ (by simp)
  rw [← b.sum_repr f]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hEMem _) (hbMem i)

end ModelNormCompat

open ModelNormCompat in
public theorem model_norm_compat_holds : archModelStatement := by
  intro L F _ _ _ g
  refine ⟨fun m => ⟨⟨m.isTranscendenceBasis.1, finiteDimensional_adjoin3 m⟩,
    fun σ => archimedeanFormNorm_eq_model m rfl (fun _ => rfl) σ⟩, fun φ x hx hφ => ?_⟩
  obtain ⟨S, hS⟩ := exists_finite_generators2 hx
  obtain ⟨m, hmSpec, hcf⟩ := differential_model_of_finite_generation L F g S hS x φ
    (TopFormCoordinates.isTranscendenceBasis_of_generic_coords hx) hφ
  refine ⟨⟨m, hcf, hmSpec⟩, fun σ c hc => ?_⟩
  rw [archimedeanFormNorm_eq_model m hcf hmSpec σ, ← arch_sq_norm_smul g L F m c hc σ]
  refine archimedeanFormNorm_eq_model (m.smul c hc) ?_ hmSpec σ
  simp [ImportedTopFormModel.smul, hcf]

end ArithmeticCore.AbelianHeights2.Dual
