/- Reading edition
Defines quantitative input bundles, weighted section sets, Wronskian sets, branch ideal
membership, and section pair data, and proves induction, monotonicity and closure lemmas
for spans over the valuation ring.
-/

import P.SurfaceInequalities.V.ValuationBoxStatements
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

structure AuxiliaryInputs : Prop where
  point_bound_inputs : GaloisBasis
  loc : LocalModelInputs
  laurent : LocalData.BoundedParameterExpansion
  gauge : Statements3.CoefficientNormProperties
  localBounds2 : SemistableReduction2.MidValuationCharacterization
  chooseCenter : SemistableReduction2.SplitDataExists
  index_exists : SemistableReduction2.InsertionSkeletonExists
  specialize3 : SemistableReduction2.InsertedModelExists
  specializationData3 : SemistableReduction2.InsertionPreservesReduction
  specializationBound : SemistableReduction2.InsertionPreservesWittWeight
  lift_step2 : SemistableReduction2.InsertionPreservesOrthogonal
  drop : SemistableReduction2.ExistsContractedModel
  rings : ExistsParameterWitness.LocalRingProperties2
  one : ExistsParameterWitness.CompatibleGeneratorBasics
  deg : ExistsParameterWitness.GeneratorDegreeFacts
  mul : ExistsParameterWitness.GeneratorMultiplicativity
  invertible2 : ExistsParameterWitness.FrameGeneratorAndDivisorLift
  exists_common_approximant : ExistsParameterWitness.LocalPatchingExists
  val : Val.BoxEstimates

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

def gaussSupNormUnitBall (n : ℕ) : Set F := {q | q ∈ X.R n 0 ∧ gaussSupNorm X n b q ≤ 1}

def wronskianSet : Set F := {φ | ∃ a ∈ gaussSupNormUnitBall X b 7, ∃ a' ∈ gaussSupNormUnitBall X b 7, φ = a * X.D a' - a' * X.D a}

def setProduct (A B : Set F) : Set F := {φ | ∃ a ∈ A, ∃ a' ∈ B, φ = a * a'}

variable {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S)

def inBranchIdeal (β : S.ComponentPlace) (a : F) : Prop := ∃ a₁ ∈ M.CoordPolynomial β, ∃ a₂ ∈ M.CoordPolynomial β, a = M.par β * a₁ + M.par (S.other4 β) * a₂

def sectionReduction (n : ℕ) (β : S.ComponentPlace) (q : F) : S.K β.1 := M.red β.1 (q * M.gen X β ^ n)

def HasPrescribedBranchOrder (β : S.ComponentPlace) (y : S.K β.1) : Prop := y ≠ 0 ∧ β.2.order3 y = if β ∈ S.nodeSupport2 then 1 else 0

def BranchPairingCondition (S : NodalConfiguration L) (E : Finset S.ComponentPlace) : Prop := E ⊆ S.positiveDegreeBranches ∧ ∀ β ∈ S.positiveDegreeBranches, β ∈ E ↔ S.proximity2 β ∉ E

structure TripleMinorIndex (T : Set S.ι) (l : ℝ) : Prop where
  dropCondition : S.ContractibleComponents T
  two : ∀ i ∈ T, S.val i = 2
  hFixed66 : S.HasNonnegDegrees
  alt : ∀ γ ∈ S.nodeSupport2, γ.1 ∉ T → (S.d γ.1 = 0 ↔ 0 < S.d (S.next T γ).1)
  one : ∀ γ ∈ S.nodeSupport2, ∀ γ' ∈ S.nodeSupport2, γ ≠ γ' → γ.1 = γ'.1 → γ.1 ∉ T → S.d γ.1 = 0 →
    ((S.other4 γ).1 ∈ T ↔ (S.other4 γ').1 ∉ T)
  len : ∀ γ ∈ S.positiveDegreeBranches, if (S.other4 γ).1 ∈ T then l < M.branchLength γ else M.branchLength γ = l

structure BranchLengthData (E : Finset S.ComponentPlace) (μ : Ω) : Prop where
  base23 : S.IsStableDegreeData
  filtration11 : BranchPairingCondition S E
  small : μ ≠ 0 ∧ b μ < 1
  len : ∀ β ∈ E, M.branchLength (S.proximity2 β) = size2 (b μ) ∧ size2 (b μ) < M.branchLength β

structure SectionPairData (E : Finset S.ComponentPlace) (k : ℕ) (s t : F) : Prop where
  mem : s ∈ gaussSupNormUnitBall X b k ∧ t ∈ gaussSupNormUnitBall X b k ∧ s ≠ 0
  node : ∀ β ∈ S.nodeSupport2, inBranchIdeal M β (s * M.gen X β ^ k) ∧ inBranchIdeal M β (t * M.gen X β ^ k)
  long : ∀ β ∈ E, β.2.order3 (sectionReduction X M k β s) = 1 ∧ β.2.OrderAtLeast3 2 (sectionReduction X M k β t)
  short : ∀ β ∈ S.positiveDegreeBranches, β ∉ E → β.2.order3 (sectionReduction X M k β s) = 1 ∧ β.2.order3 (sectionReduction X M k β t) = 1
  smooth : ∀ β ∉ S.nodeSupport2, 0 < S.d β.1 → β.2.val (sectionReduction X M k β s) ≠ 0 ∨ β.2.val (sectionReduction X M k β t) ≠ 0

def MemLocalSectionSpan (β : S.ComponentPlace) (k : ℕ) (s t a : F) : Prop :=
  ∃ u ∈ M.CoordPolynomial β, ∃ v ∈ M.CoordPolynomial β, a = s * M.gen X β ^ k * u + t * M.gen X β ^ k * v

omit [Algebra L Ω] in
theorem mem_congruenceSubspace_iff (P : Finset S.ComponentPlace) (η : F) :
    η ∈ splitQuadraticSections X b M P ↔ η ∈ gaussSupNormUnitBall X b 2 ∧ ∀ β ∈ P, inBranchIdeal M β (η * M.gen X β ^ 2) :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

section MainSection2

variable {b} {A B : Set F}

theorem integral_span_eq_submodule_span (A : Set F) : linearCombinations (valuationReal b) A = Submodule.span b.integer A := by
  ext φ
  rw [SetLike.mem_coe, Submodule.mem_span_set']
  constructor
  · rintro ⟨n, c, q, h, rfl⟩
    exact ⟨n, fun i => ⟨c i, by exact_mod_cast (h i).2⟩, fun i => ⟨q i, (h i).1⟩, rfl⟩
  · rintro ⟨n, c, q, rfl⟩
    exact ⟨n, fun i => c i, fun i => q i, fun i => ⟨(q i).2, by exact_mod_cast (c i).2⟩, rfl⟩

theorem subset_integralSpan {a : F} (h : a ∈ A) : a ∈ linearCombinations (valuationReal b) A := by
  rw [integral_span_eq_submodule_span]; exact Submodule.subset_span h

theorem zero_mem_integral_span : (0 : F) ∈ linearCombinations (valuationReal b) A := by
  rw [integral_span_eq_submodule_span]; exact Submodule.zero_mem _

theorem add_mem_integral_span {a a' : F} (h : a ∈ linearCombinations (valuationReal b) A) (h' : a' ∈ linearCombinations (valuationReal b) A) : a + a' ∈ linearCombinations (valuationReal b) A := by
  rw [integral_span_eq_submodule_span] at *; exact Submodule.add_mem _ h h'

theorem smul_mem_integral_span {a : F} {c : Ω} (hc : b c ≤ 1) (h : a ∈ linearCombinations (valuationReal b) A) : c • a ∈ linearCombinations (valuationReal b) A := by
  rw [integral_span_eq_submodule_span] at *; exact Submodule.smul_mem _ (⟨c, hc⟩ : b.integer) h

theorem sum_mem_integral_span {ι : Type} (s : Finset ι) (a : ι → F) (h : ∀ i ∈ s, a i ∈ linearCombinations (valuationReal b) A) :
    ∑ i ∈ s, a i ∈ linearCombinations (valuationReal b) A := by
  rw [integral_span_eq_submodule_span] at *; exact Submodule.sum_mem _ h

theorem integralSpan_induction (p : F → Prop) (h0 : p 0) (hA : ∀ a ∈ A, p a) (hAdd2 : ∀ a a', p a → p a' → p (a + a'))
    (hs : ∀ (c : Ω) a, b c ≤ 1 → p a → p (c • a)) {a : F} (h : a ∈ linearCombinations (valuationReal b) A) : p a := by
  rw [integral_span_eq_submodule_span] at h
  induction h using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => exact h0
  | add x y _ _ hx hy => exact hAdd2 x y hx hy
  | smul c x _ hx => exact hs c x c.2 hx

theorem map_mem_integral_span (f : F →ₗ[Ω] F) (hf : ∀ a ∈ A, f a ∈ linearCombinations (valuationReal b) B) {a : F} (h : a ∈ linearCombinations (valuationReal b) A) :
    f a ∈ linearCombinations (valuationReal b) B :=
  integralSpan_induction (fun a => f a ∈ linearCombinations (valuationReal b) B) (by simpa using zero_mem_integral_span) hf
    (fun _ _ h h' => by simpa using add_mem_integral_span h h') (fun _ _ hc h => by simpa using smul_mem_integral_span hc h) h

theorem integralSpan_mono_of_subset (hAB : A ⊆ linearCombinations (valuationReal b) B) : linearCombinations (valuationReal b) A ⊆ linearCombinations (valuationReal b) B := fun _ h => map_mem_integral_span .id hAB h

end MainSection2

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
