/- Reading edition
Defines heights on complex tuples as a submodule height plus an average of log norms over
a probability measure on field automorphisms of ℂ, together with equidistribution,
fiber-measure and Northcott-type statements built from them.
-/

import P.AdditionalResults.P.PolarizedDynamicalSystemDefinitions

set_option autoImplicit false
noncomputable section
namespace Bound2.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
abbrev ComplexRingAut := ℂ ≃+* ℂ
instance : MeasurableSpace ComplexRingAut := .comap (fun τ a => τ a) (inferInstance : MeasurableSpace (ℂ → ℂ))
abbrev Place2 (ι : Type) := MvPolynomial ι ℂ
def ht {κ : Type} [Fintype κ] (P : Measure ComplexRingAut) (H : Submodule ℤ ℂ → ℝ) (x : κ → ℂ) : ℝ :=
  H (.span ℤ (Set.range x)) + ∫ τ : ComplexRingAut, Real.log ‖τ ∘ x‖ ∂P
structure HeightStructure where
  P : Measure ComplexRingAut
  hProb2 : IsProbabilityMeasure P
  H : Submodule ℤ ℂ → ℝ
  int : ∀ a, Integrable (fun τ : ComplexRingAut => Real.log ‖τ a‖) P
  mono : ∀ M N, M ≠ ⊥ → N.FG → M ≤ N → H M ≤ H N
  mul : ∀ M N, M ≠ ⊥ → N ≠ ⊥ → M.FG → N.FG → H (M * N) = H M + H N
  pf : ∀ a ≠ 0, ht P H ![a] = 0
abbrev HeightStructure.h (A : HeightStructure) {κ : Type} [Fintype κ] (x : κ → ℂ) : ℝ := ht A.P A.H x
def HeightStructure.FiniteBoundedHeightOnGeneratedSubfields (A : HeightStructure) : Prop := ∀ (c : Finset ℂ) (B : ℝ), {a ∈ Subfield.closure (c : Set ℂ) | A.h ![1, a] ≤ B}.Finite
structure HeightStructureWithFiniteness extends HeightStructure where
  algebraicFinite : toHeightStructure.FiniteBoundedHeightOnGeneratedSubfields

section cmFieldPropertiesProof
variable {ι κ κ' : Type}
def zeroLocus6 (p : Ideal (Place2 ι)) : Set (ι → ℂ) := {x | p ≤ BoundContext.defectIdeal ℂ x}
def ev (s : κ → Place2 ι) (x : ι → ℂ) : κ → ℂ := fun k => eval x (s k)
def slotDegree (τ : ComplexRingAut) (s : κ → Place2 ι) : κ → Place2 ι := fun k => map (τ : ℂ →+* ℂ) (s k)
def conjIdeal (τ : ComplexRingAut) (p : Ideal (Place2 ι)) : Ideal (Place2 ι) := p.map (MvPolynomial.map (τ : ℂ →+* ℂ) : Place2 ι →+* Place2 ι)
def gen (p : Ideal (Place2 ι)) : Filter (ι → ℂ) := ⨅ g ∉ p, 𝓟 {x ∈ zeroLocus6 p | eval x g ≠ 0}
def CoordIndex (p : Ideal (Place2 ι)) (r : ℕ) : Prop := p.IsPrime ∧ Algebra.trdeg ℂ (Place2 ι ⧸ p) = r
abbrev CoordinateRingSubspace (p : Ideal (Place2 ι)) := Submodule ℂ (Place2 ι ⧸ p)
def toFamily2 (p : Ideal (Place2 ι)) (s : κ → Place2 ι) : CoordinateRingSubspace p := .span ℂ (Set.range fun k => Ideal.Quotient.mk p (s k))
def Sub {p : Ideal (Place2 ι)} (B L : CoordinateRingSubspace p) : Prop := ∃ (g : Place2 ι ⧸ p) (N : CoordinateRingSubspace p), g ≠ 0 ∧ N ≠ ⊥ ∧ N.FG ∧ .span ℂ {g} * B * N ≤ L * N
def affineCoordinates4 (ι : Type) : Option ι → Place2 ι := fun o => o.elim 1 X
def HasDominatingPower (p : Ideal (Place2 ι)) (s : κ → Place2 ι) : Prop := ∃ m, Sub (toFamily2 p (affineCoordinates4 ι)) (toFamily2 p s ^ (m + 1))
def HasAsymptoticDegree {p : Ideal (Place2 ι)} (L : CoordinateRingSubspace p) (r δ : ℕ) : Prop := 0 < δ ∧ ∃ b₀ : CoordinateRingSubspace p, b₀.FG ∧ ∀ b : CoordinateRingSubspace p, b.FG → b₀ ≤ b →
  Tendsto (fun e : ℕ => (Module.finrank ℂ ↥(L ^ e * b) : ℝ) * r.factorial / e ^ r) atTop (𝓝 δ)
def parameterFiber {r : ℕ} (p : Ideal (Place2 ι)) (q : Fin (r + 1) → Place2 ι) (t : Fin r → ℂ) : Set (ι → ℂ) :=
  {z ∈ zeroLocus6 p | ev q z 0 ≠ 0 ∧ ∀ i, ev q z i.succ = t i * ev q z 0}
def LevelFunction {r : ℕ} (ν : Measure (Fin r → ℂ)) (c : ℝ) : Prop := IsProbabilityMeasure ν ∧ ν ≪ volume ∧
  (∀ θ : Fin r → ℂ, (∀ i, ‖θ i‖ = 1) → ν.map (θ * ·) = ν) ∧ ∫⁻ t, .ofReal (∑ i, |Real.log ‖t i‖|) ∂ν ≤ .ofReal c ∧ 0 ≤ c
def IsFiberCountingMeasure {r : ℕ} (p : Ideal (Place2 ι)) (q : Fin (r + 1) → Place2 ι) (ν : Measure (Fin r → ℂ)) (δ : ℕ) (m : Measure (ι → ℂ)) : Prop :=
  IsProbabilityMeasure m ∧ ∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ parameterFiber p q t).encard ∂ν
structure PolynomialPairTest (ι : Type) where
  n : ℕ
  a : Fin n → Place2 ι
  b : Fin n → Place2 ι
  t : NNReal
def PolynomialPairTest.at (ψ : PolynomialPairTest ι) (τ : ComplexRingAut) (z : ι → ℂ) : ℝ := Real.log (max ‖ev (slotDegree τ ψ.a) z‖ ‖ev (slotDegree τ ψ.b) z‖) -
  Real.log (max (Real.exp (-ψ.t) * ‖ev (slotDegree τ ψ.a) z‖) ‖ev (slotDegree τ ψ.b) z‖)
def IsBoundedMeasurable2 (χ : ComplexRingAut → ℝ) : Prop := Measurable χ ∧ ∃ C, ∀ τ, |χ τ| ≤ C
abbrev ConjugateMeasureFamily (ι : Type) := ComplexRingAut → Measure (ι → ℂ)
variable (A : HeightStructureWithFiniteness)
def ConjugateMeasureFamily.withinBounds (p : Ideal (Place2 ι)) (m : ConjugateMeasureFamily ι) : Prop := (∀ᵐ τ ∂A.P, IsProbabilityMeasure (m τ) ∧ m τ (zeroLocus6 (conjIdeal τ p))ᶜ = 0) ∧
  (∀ ψ : PolynomialPairTest ι, AEMeasurable (fun τ => ∫ z, ψ.at τ z ∂m τ) A.P) ∧ ∀ g ∉ p, ∀ᵐ τ ∂A.P, m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0
def discrepancyIntegral (m : ConjugateMeasureFamily ι) (χ : ComplexRingAut → ℝ) (ψ : PolynomialPairTest ι) (y : ι → ℂ) : ℝ := ∫ τ, χ τ * (ψ.at τ (τ ∘ y) - ∫ z, ψ.at τ z ∂m τ) ∂A.P
def HasGenericHeightDiscrepancyBound [Fintype κ] (p : Ideal (Place2 ι)) (s : κ → Place2 ι) (η : ℝ) (m : ConjugateMeasureFamily ι) : Prop := m.withinBounds A p ∧
  ∀ n (χ : Fin n → ComplexRingAut → ℝ) (ψ : Fin n → PolynomialPairTest ι), (∀ i, IsBoundedMeasurable2 (χ i)) → ∀ δ > 0, ∃ᶠ y in gen p, A.h (ev s y) - η - δ ≤ ∑ i, discrepancyIntegral A m (χ i) (ψ i) y
def IsEquidistributionLimit (p : Ideal (Place2 ι)) (𝓕 : Filter (ι → ℂ)) (μ : ConjugateMeasureFamily ι) : Prop := μ.withinBounds A p ∧ ∀ χ ψ, IsBoundedMeasurable2 χ → Tendsto (discrepancyIntegral A μ χ ψ) 𝓕 (𝓝 0)
end cmFieldPropertiesProof

structure HomogeneousConeEndomorphism (d : ℕ) where
  κ : Type
  [fin : Fintype κ]
  J : Ideal (Place2 κ)
  F : κ → Place2 κ
  hom : ∀ k, (F k).IsHomogeneous d
  cone : ∀ x ∈ zeroLocus6 J, ∀ c : ℂ, c • x ∈ zeroLocus6 J
  maps : Set.MapsTo (ev F) (zeroLocus6 J) (zeroLocus6 J)
  nz : ∀ x ∈ zeroLocus6 J, ev F x = 0 → x = 0
attribute [instance] HomogeneousConeEndomorphism.fin
section dyn
variable {ι I : Type} [Fintype I] {d : ℕ} (A : HeightStructureWithFiniteness)
def logHeight2 (C : HomogeneousConeEndomorphism d) (x : C.κ → ℂ) : ℝ := limUnder atTop fun l => A.h ((ev C.F)^[l] x) / d ^ l
def inducedMap {κ : Type} [Fintype κ] (F : κ → Place2 κ) (d : ℕ) (z : κ → ℂ) : ℝ := limUnder atTop fun l => Real.log ‖(ev F)^[l] z‖ / d ^ l
def HomogeneousConeEndomorphism.Preperiodic (C : HomogeneousConeEndomorphism d) (x : C.κ → ℂ) : Prop := ∃ a b, a < b ∧ ∃ c : ℂ, (ev C.F)^[b] x = c • (ev C.F)^[a] x
variable (p : Ideal (Place2 ι)) (C : I → HomogeneousConeEndomorphism d) (s : ∀ i, (C i).κ → Place2 ι)
def On2 : Prop := 2 ≤ d ∧ ∀ i, Set.MapsTo (ev (s i)) (zeroLocus6 p) (zeroLocus6 (C i).J) ∧ ∃ k, s i k ∉ p
def scaleChain : Filter (ι → ℂ) := gen p ⊓ ⨅ i, comap (fun x => logHeight2 A (C i) (ev (s i) x)) (𝓝 0)
def toTensor2 (l : ℕ) : (∀ i, (C i).κ) → Place2 ι := fun k => ∏ i, bind₁ (s i) ((bind₁ (C i).F)^[l] (X (k i)))
def HasLocalUniformPotentialApproximation [Fintype ι] (τ : ComplexRingAut) {r : ℕ} (ν : Measure (Fin r → ℂ)) (δ : ℕ) (μ : Measure (ι → ℂ)) : Prop :=
  (∀ g ∉ conjIdeal τ p, μ {z | eval z g = 0} = 0) ∧ ∀ (D : Set (Fin r → ℂ)) (γ : (Fin r → ℂ) → ι → ℂ) L, IsCompact D → LipschitzOnWith L γ D →
    (∀ z ∈ D, γ z ∈ zeroLocus6 (conjIdeal τ p) ∧ ∀ i, ev (slotDegree τ (s i)) (γ z) ≠ 0) → ∃ (q : ℕ → Fin (r + 1) → Place2 ι) (m : ℕ → Measure (ι → ℂ)),
      (∀ l, IsFiberCountingMeasure (conjIdeal τ p) (q l) ν (d ^ (l * r) * δ) (m l) ∧ HasDominatingPower (conjIdeal τ p) (q l) ∧ ∃ c : ℝ, ∀ z ∈ zeroLocus6 (conjIdeal τ p),
        ‖ev (slotDegree τ (toTensor2 C s l)) z‖ ≤ c * ‖ev (q l) z‖ ∧ ‖ev (q l) z‖ ≤ c * ‖ev (slotDegree τ (toTensor2 C s l)) z‖) ∧
      (∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))) ∧
      TendstoUniformlyOn (fun l z => Real.log ‖ev (q l) (γ z)‖ / d ^ l) (fun z => ∑ i, inducedMap (slotDegree τ (C i).F) d (ev (slotDegree τ (s i)) (γ z))) atTop D
def IsAdmissible18 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ∀ i, (C i).κ → Ω) : Prop :=
  On2 (BoundContext.defectIdeal ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C (fun i k => X ⟨i, k⟩) ∧
    (scaleChain A (BoundContext.defectIdeal ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C fun i k => X ⟨i, k⟩).NeBot
end dyn
def HasNaturalDensityZero (S : Set ℕ) : Prop := Tendsto (fun n : ℕ => ((S ∩ Set.Iio n).ncard : ℝ) / n) atTop (𝓝 0)
def mean2 (N : ℕ) (a : ℕ → ℝ) : ℝ := (∑ n ∈ Finset.range N, a n) / N
def isDefinedOverFinset {ι : Type} (c : Finset ℂ) (p : Ideal (Place2 ι)) : Prop := p ≤ .span {g ∈ p | ∀ m, g.coeff m ∈ Subfield.closure (c : Set ℂ)}
def ForAllDimensionData (P : ∀ (ι : Type) [Fintype ι], Ideal (Place2 ι) → ℕ → Prop) : Prop := ∀ (ι : Type) [Fintype ι] p r, CoordIndex p r → P ι p r

def TorusLogIntegrabilityAndCoefficientBound : Prop := ∀ (B : Type) (P : Place2 B), P ≠ 0 → let μ := Measure.infinitePi fun _ : B => (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  let f := fun θ : B → ℝ => ‖eval (fun b => Complex.exp (2 * Real.pi * Complex.I * θ b)) P‖
  (∀ᵐ θ ∂μ, f θ ≠ 0) ∧ Integrable (fun θ => Real.log (f θ)) μ ∧ ∀ m ∈ P.support, Real.log ‖P.coeff m‖ ≤ ∫ θ, Real.log (f θ) ∂μ + Real.log 2 * ∑ b ∈ P.vars, (P.degreeOf b : ℝ)
def ResiduePowerLifting : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] (v : AbsoluteValue F ℝ), IsNonarchimedean v →
  ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (algebraMap F L a) = v a
def IsAeRingHom {F Ω : Type} [Field F] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ) : Prop := (∀ a, Measurable (σ a)) ∧ σ 1 =ᵐ[μ] 1 ∧
  ∀ a b, σ (a + b) =ᵐ[μ] σ a + σ b ∧ σ (a * b) =ᵐ[μ] σ a * σ b
def FieldExtensionTransfer : Prop := ∀ (F L Ω : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ),
  IsAeRingHom μ σ → ∃ σ' : L → Ω → ℂ, IsAeRingHom μ σ' ∧ ∀ a, σ' (algebraMap F L a) =ᵐ[μ] σ a
def RandomEmbeddingLiftsToAutMeasure : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : ℂ → Ω → ℂ), IsAeRingHom μ σ →
  ∃ P : Measure ComplexRingAut, P.map (fun τ a => τ a) = μ.map fun ω a => σ a ω
def HeightBasicProperties : Prop := ∀ (A : HeightStructure) (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ), x ≠ 0 → Integrable (fun τ : ComplexRingAut => Real.log ‖τ ∘ x‖) A.P ∧ 0 ≤ A.h x ∧
  (∀ c : ℂ, c ≠ 0 → A.h (c • x) = A.h x) ∧ (∀ n : ℕ, A.h (x ^ n) = n * A.h x) ∧ (∀ y : κ' → ℂ, y ≠ 0 → A.h (fun k : κ × κ' => x k.1 * y k.2) = A.h x + A.h y) ∧
  (∀ y : κ' → ℂ, y ≠ 0 → Set.range y ⊆ insert 0 (Set.range x) → A.h y ≤ A.h x) ∧
  (∀ a : Matrix κ' κ ℂ, a.mulVec x ≠ 0 → A.h (a.mulVec x) ≤ A.h (fun k : κ' × κ => a k.1 k.2) + A.h x + Real.log (Fintype.card κ)) ∧
  (∀ k, x k ≠ 0 → ∫ τ : ComplexRingAut, (Real.log ‖τ ∘ x‖ - Real.log ‖τ (x k)‖) ∂A.P ≤ A.h x ∧ A.h x ≤ ∑ j, A.h ![x k, x j]) ∧
  ∀ R : ℝ, (∀ k, IsIntegral ℤ (x k) ∧ ∀ τ : ComplexRingAut, ‖τ (x k)‖ ≤ R) → A.h x ≤ Real.log R
def IsFiniteCharacterNonarchimedeanFamily {F I : Type} [Field F] (v : I → AbsoluteValue F ℝ) : Prop := (∀ i, IsNonarchimedean (v i)) ∧ ∀ a ≠ 0, {i | v i a ≠ 1}.Finite
def AbsoluteValueDegreeRepresentation : Prop := ∀ (B F : Type) [Field F] [Algebra (MvPolynomial B ℤ) F] [IsFractionRing (MvPolynomial B ℤ) F] (m : MvPolynomial B ℤ → ℝ),
  (∀ P Q, P ≠ 0 → Q ≠ 0 → m (P * Q) = m P + m Q) → (∀ P ≠ 0, 0 ≤ m P + ∑ᶠ b, (P.degreeOf b : ℝ)) → ∃ (I : Type) (v : I → AbsoluteValue F ℝ), IsFiniteCharacterNonarchimedeanFamily v ∧
    ∀ P ≠ 0, ∑ᶠ i, Real.log (v i (algebraMap _ F P)) = - m P ∧ ∀ Q, IsRelPrime P Q →
      ∑ᶠ i, Real.log (max (v i (algebraMap _ F P)) (v i (algebraMap _ F Q))) = ∑ᶠ b, (max (P.degreeOf b) (Q.degreeOf b) : ℕ)
structure Base where
  F : IntermediateField ℚ ℂ
  alg : Algebra.IsAlgebraic F ℂ
  rat : ∀ a ∈ F, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ ℂ)
  I : Type
  v : I → AbsoluteValue F ℝ
  sum_product_of_injective_placement : IsFiniteCharacterNonarchimedeanFamily v
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  hProb2 : IsProbabilityMeasure μ
  σ : F → Ω → ℂ
  hom : IsAeRingHom μ σ
  pf : ∀ a ≠ 0, Integrable (fun ω => Real.log ‖σ a ω‖) μ ∧ ∑ᶠ i, Real.log (v i a) + ∫ ω, Real.log ‖σ a ω‖ ∂μ = 0
  algebraicFinite : ∀ (c : Finset ℂ) (B : ℝ), {a : F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) (a : ℂ) ∧
    ∑ᶠ i, Real.log (max 1 (v i a)) + ∫ ω, Real.log (max 1 ‖σ a ω‖) ∂μ ≤ B}.Finite
attribute [instance] Base.ms
def RationalFunctionVariableSupport : Prop := ∀ (B : Type) (t : B → ℂ) (S : Set B) (P Q : MvPolynomial B ℤ), AlgebraicIndependent ℚ t → P ≠ 0 → IsRelPrime P Q →
  IsAlgebraic (IntermediateField.adjoin ℚ (t '' S)) (aeval t Q / aeval t P) → ↑P.vars ⊆ S ∧ ↑Q.vars ⊆ S
def BaseExistsOfAuxiliaryFacts : Prop := TorusLogIntegrabilityAndCoefficientBound → AbsoluteValueDegreeRepresentation → RationalFunctionVariableSupport → Nonempty Base
def ExistsInvariantConjugateAveragingMeasure : Prop := ∀ (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], ∃ ν : Measure ComplexRingAut, IsProbabilityMeasure ν ∧ (∀ a ∈ F, ∀ᵐ g ∂ν, g a = a) ∧
  (∀ g : ℂ ≃ₐ[F] ℂ, ν.map g.toRingEquiv.trans = ν) ∧ ∀ (a : ℂ) (f : ℂ → ℝ), ∫ g, f (g a) ∂ν = (((minpoly F a).aroots ℂ).map f).sum / (minpoly F a).natDegree
def SubmoduleHeightConstruction : Prop := ResiduePowerLifting → ExistsInvariantConjugateAveragingMeasure → ∀ b : Base, ∃ H : Submodule ℤ ℂ → ℝ, (∀ M N, M ≠ ⊥ → N.FG → (M ≤ N → H M ≤ H N) ∧ (N ≠ ⊥ → M.FG → H (M * N) = H M + H N)) ∧
  (∀ (g : ℂ ≃ₐ[b.F] ℂ) (S : Set ℂ), S.Finite → H (.span ℤ (g '' S)) = H (.span ℤ S)) ∧
  (∀ a ≠ 0, H (.span ℤ {a}) = (∑ᶠ i, Real.log (b.v i ((minpoly b.F a).coeff 0))) / (minpoly b.F a).natDegree) ∧
  ∀ a : b.F, H (.span ℤ {1, (a : ℂ)}) = ∑ᶠ i, Real.log (max 1 (b.v i a))
def GaloisInvariantMeasureConstruction : Prop := FieldExtensionTransfer → RandomEmbeddingLiftsToAutMeasure → ExistsInvariantConjugateAveragingMeasure → ∀ b : Base, ∃ P : Measure ComplexRingAut, IsProbabilityMeasure P ∧ (∀ g : ℂ ≃ₐ[b.F] ℂ, P.map g.toRingEquiv.trans = P) ∧
  (∀ a : b.F, P.map (fun τ => τ a) = b.μ.map (b.σ a)) ∧ ∀ a, Integrable (fun τ : ComplexRingAut => Real.log ‖τ a‖) P
def NormalizedHeightOfEmbeddingInvariance : Prop := HeightBasicProperties → ∀ (A : HeightStructure) (K : Type) [Field K] [NumberField K] (j : K →+* ℂ), (∀ j' : K →+* ℂ, ∃ g : ComplexRingAut, g ∘ j = j' ∧ A.P.map g.trans = A.P) →
  ∀ n (x : Fin n → K), x ≠ 0 → A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def NorthcottFromAlgebraicFiniteness : Prop := HeightBasicProperties → ∀ (A : HeightStructure) (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], (∀ (g : ℂ ≃ₐ[F] ℂ) a, A.h ![1, g a] = A.h ![1, a]) →
  (∀ (c : Finset ℂ) (B : ℝ), {a ∈ F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) a ∧ A.h ![1, a] ≤ B}.Finite) → A.FiniteBoundedHeightOnGeneratedSubfields
def ExistsNormalizedNumberFieldHeight : Prop := ∃ A : HeightStructureWithFiniteness, ∀ (K : Type) [Field K] [NumberField K] (j : K →+* ℂ) n (x : Fin n → K), x ≠ 0 →
  A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def HeightSystemExistenceAssembly : Prop := Nonempty Base → ResiduePowerLifting → FieldExtensionTransfer → RandomEmbeddingLiftsToAutMeasure → ExistsInvariantConjugateAveragingMeasure → HeightBasicProperties → SubmoduleHeightConstruction → GaloisInvariantMeasureConstruction → NormalizedHeightOfEmbeddingInvariance → NorthcottFromAlgebraicFiniteness → ExistsNormalizedNumberFieldHeight
def HeightTransportAlongAutomorphism : Prop := ∀ (A : HeightStructureWithFiniteness) (τ : ComplexRingAut), ∃ A' : HeightStructureWithFiniteness, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), A'.h (τ ∘ x) = A.h x

def GenericFilterMapOfRationalEvaluation : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a : κ → Place2 ι) (g : Place2 ι), aeval y g ≠ 0 →
  (gen (BoundContext.defectIdeal ℂ y)).NeBot ∧ Filter.map (fun x => (eval x g)⁻¹ • ev a x) (gen (BoundContext.defectIdeal ℂ y)) = gen (BoundContext.defectIdeal ℂ fun k => aeval y (a k) / aeval y g)
def boundedCommonFieldExtension : Prop := ForAllDimensionData fun ι _ p r => (∀ B L M : CoordinateRingSubspace p, (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M))) ∧
  ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → Place2 ι), BoundContext.defectIdeal ℂ y = p → (∃ k, s k ∉ p) →
    (HasDominatingPower p s ↔ BoundContext.translateWitt ℂ (BoundContext.embed2 fun k => aeval y (s k)) = r) ∧ (HasDominatingPower p s → ∀ B : CoordinateRingSubspace p, B.FG → ∃ m, Sub B (toFamily2 p s ^ (m + 1))) ∧
    ∀ n (s' : Fin n → Place2 ι) (j : ℕ), HasDominatingPower p s' → BoundContext.translateWitt ℂ (BoundContext.embed2 fun k => aeval y (s k)) = j → ∃ c > (0 : ℝ), ∀ b δ : ℕ, HasAsymptoticDegree (toFamily2 p s' * toFamily2 p s ^ b) r δ → c * b ^ j ≤ δ
def ExistsRootOfUnityPerturbedReduction : Prop := ForAllDimensionData fun ι _ p r => ∀ (κ : Type) [Fintype κ] (s : κ → Place2 ι) (a : Fin (r + 1) → κ → ℂ), (∃ k, s k ∉ p) →
  ∃ ζ : Fin (r + 1) → κ → ℂ, (∀ i k, IsOfFinOrder (ζ i k)) ∧ ∃ n, toFamily2 p s ^ (n + 1) ≤ (toFamily2 p fun i => ∑ k, (a i k + ζ i k) • s k) * toFamily2 p s ^ n
def GradedSpanGrowth : Prop := ForAllDimensionData fun ι _ p r => (∀ (κ : Type) [Fintype κ] (s : κ → Place2 ι), HasDominatingPower p s → ∃ δ, HasAsymptoticDegree (toFamily2 p s) r δ) ∧ ∀ (L L' : CoordinateRingSubspace p) δ, L.FG → L'.FG →
  HasAsymptoticDegree L r δ → (∀ a > 0, HasAsymptoticDegree (L ^ a) r (a ^ r * δ)) ∧ (Sub L L' → Sub L' L → HasAsymptoticDegree L' r δ) ∧ ∀ δ', HasAsymptoticDegree L' r δ' → Sub L L' → δ ≤ δ'
def LocalFiberBranchesAndUniqueCountingMeasure : Prop := ForAllDimensionData fun ι _ p r => ∀ (q : Fin (r + 1) → Place2 ι) δ, HasDominatingPower p q → HasAsymptoticDegree (toFamily2 p q) r δ →
  (∀ g ∉ p, ∃ w : Place2 (Fin r), w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → ∃ σ : Fin δ → (Fin r → ℂ) → ι → ℂ, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = parameterFiber p q t' ∧ ∀ j, eval (σ j t') g ≠ 0) ∧ ∀ ν c, LevelFunction ν c → ∃! m, IsFiberCountingMeasure p q ν δ m
def IdealConjugationInvariance : Prop := ForAllDimensionData fun ι _ p r => ∀ τ, CoordIndex (conjIdeal τ p) r ∧ (∀ g : Place2 ι, map (τ : ℂ →+* ℂ) g ∈ conjIdeal τ p ↔ g ∈ p) ∧ zeroLocus6 (conjIdeal τ p) = (τ ∘ ·) '' zeroLocus6 p ∧
  ∀ (κ : Type) [Fintype κ] (s : κ → Place2 ι) δ, (HasDominatingPower p s → HasDominatingPower (conjIdeal τ p) (slotDegree τ s)) ∧ (HasAsymptoticDegree (toFamily2 p s) r δ → HasAsymptoticDegree (toFamily2 (conjIdeal τ p) (slotDegree τ s)) r δ)
def OrbitMembershipHasDensityZero : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → Place2 ι) (p I : Ideal (Place2 ι)), p.IsPrime → I.IsPrime →
  (∀ a, ∀ b > 0, ⨅ j, (Ideal.comap (bind₁ F))^[a + b * j] p = I) → ∀ g ∉ I, HasNaturalDensityZero {n | g ∈ (Ideal.comap (bind₁ F))^[n] p}

def GenericHeightBoundOfSubordination : Prop := ∀ (A : HeightStructureWithFiniteness) (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (Place2 ι)) (b : κ → Place2 ι) (s : κ' → Place2 ι), p.IsPrime → (∃ k, b k ∉ p) →
  Sub (toFamily2 p b) (toFamily2 p s) → ∃ c, ∀ᶠ y in gen p, A.h (ev b y) ≤ A.h (ev s y) + c
def CanonicalHeightAndIterateProperties : Prop := ∀ d (C : HomogeneousConeEndomorphism d), 2 ≤ d → (∀ A : HeightStructureWithFiniteness, ∃ c, ∀ x ∈ zeroLocus6 C.J, x ≠ 0 → (∀ l, |A.h ((ev C.F)^[l] x) - d ^ l * logHeight2 A C x| ≤ c) ∧
    (logHeight2 A C x = 0 ↔ C.Preperiodic x)) ∧ (∃ c, ∀ x ∈ zeroLocus6 C.J, x ≠ 0 → ∀ l, |Real.log ‖(ev C.F)^[l] x‖ - d ^ l * inducedMap C.F d x| ≤ c) ∧
  ∀ (ι : Type) (p : Ideal (Place2 ι)) (s : C.κ → Place2 ι), p.IsPrime → Set.MapsTo (ev s) (zeroLocus6 p) (zeroLocus6 C.J) → Finite ι →
    Sub (toFamily2 p s ^ d) (toFamily2 p fun k => bind₁ s (C.F k))
def GenericHeightComparisonForPairs : Prop := ∀ r, ∃ c > (0 : ℝ), ∀ (A : HeightStructureWithFiniteness) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (Place2 ι)) (s : κ → Place2 ι) (l : Fin 2 → Place2 ι) (u v : ℕ) (η H : ℝ),
  CoordIndex p r → HasDominatingPower p s → l 0 ∉ p → 0 < u → 0 < v → Sub (toFamily2 p l ^ v) (toFamily2 p s ^ u) → (∃ᶠ x in gen p, A.h (ev s x) ≤ η ∧ A.h (ev l x) ≤ H) →
    ∀ δ > 0, ∀ᶠ y in gen p, A.h (ev l y) ≤ 3 * H + c * u / v * (η + A.h (ev s y)) + δ
def BlockDeterminantProductBound : Prop := ∀ (ρ k : ℕ) (M₁ M₂ M₃ M₄ : Matrix (Fin ρ) (Fin ρ) ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 → (Matrix.fromBlocks M₁ M₂ M₃ M₄).rank ≤ ρ + k →
  ‖M₁.det * M₄.det‖ * ε ^ k ≤ 4 ^ ρ * (2 * ρ).factorial * ∏ i, max (ε * ‖fun j => M₁ i j‖) ‖fun j => M₂ i j‖ * max ‖fun j => M₃ i j‖ ‖fun j => M₄ i j‖
def GenericPointComparison : Prop := ∀ (ι : Type) (p : Ideal (Place2 ι)) (ρ k J : ℕ) (β : Fin ρ → Place2 ι) (ψ : PolynomialPairTest ι) (x y : Fin ρ → ι → ℂ) (τ : ComplexRingAut),
  (∀ i, x i ∈ zeroLocus6 p ∧ y i ∈ zeroLocus6 p ∧ ev (Sum.elim ψ.a ψ.b) (x i) ≠ 0 ∧ ev (Sum.elim ψ.a ψ.b) (y i) ≠ 0) →
  Module.finrank ℂ ↥(toFamily2 p (Sum.elim ψ.a ψ.b) ^ J * toFamily2 p β) ≤ ρ + k → let D := fun x : Fin ρ → ι → ℂ => (Matrix.of fun i => ev β (x i)).det
  D x ≠ 0 → D y ≠ 0 → let logHeightDiff := fun x : Fin ρ → ι → ℂ => ∑ i, Real.log ‖τ ∘ ev β (x i)‖ - Real.log ‖τ (D x)‖
    J * ∑ i, (ψ.at τ (τ ∘ x i) - ψ.at τ (τ ∘ y i)) ≤ k * J * ψ.t + logHeightDiff x + logHeightDiff y + ρ * (8 * ψ.n + 2 + 2 * Real.log (2 * ρ))
def TwoPointDiscrepancyBound : Prop := ForAllDimensionData fun ι _ p r => ∀ (A : HeightStructureWithFiniteness) (κ : Type) [Fintype κ] (s : κ → Place2 ι) n (ψ : Fin n → PolynomialPairTest ι) (u v : Fin n → ℕ) (ε : Fin n → ℝ) (B δ : ℝ), HasDominatingPower p s → 0 < δ →
  (∀ i, 0 < u i ∧ 0 < v i ∧ ε i ∈ Set.Ioc (0 : ℝ) 1 ∧ Sub (toFamily2 p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (toFamily2 p s ^ u i)) →
  ∃ (ρ : ℕ) (β : Fin ρ → Place2 ι) (g : Place2 ι), g ∉ p ∧ (∀ a : Fin ρ → ℂ, ∑ i, a i • β i ∈ p → a = 0) ∧ ∀ (χ : Fin n → ComplexRingAut → ℝ) (S : Fin 2 → Set (ι → ℂ)),
    (∀ i, Measurable (χ i)) → (∀ τ, ∑ i, |χ i τ| * u i / (v i * ε i) ≤ 1) → (∀ k, (∀ x ∈ S k, x ∈ zeroLocus6 p ∧ eval x g ≠ 0 ∧ A.h (ev s x) ≤ B) ∧
      ∀ a : Fin ρ → ℂ, (∀ x ∈ S k, eval x (∑ i, a i • β i) = 0) → a = 0) → ∃ x ∈ S 0, ∃ y ∈ S 1,
      ∑ i, ∫ τ, (χ i τ * ((ψ i).at τ (τ ∘ x) - (ψ i).at τ (τ ∘ y)) - |χ i τ| * (2 ^ r * ε i * (ψ i).t)) ∂A.P ≤ A.h (ev s x) + A.h (ev s y) + δ
def HolomorphicCoordinateHeightComparison : Prop := ForAllDimensionData fun ι _ p r => ∀ (A : HeightStructureWithFiniteness) (κ : Type) [Fintype κ] (s : κ → Place2 ι) η η' m m' (ψ : ℕ → PolynomialPairTest ι) (u v : ℕ → ℕ), HasDominatingPower p s →
  HasGenericHeightDiscrepancyBound A p s η m → HasGenericHeightDiscrepancyBound A p s η' m' → (∀ i, 0 < u i ∧ 0 < v i ∧ Sub (toFamily2 p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (toFamily2 p s ^ u i)) →
    ∃ D : ComplexRingAut → ℝ, Integrable D A.P ∧ 0 ≤ D ∧ ∫ τ, D τ ∂A.P ≤ η + η' ∧ ∀ᵐ τ ∂A.P, ∀ i, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      |∫ z, (ψ i).at τ z ∂m τ - ∫ z, (ψ i).at τ z ∂m' τ| ≤ 2 ^ r * ε * (ψ i).t + u i / v i * D τ / ε
def FiberSelectionFromHeightBound : Prop := ForAllDimensionData fun ι _ p r => ∀ (A : HeightStructureWithFiniteness) (κ : Type) [Fintype κ] (s : κ → Place2 ι) (q : Fin (r + 1) → Place2 ι) δ ν c (α β : ℝ) (m : ConjugateMeasureFamily ι), HasDominatingPower p q →
  HasAsymptoticDegree (toFamily2 p q) r δ → LevelFunction ν c → 0 ≤ β → (∃ k, s k ∉ p) → (∀ τ, IsFiberCountingMeasure (conjIdeal τ p) (slotDegree τ q) ν δ (m τ)) →
    (∀ᶠ y in gen p, A.h (ev s y) ≤ α + β * A.h (ev q y)) → HasGenericHeightDiscrepancyBound A p s (α + β * c) m
def truncatedLogAffineNorm {ι : Type} [Fintype ι] (a : Option ι → GaussianInt) (b : ℕ) (t : NNRat) (z : ι → ℂ) : ℝ :=
  let f := ‖(a none : ℂ) + ∑ i, (a (some i) : ℂ) * z i‖; Real.log (max f (b + 1)) - Real.log (max (Real.exp (-t) * f) (b + 1))
def LogTestsDetermineWeakConvergence : Prop := ∀ (ι : Type) [Fintype ι], (∀ m m' : ProbabilityMeasure (ι → ℂ),
    (∀ a b t, ∫ z, truncatedLogAffineNorm a b t z ∂(m : Measure (ι → ℂ)) = ∫ z, truncatedLogAffineNorm a b t z ∂(m' : Measure (ι → ℂ))) → m = m') ∧
  ∀ (m : ℕ → ProbabilityMeasure (ι → ℂ)) (Λ : (Option ι → GaussianInt) → ℕ → NNRat → ℝ),
    (∀ a b t, Tendsto (fun n => ∫ z, truncatedLogAffineNorm a b t z ∂(m n : Measure (ι → ℂ))) atTop (𝓝 (Λ a b t))) →
    (∀ a, Tendsto (Λ a · 1) atTop (𝓝 0)) → ∃ m', Tendsto m atTop (𝓝 m')
def SmallGaussianLinearFormsCountBound : Prop := ∀ r n (D : Set (Fin r → ℂ)), IsCompact D → ∃ c : ℝ, ∀ (γ : (Fin r → ℂ) → Fin n → ℂ) (L : NNReal) (Q : ℕ), 1 ≤ L → 0 < Q → LipschitzOnWith L γ D →
  (∀ z ∈ D, ‖γ z‖ = 1) → ({a : Fin (r + 1) → Fin n → Fin Q × Fin Q | ∃ z ∈ D, ‖fun i => ∑ k, (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) * γ z k‖ < 1 / 4}.ncard : ℝ)
    * Q ^ 2 ≤ c * L ^ (2 * r) * Q ^ (2 * n * (r + 1))

end Bound2.A
