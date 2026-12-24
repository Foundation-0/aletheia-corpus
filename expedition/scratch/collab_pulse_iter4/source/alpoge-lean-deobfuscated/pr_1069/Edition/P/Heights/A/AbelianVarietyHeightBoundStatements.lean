/- Reading edition
Defines projective chart data, naive and canonical heights, and regulators. States
propositions giving Ackermann-sized bounds from generating points, a lower bound and
count for points of bounded canonical height, and finiteness of isomorphism classes
of abelian varieties below a height bound.
-/

import P.AbelianHeights.M.ModelMultiplierDegreeCriteria
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Filter Additive ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.Neron2
open ArithmeticCore.AbelianHeights2.AbelianVariety2 (sectionValue2)

abbrev Ground2 := IntermediateField ℚ (AlgebraicClosure ℚ)

variable {K : Ground2} {A : AbelianVariety2 K} {m r : ℕ}

def IsDefinedOn {R : Type} [CommRing R] {i : K →+* R} (P : A.points2 i) (U : A.toOver.left.Opens) : Prop := ⊤ ≤ (toMul P).left ⁻¹ᵁ U

structure ImportedEmbedding (A : AbelianVariety2 K) (m : ℕ) where
  U : Fin m → A.toOver.left.Opens
  s : ∀ j, Fin m → Γ(A.toOver.left, U j)
  cover : ⨆ j, U j = ⊤
  self : ∀ j, s j j = 1
  inf : ∀ i j, U j ⊓ U i = A.toOver.left.basicOpen (s j i)
  mul : ∀ (R : Type) [Field R] (e : K →+* R) (P : A.points2 e) i j k, IsDefinedOn P (U i) → IsDefinedOn P (U j) →
    sectionValue2 (toMul P).left _ (s j k) = sectionValue2 (toMul P).left _ (s j i) * sectionValue2 (toMul P).left _ (s i k)
  inj : ∀ (R : Type) [Field R] (e : K →+* R) (P Q : A.points2 e) j, IsDefinedOn P (U j) → IsDefinedOn Q (U j) →
    (∀ i, sectionValue2 (toMul P).left _ (s j i) = sectionValue2 (toMul Q).left _ (s j i)) → P = Q

abbrev RationalPoints (A : AbelianVariety2 K) : Type := A.points2 (RingHom.id K)

def module (S : Set (RationalPoints A)) : AddSubgroup (RationalPoints A) :=
  .closure {Q | ∃ P ∈ S, ∃ f : A.toOver ⟶ A.toOver, IsMonHom f ∧ Q = ofMul (toMul P ≫ f)}

def IsContentGenerator (S : Set (RationalPoints A)) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∀ O : A.toOver.left.Opens, Nonempty O → ∃ Q, n • Q ∈ module S ∧ IsDefinedOn Q O

variable [NumberField K] (c : ImportedEmbedding A m)

def ImportedEmbedding.logHeight3 (P : RationalPoints A) : ℝ :=
  (⨆ j, Height.logHeight fun i => sectionValue2 (toMul P).left _ (c.s j i)) / finrank ℚ K

def ImportedEmbedding.canonicalHeight8 (P : RationalPoints A) : ℝ := limUnder atTop fun n : ℕ => c.logHeight3 (n • P) / n ^ 2

def ImportedEmbedding.reg2 (P : Fin r → RationalPoints A) : ℝ :=
  (Matrix.of fun i j => (c.canonicalHeight8 (P i + P j) - c.canonicalHeight8 (P i) - c.canonicalHeight8 (P j)) / 2).det

def ImportedBelow (A : AbelianVariety2 K) (H : ℝ) : Prop := 1 ≤ H ∧
  (∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt2 w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H) ∧
  ∀ ω : ImportedTopFormModel K A.functionField2 A.dim, ω.Regular2 →
    (Eventually2 K A.functionField2 fun L' K' _ _ _ _ _ => DegreeBelow2 ω (smoothMultipliers2 L' (𝓞 L') (ω.formIn2 L' K')) H) ∧
    ω.relFaltingsHeight2 ≤ ((finrank ℚ K * H : ℝ) : EReal) ∧
    ∀ 𝒩 : ImportedSmoothModel A (𝓞 K), Semistable2.IsSemistable2 𝒩 ∨ IsProper 𝒩.hom →
      DegreeBelow2 ω (𝒩.multiplierSet (ω.formIn2 K A.functionField2)) H

def UniformEmbeddingBound (T : ∀ {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {m : ℕ}, ImportedEmbedding A m → ℕ → Prop) : Prop :=
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (m : ℕ) (c : ImportedEmbedding A m), T c (ack 32 (A.dim + finrank ℚ K))

def ImportedLangSilverman : Prop := UniformEmbeddingBound fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, IsContentGenerator {P} → ImportedBelow A (B * c.canonicalHeight8 P)

def heightBound_of_small_generators : Prop := UniformEmbeddingBound fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, IsContentGenerator {P | c.canonicalHeight8 P ≤ t} → ImportedBelow A (B * t)

def DegreeBalance : Prop := UniformEmbeddingBound fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.canonicalHeight8 P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (RationalPoints A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.canonicalHeight8 P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def regulatorBounds : Prop := UniformEmbeddingBound fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → RationalPoints A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.reg2 P ∧ (A.dim ≠ 0 → IsContentGenerator (Set.range P) → ImportedBelow A ((B * r) ^ r * c.reg2 P))

def BoundedHeightFiniteness2 : Prop := ∀ (K : Ground2) [NumberField K] (g : ℕ) (H : ℝ), ∃ l : List (AbelianVariety2 K),
  ∀ A : AbelianVariety2 K, A.dim = g → ImportedBelow A H → ∃ A' ∈ l, ∃ f : A.toOver ≅ A'.toOver, IsMonHom f.hom

def CMFieldProperties2 : Prop := (UniformEmbeddingBound fun c _ => ∀ P, Tendsto (fun n : ℕ => c.logHeight3 (n • P) / n ^ 2) atTop (nhds (c.canonicalHeight8 P)) ∧
    ∀ Q, c.canonicalHeight8 (P + Q) + c.canonicalHeight8 (P - Q) = 2 * c.canonicalHeight8 P + 2 * c.canonicalHeight8 Q) ∧
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K), (∃ m, Nonempty (ImportedEmbedding A m)) ∧
    ∃ ω : ImportedTopFormModel K A.functionField2 A.dim, ω.Regular2

end CanonicalHeights2
