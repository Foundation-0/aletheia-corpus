/- Reading edition
Formulates Lie-theoretic input statements, including Weyl complete reducibility, a
trace-form criterion for reductivity, normalizer stability for toral subalgebras,
valuation integrality of matrices, and center–semisimple splitting data over valued
fields.
-/

import P.PureShimura.L.LieLatticeHodgeSpecifications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2
open Matrix
open Lie (monoElt Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ForallCharZeroLie (P : ∀ (F : Type) [Field F] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra F 𝔤], Prop) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra F 𝔤] [FiniteDimensional F 𝔤], P F 𝔤
def WeylCompleteReducibility : Prop := ForallCharZeroLie fun F _ 𝔤 _ _ => LieAlgebra.IsKilling F 𝔤 → ∀ (V : Type) [AddCommGroup V] [Module F V]
  [LieRingModule 𝔤 V] [LieModule F 𝔤 V] [FiniteDimensional F V], ComplementedLattice (LieSubmodule F 𝔤 V)
def TraceFormReductiveCriterion : Prop := ForallCharZeroLie fun F _ 𝔤 _ _ => ∀ m (ρ : 𝔤 →ₗ⁅F⁆ SquareMatrix m F),
  (∀ x ∈ Submodule.span F {z | ∃ a r : 𝔤, (∀ b, (ρ r * ρ b).trace = 0) ∧ z = ⁅a, r⁆}, IsNilpotent (ρ x)) ∧
  ((∀ r, (∀ b, (ρ r * ρ b).trace = 0) → r = 0) → LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F 𝔤 1) ∧
    IsCompl (LieAlgebra.derivedSeries F 𝔤 1) (LieAlgebra.center F 𝔤))
def CartanConjugacy : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤]
  (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (x : 𝔤), (LieAlgebra.ad ℂ 𝔤 x).IsSemisimple → ∃ w : List 𝔤,
    (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) ∧ (w.map fun e => ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤),
      (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔤 e ^ j).prod x ∈ H
def ChainPropagationBound : Prop := ForallCharZeroLie fun F _ 𝔤 _ _ => LieAlgebra.IsKilling F 𝔤 → ∀ m (ρ : 𝔤 →ₗ⁅F⁆ SquareMatrix m F), Function.Injective ρ →
  ∃ (s : Module.End F 𝔤) (q : ℚ), 0 < q ∧ LinearMap.det s = q ∧ ∀ x y, (ρ x * ρ y).trace = killingForm F 𝔤 (s x) y
section
variable {𝔲 : Type} [LieRing 𝔲] [LieAlgebra ℂ 𝔲] (𝔥 : LieSubalgebra ℂ 𝔲) (𝓜 : Set 𝔲)
def IteratedContraction {m : ℕ} (ρ : 𝔲 →ₗ⁅ℂ⁆ SquareMatrix m ℂ) : Prop := ∀ μ ∈ 𝓜, ∀ x, ⁅μ, x⁆ = x ∨ ⁅μ, x⁆ = -x → ρ x ^ 2 = 0
structure GeneratingSetData : Prop where
  mem : 𝓜 ⊆ 𝔥
  gen : LieSubmodule.lieSpan ℂ 𝔲 𝓜 = ⊤
  exists_fourth_roots : ∃ (m : ℕ) (ρ : 𝔲 →ₗ⁅ℂ⁆ SquareMatrix m ℂ), IteratedContraction 𝓜 ρ ∧ Function.Injective ρ
  alg : ∀ m (ρ : 𝔲 →ₗ⁅ℂ⁆ SquareMatrix m ℂ), IteratedContraction 𝓜 ρ → ∀ x, ρ x ∈ Algebra.adjoin ℂ (ρ '' 𝔥)
end
def UniformConjugationBound : Prop := ∀ (𝔤 𝔲 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤] [LieRing 𝔲]
  [LieAlgebra ℂ 𝔲] [FiniteDimensional ℂ 𝔲] [LieAlgebra.IsKilling ℂ 𝔲] (f : 𝔲 →ₗ⁅ℂ⁆ 𝔤) 𝔥 𝓜, GeneratingSetData 𝔥 𝓜 →
  (∀ μ ∈ 𝓜, LieAlgebra.ad ℂ 𝔤 (f μ) ^ 3 = LieAlgebra.ad ℂ 𝔤 (f μ)) → ∀ a : 𝔤, (∀ x ∈ 𝔥, ⁅f x, a⁆ = 0) → ∀ x, ⁅f x, a⁆ = 0
def residualTerm2 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (c : ℕ) (A : Matrix ι ι F) : Prop :=
  Polynomial.aeval A (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0
def ToralNormalizerStability : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
  (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)), LieAlgebra.IsKilling F 𝔲 → 𝔱 ≤ 𝔥 → 𝔥 ≤ 𝔫 → 𝔫 ≤ 𝔲 →
  𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, residualTerm2 c x} → (∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) →
  (∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0) →
  (∀ γ ∈ Γ, (∀ x ∈ 𝔥, γ.1 * x * γ⁻¹.1 ∈ 𝔥) ∧ ∀ x ∈ 𝔫, γ.1 * x * γ⁻¹.1 ∈ 𝔫) →
  (∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
    ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) → 𝔥 = 𝔫 ∧ LieAlgebra.IsKilling F 𝔫

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] (O : ValuationSubring K)
abbrev Condition (n : ℕ) (K : Type) [Field K] := Submodule K (Vec2 n K)
def Support2 (a : Vec2 n K) : Prop := ∀ i, a i ∈ O
def IsIntegralMatrix2 {ι : Type} (A : Matrix ι ι K) : Prop := ∀ i j, A i j ∈ O
def Intertwining2 (a : Vec2 n K) (V : Condition n K) : Prop := ∀ b ∈ V, monoElt L K a b = 0
def IsSemisimpleSubalgebra (V : Condition n K) : Prop := Sub L V ∧ ∀ I ≤ V, (∀ a ∈ V, ∀ b ∈ I, monoElt L K a b ∈ I) → (∀ a ∈ I, Intertwining2 L a I) → I = ⊥
def DualityCondition (β : K) (V : Condition n K) : Prop := ∀ x ∈ V, (∀ a ∈ V, Support2 O a → x ⬝ᵥ killingMatrix2 L K *ᵥ a ∈ O) → Support2 O (β • x)
def DiagonalTorsion (β : K) (Z 𝔰 : Condition n K) (e : Fin n → SquareMatrix n K) : Prop := CompleteOrthogonalIdempotents e ∧ (∀ χ, IsIntegralMatrix2 O (β • e χ)) ∧
  ∃ 𝔱 ≤ 𝔰, (∀ x ∈ 𝔰, Intertwining2 L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ Z, ad L K s ∈ Submodule.span K (Set.range e)
structure CenterSemisimpleSplitting (c : ℕ) (Z 𝔢 U 𝔰 : Condition n K) : Prop where
  hSignSq : IsSemisimpleSubalgebra L 𝔢 ∧ IsSemisimpleSubalgebra L U ∧ IsSemisimpleSubalgebra L 𝔰 ∧ 𝔰 ≤ 𝔢 ⊔ U
  stabilizer_proj_eq_of_cond_indep : (∀ a ∈ Z, Intertwining2 L a (Z ⊔ 𝔢 ⊔ U)) ∧ ∀ a ∈ 𝔢, Intertwining2 L a U
  int : Z ≤ Submodule.span K {z ∈ Z | residualTerm2 c (ad L K z)}
  fx : ∀ a, Intertwining2 L a (Z ⊔ 𝔢 ⊔ 𝔰) → Intertwining2 L a U
end
def ForAllAlgClosedValued (P : ∀ (K : Type) [Field K], ValuationSubring K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (O : ValuationSubring K), P K O
def unipotentGrowth : Prop := ∀ n (L : LieLattice2 n), (periodPoints2 L).Nonempty → ForAllAlgClosedValued fun K _ O => (∀ q : ℚ, (q : K) ∈ O) → ∀ Z U 𝔰 : Condition n K,
  IsSemisimpleSubalgebra L 𝔰 → DualityCondition L O 1 𝔰 → IsSemisimpleSubalgebra L U → 𝔰 ≤ U → (∀ a ∈ Z, Intertwining2 L a (Z ⊔ U)) →
  Z ≤ Submodule.span K {z ∈ Z | Support2 O z ∧ ∃ c, residualTerm2 c (ad L K z)} → (∀ a, Intertwining2 L a (Z ⊔ 𝔰) → Intertwining2 L a U) → DualityCondition L O 1 U
def LocalLogApproximationAndSeparation : Prop := ∀ n (L : LieLattice2 n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ), (periodPoints2 L).Nonempty → ∃ c : ℕ,
  ForAllAlgClosedValued fun K _ O => ∀ β ∈ O, ∀ (Z 𝔢 U 𝔰 : Condition n K) e (ρ : Vec2 n K →ₗ[K] Matrix ι ι K) (Γ : Subgroup (GL (Fin n) K × GL ι K)),
  CenterSemisimpleSplitting L c₀ Z 𝔢 U 𝔰 → DiagonalTorsion L O β Z 𝔰 e → DualityCondition L O β 𝔢 → Set.InjOn ρ U →
  (∀ x ∈ U, (∀ x' ∈ U, ρ (monoElt L K x x') = ⁅ρ x, ρ x'⁆) ∧ (Support2 O x → IsIntegralMatrix2 O (β • ρ x)) ∧
    ((∀ a ∈ U, IsIntegralMatrix2 O (ρ a) → (ρ x * ρ a).trace ∈ O) → IsIntegralMatrix2 O (β • ρ x))) →
  (∀ γ ∈ Γ, IsIntegralMatrix2 O γ.1.1 ∧ IsIntegralMatrix2 O γ.2.1 ∧ ∀ x ∈ U, γ.1.1 *ᵥ x ∈ U ∧ (x ∈ 𝔰 ⊔ 𝔢 → γ.1.1 *ᵥ x ∈ 𝔰 ⊔ 𝔢) ∧
    γ.2.1 * ρ x = ρ (γ.1.1 *ᵥ x) * γ.2.1) →
  (∀ Γ' ≤ Γ, Γ'.relIndex Γ ≠ 0 → Γ'.relIndex Γ ≤ Fintype.card ι →
    (∃ π : K, π ≠ 0 ∧ ∀ γ ∈ Γ, IsIntegralMatrix2 O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ') →
    ∀ x ∈ U, IsIntegralMatrix2 O (ρ x) → β • ρ x ∈ Submodule.span O ((·.2.1) '' (Γ' : Set (GL (Fin n) K × GL ι K)))) →
  DualityCondition L O ((c.factorial * β) ^ c) U

section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
def IsMatrixLogarithm (g A : Matrix ι ι ℚ_[l]) : Prop := (∀ i j, ‖(g - 1) i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) ∧
  HasSum (fun k : ℕ => ((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1)) A
def spectrumCard (A : Matrix ι ι ℂ) : ℕ := (spectrum ℂ A).ncard
end
def LogarithmExistence : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℚ_[l] →+* ℂ),
  (∀ g : Matrix ι ι ℚ_[l], (∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) → ∃ A, IsMatrixLogarithm g A) ∧
  (∀ g A : Matrix ι ι ℚ_[l], IsMatrixLogarithm g A → Algebra.adjoin ℚ_[l] {g} = Algebra.adjoin ℚ_[l] {A} ∧ (∀ m : ℕ, IsMatrixLogarithm (g ^ m) (m • A)) ∧
    Filter.Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) Filter.atTop (nhds A)) ∧
  ∀ (G : Submonoid (Matrix ι ι ℚ_[l])) (m : ℕ), (∀ g ∈ G, spectrumCard (g.map j) ≤ m) →
    ∀ A ∈ Submodule.span ℂ {B | ∃ g ∈ G, ∃ A, IsMatrixLogarithm g A ∧ B = A.map j}, spectrumCard A ≤ m

end PureShimura2.BinaryPolynomial2
