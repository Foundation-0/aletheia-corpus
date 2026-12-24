/- Reading edition
Defines bounded algebraic dependence, specialization models and valuation estimates used
to formulate a reduction of projective heights by linear coordinate changes.
-/

import P.AdditionalResults.P.ProjectiveDynamicsEstimateReductions
import P.AdditionalResults.S.SupplementaryAlgebraicEstimateInputs
import P.AdditionalResults.E.ExponentBookkeepingAndEmptiness
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConsequences.B
open MvPolynomial IntermediateField Module BoundContext ArithmeticBackground SupplementaryConditions SupportingContext.HeightAndValuationLemmas ArithmeticCore.V.Vojta ArithmeticCore.HeightGrowth Height
open ArithmeticCore.V (RationalPoint2)
open Fintype (card)
noncomputable section

def BoundedEliminationPolynomial : Prop := ∀ (γ ι κ : Type) [Fintype ι] [Fintype κ] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, Bounded2 g (Y i)) → (∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), HasCommonZeroAt Y c → ¬ AlgebraicIndependent ℚ c) →
  ∃ μ : MvPolynomial γ ℤ, μ ≠ 0 ∧ Bounded2 (certificateBound M g) μ ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), HasCommonZeroAt Y c → aeval c μ = 0
def FrobeniusProjectiveFiltration : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ k, k ≤ G k) → ∀ (F ι : Type) [Field F] [CharZero F] [Fintype ι] (c : ι → F)
  (k₀ : ℕ), 1 ≤ k₀ → ∃ (k : ℕ) (S : Finset ι), k₀ ≤ k ∧ k ≤ G^[card ι] k₀ ∧ ¬ Exceptional2 (G k) (fun t : S => c t) ∧
    ∀ i, AlgOfSize2 k (fun t : S => c t) (c i)
def NonExceptionalDerivativeRelation : Prop := ∀ (F τ : Type) [Field F] [CharZero F] (t : τ → F) (a : F) (k : ℕ), ¬ Exceptional2 k t → AlgOfSize2 k t a →
  ∃ ρ : MvPolynomial (Option τ) ℤ, Bounded2 (2 ^ k * k) ρ ∧ aeval (fun o => o.elim a t) ρ = 0 ∧
    aeval (fun o : Option τ => o.elim a t) (pderiv none ρ) ≠ 0
def BoundedPolyCountBound : Prop := ∀ (σ : Type) [Fintype σ] (e : ℕ), {H : MvPolynomial σ ℤ | Bounded2 e H}.encard ≤ (T 8 (e + card σ) : ℕ)
def NonexceptionalAffinePointSelection : Prop := ∀ (K τ : Type) [Field K] [Fintype τ] (ν n e : ℕ) (t : τ → K) (X : Set (CoordSpace K ν)), ¬ Exceptional2 e t →
  GeneralPosition2 (T 12 (e + card τ + n * ν)) X → ∃ y : Fin n → CoordSpace K ν, (∀ i, y i ∈ X ∧ y i 0 ≠ 0) ∧
    ¬ Exceptional2 e (Sum.elim t fun p : Fin n × Fin ν => y p.1 p.2.succ / y p.1 0)

def StructuralData {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop :=
  AlgebraicIndependent ℚ y ∧ card τ + card κ ≤ g ∧ ∀ l, AlgOfSize2 g y (w l)
def AlgebraicDependenceBound4 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) (a : L),
  StructuralData g y w → QuotOfSize2 g w a → AlgOfSize2 (T 8 g) y a
def NullstellensatzBound : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L), StructuralData g y w →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (w l)) →
    ∃ R : MvPolynomial κ ℤ, Bounded2 (T 20 g) R ∧ aeval w R = 0 ∧ R.coeff 0 ≠ 0

structure ValuedRealization {F ι π : Type} [Field F] [Fintype ι] [Fintype π] (c : ι → F) (S : Finset ι) (y : π → F) (k G : ℕ) : Type 1 where
  L : Type
  [kerFixedField : Field L]
  [tailWittPolynomial : CharZero L]
  [relativeAlgebraicClosure : IsAlgClosed L]
  ξ : ι → L
  η : π → L
  z : RationalPoint2 L F
  weightedColumnBlocks : StructuralData k (Sum.elim (fun t : S => ξ t) η) (Sum.elim ξ η)
  alg : ∀ i, AlgOfSize2 k (fun t : S => ξ t) (ξ i)
  val : (∀ i, z.val (ξ i) = c i) ∧ ∀ p, z.val (η p) = y p
  mem_valuationRing_of_quotOfSize : ∀ a, QuotOfSize2 G (Sum.elim ξ η) a → a ∈ z.A
attribute [instance] ValuedRealization.kerFixedField ValuedRealization.tailWittPolynomial ValuedRealization.relativeAlgebraicClosure
def DefiningMatrixHeightBound : Prop := ∀ (F ι π : Type) [Field F] [CharZero F] [Fintype ι] [Fintype π] (c : ι → F) (S : Finset ι) (y : π → F)
  (k G : ℕ), 2 * (card ι + card π) ≤ k → T 2 k ≤ G → (∀ i, AlgOfSize2 k (fun t : S => c t) (c i)) →
  ¬ Exceptional2 (T 10 G) (Sum.elim (fun t : S => c t) y) → Nonempty (ValuedRealization c S y (T 2 k) G)
def SpecializedLogHeightComparison : Prop := ∀ (L F τ κ ι ι' B κ' : Type) [Field L] [CharZero L] [Field F] [NumberField F] [Fintype τ] [Fintype κ]
  [Fintype ι] [Fintype ι'] [Fintype B] [Fintype κ'] (g r : ℕ) (y : τ → L) (w : κ → L) (z : RationalPoint2 L F) (a : ι → L) (b : ι' → L)
  (g₀ : L) (j : B → L) (u : B → κ' → L) (C : ℝ), StructuralData g y w → r ≤ g → (∀ x, QuotOfSize2 (T 2 g) w x → x ∈ z.A) → a ≠ 0 → g₀ ≠ 0 →
  (∀ x ∈ insert g₀ (Set.range a ∪ Set.range b), QuotOfSize2 g w x) →
  (∀ β, j β ≠ 0 ∧ QuotOfSize2 g w (j β) ∧ ∀ i, u β i ≠ 0 ∧ QuotOfSize2 g w (u β i)) →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ β, (∀ i, O.valuation (u β i) = 1) ∧
    O.valuation g₀ * maxValuation2 O a ≤ O.valuation (j β) ^ r * maxValuation2 O b) →
  (∀ α β, weightedPlaceSum2 (fun v => Real.log (norm2 v)) (fun β => z.val (j β)) (fun β i => z.val (u β i)) α β ≤ C) →
  logHeight (fun i => z.val (a i)) ≤ logHeight (fun i => z.val (b i)) + r * C + finrank ℚ F * (T 50 g : ℕ)
def HomogeneousSystemValuationBound : Prop := ∀ (L ι : Type) [Field L] [IsAlgClosed L] [CharZero L] (ξ : ι → L) (κ : Subfield L) (ν s b₀ : ℕ)
  (Φ : Fin (ν + 1) → ProjPolynomial L ν) (A : Fin (ν + 1) → Fin (ν + 1) → ProjPolynomial L ν) (x : CoordSpace L ν) (K j : ℕ), (∀ i, ξ i ∈ κ) →
  (∀ a, (Φ a).IsHomogeneous s) → (∀ a α, (Φ a).coeff α ∈ insert 0 (Set.range ξ)) → (∀ c, X c ^ b₀ = ∑ i, A c i * Φ i) → x 0 = 1 →
  (AlgebraicIndependent κ fun a : Fin ν => x a.succ) → 0 < j → 2 * (j + ν) ≤ K →
  ∃ (D : Fin ν → Derivation κ (adjoin κ (Set.range fun a : Fin ν => x a.succ)) (adjoin κ (Set.range fun a : Fin ν => x a.succ)))
    (U : Finset (Fin ν → adjoin κ (Set.range fun a : Fin ν => x a.succ))),
    (∀ a b, D a ⟨x b.succ, subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) ∧
    (∀ u ∈ U, logJacobianDet2 D u ≠ 0 ∧ ∀ b, QuotOfSize2 (T 12 (s + K)) (Sum.elim ξ fun a : Fin ν => x a.succ) (u b : L)) ∧
    ∀ (O : ValuationSubring L) (e : O.ValueGroup), (∀ q : ℚ, (q : L) ∈ O) → 1 ≤ e → (∀ a, HasCoeffValuationBound O (Φ a) e) →
      (∀ a b, HasCoeffValuationBound O (A a b) e) → ∃ u ∈ U, (∀ b, O.valuation (u b : L) = 1) ∧ ∃ ζ β, IsNormalizedPowerSeriesFrame O Φ K (j + ν) (e ^ 2) ζ β ∧
        O.valuation β * maxValuation2 O x ^ s = maxValuation2 O (fun a => eval x (Φ a)) ∧ 1 ≤ O.valuation (constantLinearCoeffMatrix ζ).det ^ (j * j) * e ^ (2 * ν * j) *
          (O.valuation (logJacobianDet2 D u).1 * maxValuation2 O x ^ (ν + 1)) ^ ((j + 2 * ν) * (j + ν))
def RealizableValuationProfile {L F κ : Type} [Field L] [Field F] [NumberField F] (w : κ → L) (z : RationalPoint2 L F) (g : ℕ)
    (f : ∀ O : ValuationSubring L, O.ValueGroup) (h : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (b : ι → L),
  (∀ i, QuotOfSize2 g w (b i) ∧ b i ∈ z.A) ∧ (fun i => z.val (b i)) ≠ 0 ∧ (∀ O, maxValuation2 O b = f O) ∧ logHouse (fun i => z.val (b i)) = h
def WeightControlClosureProperties : Prop := ∀ (L F κ : Type) [Field L] [Field F] [NumberField F] (w : κ → L) (z : RationalPoint2 L F),
  (∀ g g' f h, g ≤ g' → RealizableValuationProfile w z g f h → RealizableValuationProfile w z g' f h) ∧
  (∀ g g' f f' h h', RealizableValuationProfile w z g f h → RealizableValuationProfile w z g' f' h' → RealizableValuationProfile w z (g + g') (fun O => f O * f' O) (h + h')) ∧
  (∀ g f h (n : ℕ), RealizableValuationProfile w z g f h → RealizableValuationProfile w z (n * g) (fun O => f O ^ n) (n * h)) ∧
  ∀ (ι : Type) [Fintype ι] g (f : ι → ∀ O : ValuationSubring L, O.ValueGroup) (h : ι → ℝ), (∀ i, RealizableValuationProfile w z g (f i) (h i)) →
    RealizableValuationProfile w z (card ι * g) (fun O => ∏ i, f i O) (∑ i, h i)
def RealizationHeightBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (n ν k g r : ℕ) (c : ι → F) (S : Finset ι)
  (y : Fin n × Fin ν → F) (M : ValuedRealization c S y k (T 10 g)) (κ : Subfield M.L) (H : ℝ), k ≤ g → r ≤ g → n ≤ g → 0 ≤ H → (∀ i, M.ξ i ∈ κ) →
  ¬ Exceptional2 (T 30 g) (Sum.elim (fun t : S => c t) y) → (∀ l, logHouse ![1, Sum.elim c y l] ≤ H) →
  ∀ (D : ∀ i, Fin ν → Derivation κ (adjoin κ (Set.range fun a => M.η (i, a))) (adjoin κ (Set.range fun a => M.η (i, a))))
    (U : ∀ i, Finset (Fin ν → adjoin κ (Set.range fun a => M.η (i, a)))),
  (∀ i a b, D i a ⟨M.η (i, b), subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) →
  (∀ i, ∀ u ∈ U i, logJacobianDet2 (D i) u ≠ 0 ∧ ∀ b, QuotOfSize2 g (Sum.elim M.ξ fun a => M.η (i, a)) (u b : M.L)) →
  ∀ (g₀ : M.L) (a : ∀ O : ValuationSubring M.L, O.ValueGroup) (f : Fin n → ∀ O : ValuationSubring M.L, O.ValueGroup) (h h' : ℝ),
  g₀ ≠ 0 → QuotOfSize2 g (Sum.elim M.ξ M.η) g₀ → RealizableValuationProfile (Sum.elim M.ξ M.η) M.z g a h →
  (∀ i, ∃ h₁ ≤ h', RealizableValuationProfile (Sum.elim M.ξ M.η) M.z g (f i) h₁) →
  (∀ O : ValuationSubring M.L, (∀ q : ℚ, (q : M.L) ∈ O) → ∀ i, ∃ u ∈ U i, (∀ b, O.valuation (u b : M.L) = 1) ∧
    O.valuation g₀ * a O ≤ O.valuation (logJacobianDet2 (D i) u).1 ^ r * f i O) →
  n * h ≤ n * h' + r * (2 * (card ι : ℝ) ^ 2 + 1) * H + (T 70 g : ℕ) * (finrank ℚ F + logDiscr F)
def AvoidingHypersurfacePoints : Prop := ∀ ν s, 2 ≤ s → ∃ b₀ c : ℕ, b₀ + c ≤ T 12 (ν + s) ∧ ∀ (K : Type) [Field K] [NumberField K] (Φ : SupplementaryConditions.HomogeneousSelfMap K ν s)
  (X Y : Set (CoordSpace K ν)) (U η : ℝ) (m : ℕ), 1 ≤ U → Φ.MapsToProj X Y → ActiveKeysBounded U X → ActiveKeysBounded U Y →
  (∀ u : GL (Fin (ν + 1)) K, ¬ IsAdapted (c + m) X fun x => ht (u.1.mulVec x) ≤ η * U) →
  ∃ (r : K) (A : Fin (ν + 1) → Fin (ν + 1) → ProjPolynomial K ν) (z : BoundedMultiIndex ν m → Fin (ν + 1) ⊕ Fin (ν + 1) → CoordSpace K ν), r ≠ 0 ∧
    (∀ a, MvPolynomial.X a ^ b₀ = ∑ i, A a i * (C r * Φ.F i)) ∧ (∀ a b, (A a b).IsHomogeneous (b₀ - s)) ∧
    (∀ a α, logHouse ![1, r * (Φ.F a).coeff α] ≤ c * U ∧ ∀ b, logHouse ![1, (A a b).coeff α] ≤ c * U) ∧
    (∀ i t, z i t 0 = 1 ∧ ∃ e : K, e • z i t ∈ X) ∧ (∀ i, η * U < logHouse (matrixBlock (z i))) ∧
    ∀ t (G : ProjPolynomial K ν), G.IsHomogeneous m → (∀ i, eval (z i t) G = 0) → G = 0
def LinearHeightReductionChain : Prop := FrobeniusProjectiveFiltration → NonexceptionalAffinePointSelection → DefiningMatrixHeightBound → HomogeneousSystemValuationBound → WeightControlClosureProperties → RealizationHeightBound → AvoidingHypersurfacePoints → ∀ N, 1 ≤ N → LinearHeightReduction N

end
end SupplementaryConsequences.B
