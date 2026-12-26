/- Reading edition
Defines polynomial size bounds, permutation orbit sums, Jacobian determinants and
specialized number field models, and proves coefficient norm estimates for polynomial
operations and monomial substitution.
-/

import P.Arithmetic.F.FilteredChartTreesAndWittSubstitutions
import P.Arithmetic.A.ArithmeticModelsAndWittPolynomialInputs

section

noncomputable section
namespace ArithmeticCore.UniformSelection.HeightDescent
open ArithmeticCore ArithmeticCore.UniformSelection.Core MvPolynomial NumberField IsDedekindDomain

def coeffNatAbsSum5 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def Small2 (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ coeffNatAbsSum5 P ≤ X ^ b

def SmallUnivariate (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, Small2 X b (q.coeff k)

def SmallModel3 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : ImportedModel Empty s Φ B) : Prop :=
  Small2 X b 𝓜.dl ∧ SmallUnivariate X b 𝓜.W ∧ (∀ f, SmallUnivariate X b (𝓜.el f) ∧ SmallUnivariate X b (𝓜.mp f)) ∧ ∀ β,
      Small2 X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]

def coordinateTransform2 : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def coordinateDerivative : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure OrbitIndex (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  index4 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)

def OrbitIndex.IsAdmissible12 (b : OrbitIndex d) : Prop := b.shift = true → (b.index4 : ℕ) = 0

def OrbitIndex.base_proof (b : OrbitIndex d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.index4 : ℕ)) * coordinateTransform2 b.coord
      (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def OrbitIndex.val (b : OrbitIndex d) : L := b.base_proof ζ x ^ d.factorial

def OrbitIndex.orbitDerivativeRow (b : OrbitIndex d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.index4 : ℕ)) * coordinateDerivative b.coord (x ((b.perm ^ j) b.start))) • g
        ((b.perm ^ j) b.start)

def jacobianDet9 (H : Fin s → OrbitIndex d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).base_proof ζ x) • (H a).orbitDerivativeRow ζ x g).det

structure ForGenericSequence : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  hDerivNonzero : ∀ b : OrbitIndex d, b.orbitDerivativeRow ζ x g ≠ 0 → b.base_proof ζ x ≠ 0

def RealizesPermutation [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop :=
  γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols

section NumberFieldBounds7
variable {L : Type} [Field L] [NumberField L]

def nonunitBaseIndicator {d s : ℕ} (ζ : L) (x : Fin d → L) (w : pairConsistencyIndicator L) (H : Fin s → OrbitIndex d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).base_proof ζ x) = 1 then 0 else 1

def IsInertiaGenerator (w : pairConsistencyIndicator L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  ActsTriviallyOnResidueField2 w γ ∧ ∀ h, ActsTriviallyOnResidueField2 w h → h ∈ Subgroup.zpowers γ

end NumberFieldBounds7

def GlobalOrbitDeterminantBound : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → ForGenericSequence ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → pairConsistencyIndicator L) (H : Nat.Primes → Fin s → OrbitIndex d) (τ : L →+* ℂ)
        (localData22 : Fin s → OrbitIndex d),
      (∀ q : Nat.Primes, Over (w q) q ∧ jacobianDet9 ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
          (∀ a, (H q a).IsAdmissible12) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, IsInertiaGenerator (w q) γ ∧ RealizesPermutation ζ (fun i => σ i x₀) γ π ∧ ∀ a,
            (H q a).perm = π)) ∧
      jacobianDet9 ζ (fun i => σ i x₀) g localData22 ≠ 0 ∧ (∀ a, (localData22 a).perm = 1 ∧ (localData22 a).IsAdmissible12) ∧
      s * (StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-normalizedValue2 (w q) q (jacobianDet9 ζ (fun i => σ i x₀) g (H q)) -
          nonunitBaseIndicator ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (jacobianDet9 ζ (fun i => σ i x₀) g localData22)‖

def OrbitValueInvariance : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : OrbitIndex d),
    IsPrimitiveRoot ζ d.factorial → b.IsAdmissible12 → RealizesPermutation ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (OrbitIndex d)

abbrev FrameLabel (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ OrbitIndex d ⊕ OrbitIndex d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure ModelSpecialization {s : ℕ} {Φ B : Type} (𝓜 : ImportedModel Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type)
    [Field L]
    [NumberField L] (ϑ : L) : Prop where
  published_result : 𝓜.IsGradeExposed Empty.elim
  ne : evalParameters Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (evalParameters Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (evalParameters Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (evalParameters Empty.elim fun i => (t i : L))).Splits
  root : evalConstraintExpr Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def TranslationBoundOfModelEstimates (d : ℕ) (growth12 : ℕ → ℕ) (heightBound30 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : ImportedModel Empty s (FrameLabel d s S) S) (X b m : ℕ) (J : ℝ)
      (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → pairConsistencyIndicator L)
    (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → SmallModel3 X b 𝓜 → heightBound30 b m * Real.log X ≤ J →
        ModelSpecialization 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i,
        IsFixedByInertia (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (normalizedValue2 (w q) q (𝓜.val Empty.elim t ϑ (𝓜.twistedBlock (β q))) -
        𝓜.firstErrorBound Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.twistedBlock βi))‖ →
    IsTranslationBound (growth12 b) m J t

def lmulCharpolyCoeffs {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def HasBoundedRelation (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ Small2 X κ H ∧ aeval t H = 0

structure SumProductState (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j,
      (right i j).natAbs ≤ X ^ b
  scale : ℤ
  scaleBound7 : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  eqnSpec : ∀ i, (eqn i).Monic ∧ SmallUnivariate X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def SumProductState.leftCoordinates2 {X b s r d : ℕ} {a : Fin d → ℚ} (S : SumProductState X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def RestrictedCoordinateHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : SumProductState X b s r (lmulCharpolyCoeffs d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ StatementData.ht x₀ →
    ∀ i, Height.logHeight₁ (S.leftCoordinates2 i) ≤ G b * StatementData.ht x₀

def SmallRelationOrModel (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S₀ : SumProductState X b s r (lmulCharpolyCoeffs d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    HasBoundedRelation X (G b) S₀.leftCoordinates2 ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L))
        (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s))
      (𝓜 : ImportedModel Empty s (FrameLabel d s S) S),
      SmallModel3 X (G b) 𝓜 ∧ ModelSpecialization 𝓜 (G b) S₀.leftCoordinates2 L ϑ ∧ ForGenericSequence ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → OrbitIndex d, jacobianDet9 ζ (fun i => σ i x₀) g H ≠ 0 →
          ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.leftCoordinates2 ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.leftCoordinates2 ϑ (𝓜.twistedBlock β) * jacobianDet9 ζ (fun i => σ i x₀) g H) ^ 2 = 1

end ArithmeticCore.UniformSelection.HeightDescent

end

end

section

namespace ArithmeticCore.UniformSelection.HeightDescent

theorem pow_le_pow_of_le_of_le2 {X X' b b' : ℕ} (hX : 1 ≤ X) (hXBound9 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left hXBound9 b')

theorem Small2.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Small2 X b P) (hX : 1 ≤ X)
    (hXBound9 : X ≤ X') (hb : b ≤ b') : Small2 X' b' P :=
  ⟨h.1.trans hb, h.2.trans (pow_le_pow_of_le_of_le2 hX hXBound9 hb)⟩

theorem SmallUnivariate.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : SmallUnivariate X b q) (hX : 1 ≤ X) (hXBound9 : X ≤ X') (hb : b ≤ b') : SmallUnivariate X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX hXBound9 hb⟩

def SumProductState.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : SumProductState X b s r a) (hX : 1 ≤ X)
    (hXBound9 : X ≤ X')
    (hb : b ≤ b') : SumProductState X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (pow_le_pow_of_le_of_le2 hX hXBound9 hb),
    fun i j => (S.inv.2.2.2 i j).trans (pow_le_pow_of_le_of_le2 hX hXBound9 hb)⟩
  scale := S.scale
  scaleBound7 := ⟨S.scaleBound7.1, S.scaleBound7.2.trans (pow_le_pow_of_le_of_le2 hX hXBound9 hb)⟩
  eqn := S.eqn
  eqnSpec := fun i => ⟨(S.eqnSpec i).1, (S.eqnSpec i).2.1.mono hX hXBound9 hb, (S.eqnSpec i).2.2⟩

end ArithmeticCore.UniformSelection.HeightDescent

end

section

noncomputable section
namespace ArithmeticCore.UniformSelection.HeightDescent
open MvPolynomial IntermediateField

abbrev IntegerPolynomialRing (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev RationalFunctionField4 (s : ℕ) := FractionRing (IntegerPolynomialRing s)
abbrev FunctionFieldAlgebraicClosure (s : ℕ) := AlgebraicClosure (RationalFunctionField4 s)
abbrev IntermediateFunctionField (s : ℕ) := IntermediateField (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s)

def coordinateVariable2 {s : ℕ} (K : IntermediateFunctionField s) (i : Fin s) : K :=
  algebraMap (RationalFunctionField4 s) K (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) (MvPolynomial.X i))

structure CoordinateDerivations {s : ℕ} (K : IntermediateFunctionField s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (coordinateVariable2 K j) = if i = j then 1 else 0

def CoordinateDerivations.det {s : ℕ} {K : IntermediateFunctionField s} (𝒟 : CoordinateDerivations K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det

end ArithmeticCore.UniformSelection.HeightDescent

end

end

section

noncomputable section
namespace ArithmeticCore.UniformSelection.HeightDescent
open MvPolynomial

variable {σ : Type}

theorem coeff_l1_norm_eq_sum_of_support_subset {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    coeffNatAbsSum5 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem coeff_l1_norm_add_le (P Q : MvPolynomial σ ℤ) : coeffNatAbsSum5 (P + Q) ≤ coeffNatAbsSum5 P + coeffNatAbsSum5 Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset (support_add (p := P) (q := Q)),
    coeff_l1_norm_eq_sum_of_support_subset (Finset.subset_union_left (s₂ := Q.support)),
    coeff_l1_norm_eq_sum_of_support_subset (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _

theorem coeff_l1_norm_neg (P : MvPolynomial σ ℤ) : coeffNatAbsSum5 (-P) = coeffNatAbsSum5 P := by
  simp [coeffNatAbsSum5, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem coeff_l1_norm_monomial (m : σ →₀ ℕ) (c : ℤ) : coeffNatAbsSum5 (monomial m c) = c.natAbs := by
  classical
  unfold coeffNatAbsSum5
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]

theorem coeff_l1_norm_zero : coeffNatAbsSum5 (0 : MvPolynomial σ ℤ) = 0 := by simp [coeffNatAbsSum5]

theorem coeff_l1_norm_one : coeffNatAbsSum5 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, coeff_l1_norm_monomial]; rfl

theorem coeff_l1_norm_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffNatAbsSum5 (f j) := by
  classical
  refine Finset.induction_on s (by simp [coeff_l1_norm_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coeff_l1_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_l1_norm_mul_le (P Q : MvPolynomial σ ℤ) : coeffNatAbsSum5 (P * Q) ≤ coeffNatAbsSum5 P * coeffNatAbsSum5 Q := by
  calc coeffNatAbsSum5 (P * Q)
      = coeffNatAbsSum5 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, coeffNatAbsSum5 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        coeff_l1_norm_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (coeff_l1_norm_sum_le _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => coeff_l1_norm_monomial _ _))
    _ = coeffNatAbsSum5 P * coeffNatAbsSum5 Q := by
        unfold coeffNatAbsSum5
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem coeff_l1_norm_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) : coeffNatAbsSum5 (P ^ k) ≤ coeffNatAbsSum5 P ^ k := by
  induction k with
  | zero => simp [coeff_l1_norm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coeff_l1_norm_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, coeffNatAbsSum5 (f j) := by
  classical
  refine Finset.induction_on s (by simp [coeff_l1_norm_one]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem aeval_monomial_bounds2 {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, Small2 X b (Q i))
    (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      coeffNatAbsSum5 (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have hProd : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have hSumSupport : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [hProd, hSumSupport]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (coeff_l1_norm_mul_le _ _).trans ?_
    rw [C_apply, coeff_l1_norm_monomial]
    refine Nat.mul_le_mul_left _ ((coeff_l1_norm_prod_le _ _).trans ?_)
    calc ∏ i ∈ m.support, coeffNatAbsSum5 (Q i ^ m i) ≤ ∏ i ∈ m.support, (X ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (coeff_l1_norm_pow_le _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = X ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

end ArithmeticCore.UniformSelection.HeightDescent

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IntegralCoefficientBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.WittPolynomialInputs

def slot_optional_label_card_le {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def ScaledLevelEstimates : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
      lam f * B f * d f + mu f * u f = 1 ∧
      integerLogHeight (u f) ≤ integerLogHeight (a f) ∧ integerLogHeight (A f) ≤ integerLogHeight (a f) ∧ integerLogHeight (B f) ≤ integerLogHeight b ∧ integerLogHeight (lam f) ≤ integerLogHeight (a f) ∧
               integerLogHeight (mu f) ≤ integerLogHeight b + integerLogHeight (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, integerLogHeight (u f)
abbrev GridBoundary (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def gridBoundaryMonomial (σ ν : Type) (T : Finset φ) : MvPolynomial (GridBoundary σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
end

end ArithmeticCore.UniformSelection.IntegralCoefficientBound

end

end
