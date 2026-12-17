/- Reading edition
Packages sequences of number field dynamical data into an ultraproduct limit map, then
states the component implications and assembles them into the final flatness improvement
for preperiodic curve chains.
-/

import P.AdditionalResults.P.PreperiodicCurveChainReductions
import P.AdditionalResults.D.DynamicalPrimeReductionStatements
import P.AdditionalResults.U.UltrapowerPolynomialSlices
import P.AdditionalResults.G.GeneralPositionAndHomogeneousMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.TraceForms
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open BoundContext (algebraicTupleLogHeight InfiniteDepthScaling)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 ConjugateDefinedOver PeriodicPointsDense PrimeDivisorDescent)
noncomputable section

structure HeightDescentDatum (δ n : ℕ) : Type 1 where
  K : Type
  [kerFixedField : Field K]
  [binaryEquiv : NumberField K]
  f : ProjectiveEndomorphism K δ
  σ : K →+* Qbar
  (D J : ℕ)
  C : PreperiodicCurveChain f σ n D (n * (finrank ℚ K * D) ^ n) (3 * J)
  g : GL (Fin 3) Qbar
  (U τ : ℝ)
  hundred_le_lam : n * D ^ n ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : Flat f σ g U
  low : ∀ j ≤ 3 * J, ActiveKeysBounded τ (C.X j)
  badLocus : ¬ ∃ g', Flat f σ g' (n * (D : ℝ) ^ n * (τ + U / (δ : ℝ) ^ J))
attribute [instance] HeightDescentDatum.kerFixedField HeightDescentDatum.binaryEquiv
structure DescentSequence (δ : ℕ) : Type 1 where
  two : 2 ≤ δ
  d : ∀ n, HeightDescentDatum δ n
  j₀ : ℕ → ℕ
  joinShiftedUnit : ∀ i, ∀ᶠ n in hyperfilterNat, i ≤ j₀ n ∧ j₀ n + i ≤ 2 * (d n).J ∧ (d n).C.m (j₀ n + i) ≤ δ * (d n).C.m (j₀ n)

abbrev degree_scaleCols_le : InfiniteDepthScaling := ⟨ℕ, hyperfilter ℕ, fun n => n,
  tendsto_natCast_atTop_atTop.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)⟩
abbrev Q : Type := degree_scaleCols_le.Q
instance : Algebra Qbar Q := (fun σ : InfiniteDepthScaling => (inferInstance : Algebra Qbar σ.Q)) degree_scaleCols_le
def EventuallyHeightBounded (D : ℕ → ℕ) (w : ℕ → ℝ) (a : Q) : Prop := ∃ c : ℕ, ∀ᶠ n in hyperfilterNat, algebraicTupleLogHeight ![1, germRep a n] ≤ c * (D n : ℝ) ^ c * w n
def basisThreePointLimit (D : ℕ → ℕ) (w : ℕ → ℝ) : Subfield Q := Subfield.closure {a | EventuallyHeightBounded D w a}
abbrev hMulBound6 : Type := Projectivization Qbar (Fin 2 → Qbar)
abbrev Place2 : Type := Germ hyperfilterNat hMulBound6
def Place2.at (a : Place2) (n : ℕ) : hMulBound6 := germRep a n
def IsSingularPoint (G : ArithmeticCompatibleForms Qbar 1) (t : Fin 2 → Qbar) : Prop := eval t G = 0 ∧ ∀ i, eval t (pderiv i G) = 0

namespace DescentSequence
variable {δ : ℕ} (S : DescentSequence δ)
def level2 (n : ℕ) (j : ℤ) : ℕ := (S.j₀ n + j).toNat
def m (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.m (S.level2 n j)
def ι (n : ℕ) (j : ℤ) (i : Fin 3) : ArithmeticCompatibleForms Qbar 1 := map (S.d n).σ (((S.d n).C.C (S.level2 n j)).ι i)
def hK6 : Subfield Q := Subfield.closure {a | ∀ᶠ n in hyperfilterNat, germRep a n ∈ (S.d n).σ.range}
abbrev LimitAlgebraicClosure : Type := algebraicClosure S.hK6 Q
instance : IsAlgClosed S.LimitAlgebraicClosure := (algebraicClosure.isAlgClosure S.hK6 Q).isAlgClosed
def boundedLimitSubfield : Subfield S.LimitAlgebraicClosure :=
  (basisThreePointLimit (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J).comap (algebraMap S.LimitAlgebraicClosure Q)
def specializePoly {τ : Type} (n : ℕ) (A : MvPolynomial τ S.LimitAlgebraicClosure) : MvPolynomial τ Qbar := composeLeft n (map (algebraMap S.LimitAlgebraicClosure Q) A)
def isLimitMap (f : ArithmeticBackground.HomogeneousSelfMap S.LimitAlgebraicClosure 2) : Prop := f.d = δ ∧ ∀ᶠ n in hyperfilterNat, ∀ i, S.specializePoly n (f.F i) = map (S.d n).σ ((S.d n).f.F i)
def Y (j : ℤ) : Set (PointParamIndex → S.LimitAlgebraicClosure) := {z | ∀ᶠ n in hyperfilterNat, ∃ t ∈ (S.d n).C.X (S.level2 n j),
  germFamilyRep n (fun i => (z i : Q)) = Sum.elim (point2 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)}
def p (j : ℤ) (a : Place2) (i : Fin 3) : Q := ((fun n => point2 (S.ι n j) (a.at n).rep i : ℕ → Qbar) : Q)
def φ (j : ℤ) (a : Place2) : Place2 := ((fun n => Projectivization.mk Qbar _
  ((((S.d n).C.φ (S.level2 n j)).map (S.d n).σ).arithmeticAction_ne_zero (a.at n).rep_nonzero) : ℕ → hMulBound6) : Place2)
def N (j : ℤ) (s : Set Place2) : Prop :=
  ∀ c : ℕ, ∃ T : ℕ → Finset hMulBound6, (∀ᶠ n in hyperfilterNat, c * (T n).card ≤ S.m n j) ∧ ∀ a ∈ s, ∀ᶠ n in hyperfilterNat, a.at n ∈ T n
def Z₂ (j : ℤ) (A : ArithmeticCompatibleForms S.LimitAlgebraicClosure 2) : Set Place2 := {a | ∀ᶠ n in hyperfilterNat, IsSingularPoint (bind₁ (S.ι n j) (S.specializePoly n A)) (a.at n).rep}
def TendsToInfinity : Prop := Tendsto (fun n => S.m n 0) hyperfilterNat atTop
end DescentSequence

def ForAllLimitMaps (P : ∀ {δ : ℕ} (S : DescentSequence δ), ArithmeticBackground.HomogeneousSelfMap S.LimitAlgebraicClosure 2 → Prop) : Prop := ∀ δ (S : DescentSequence δ) f, S.isLimitMap f → P S f

def LimitMapExists : Prop := ∀ δ, 2 ≤ δ → (∀ n, Nonempty (HeightDescentDatum δ n)) → ∃ (S : DescentSequence δ) (f : ArithmeticBackground.HomogeneousSelfMap S.LimitAlgebraicClosure 2), S.isLimitMap f
def LieEnvelopeDimensionCondition : Prop := ForAllLimitMaps fun S f => IsRelAlgClosed2 S.boundedLimitSubfield ∧ ¬ ConjugateDefinedOver S.boundedLimitSubfield f.d f.F
def LimitSlicesRigid : Prop := ForAllLimitMaps fun S f => ∀ j, ExtendedDegreeCondition f (S.Y j)
def UniformCurveHeightBound : Prop := ∀ δ b, 2 ≤ δ → ∃ c : ℕ, ∀ n (d : HeightDescentDatum δ n), c ≤ n → ∀ (q : ArithmeticCompatibleForms Qbar 2) (H : ℝ) (j r : ℕ) (t : CoordSpace Qbar 1),
  CoordDual q → q.totalDegree ≤ b → (∀ y, eval (d.g.1 *ᵥ y) q = 0 → eval (d.g.1 *ᵥ d.f.up d.σ y) q = 0) →
  algebraicTupleLogHeight (fun α : q.support => q.coeff α) ≤ H → r ≤ b → j + b ≤ 2 * d.J →
  eval (d.g.1 *ᵥ (d.f.up d.σ)^[r] ((d.C.C j).point2 t)) q = 0 → algebraicTupleLogHeight t ≤ c * (d.D : ℝ) ^ c * (d.τ + (d.U + H) / (δ : ℝ) ^ d.J)
def LimitRatiosInHeightField : Prop := ForAllLimitMaps fun S f => RatiosInSubfield f S.boundedLimitSubfield (S.Y 0)
def DenseOrBoundedSteps : Prop := ForAllLimitMaps fun S f => (S.TendsToInfinity → AvoidsForms (S.Y 0)) ∧ (¬ S.TendsToInfinity → ∃ b m ι q φ, boundedStepSet f S.boundedLimitSubfield b m ι q φ fun j => S.Y j)
def UniformCommonZeroCount : Prop := ∀ s : Finset Q, ∃ C : ℕ, ∀ (m : ℕ → ℕ) (ι : ℕ → Fin 3 → ArithmeticCompatibleForms Qbar 1) (q : ℕ → ArithmeticCompatibleForms Qbar 2),
  (∀ n, pairConsistencyIndicator (m n) (ι n) (q n)) → Tendsto m hyperfilterNat atTop → ∀ A : ArithmeticCompatibleForms Q 2, CoordDual A → Support2 (Subfield.closure s) A →
  (∀ B, CoordDual B → Support2 (Subfield.closure s) B → IsRelPrime A B → ∀ᶠ n in hyperfilterNat, ∃ T : Finset hMulBound6, T.card ≤ C * m n ∧
    ∀ a : hMulBound6, eval (point2 (ι n) a.rep) (composeLeft n A) = 0 → eval (point2 (ι n) a.rep) (composeLeft n B) = 0 → a ∈ T) ∧
  (Squarefree A → ∀ᶠ n in hyperfilterNat, ∃ T : Finset hMulBound6, T.card ≤ C * m n ∧ ∀ a : hMulBound6, IsSingularPoint (bind₁ (ι n) (composeLeft n A)) a.rep → a ∈ T)
def LimitChainCoefficientData : Prop := ForAllLimitMaps fun S f => S.TendsToInfinity → ∃ e, OrbitFamilyData f S.p S.φ e S.N S.Z₂
def FieldOfDefinitionExists : Prop := ForAllLimitMaps fun S f => S.TendsToInfinity → ∃ O, BoundedFieldOfDefinition2 f {A | ∀ j, S.N j {a | aeval (S.p j a) A = 0}} O

def RigidityFromPreperiodicCount : Prop := DynamicalHeightBounds.PreperiodicPointCountBound → LimitSlicesRigid
def HeightBoundFromColumns : Prop := CurveParamFacts → UniformCurveHeightBound
def RatioFieldFromInputs : Prop := PullbackPrimeFacts → PeriodicPointsDense → PrimeDivisorDescent → UniformCurveHeightBound → LimitRatiosInHeightField
def DenseOrStepsFromRigidity : Prop := CurveParamFacts → LimitSlicesRigid → DenseOrBoundedSteps
def CountBoundFromDerivationHeight : Prop := derivationHeightEstimate → CurveParamFacts → UniformCommonZeroCount
def ChainDataFromCountBound : Prop := PullbackPrimeFacts → CurveParamFacts → UniformCommonZeroCount → LimitChainCoefficientData
def FieldDataFromColumns : Prop := CurveParamFacts → FieldOfDefinitionExists

theorem curve_chain_flatness_of_components (w : LimitMapExists) (e : LieEnvelopeDimensionCondition) (fx : LimitSlicesRigid) (t : LimitRatiosInHeightField) (b : DenseOrBoundedSteps) (n : LimitChainCoefficientData) (s : FieldOfDefinitionExists) (h7 : FrameGluingFromChainData) (g : BoundedRepresentationExists) (p : EventuallyThreeBranch)
    (hBLe14 : FrameGluingFromApproximation) : curveChainFlatnessImprovement := fun δ h2 => by
  by_contra h
  push Not at h
  obtain ⟨S, f, hf⟩ := w δ h2 fun n => by
    obtain ⟨K, _, _, f, σ, D, J, C, g, U, τ, a1, a2, a3, hIterAckFour, hIterAckFive, hAckFourSix⟩ := h n n
    exact ⟨⟨K, f, σ, D, J, C, g, U, τ, a1, ⟨a2, a3⟩, hIterAckFour, hIterAckFive, fun ⟨g', h⟩ => hAckFourSix g' h⟩⟩
  have d2 : 2 ≤ f.d := h2.trans_eq hf.1.symm
  obtain ⟨c, e⟩ := e δ S f hf
  by_cases u : S.TendsToInfinity
  · obtain ⟨_, n⟩ := n δ S f hf u
    obtain ⟨_, s⟩ := s δ S f hf u
    exact e (h7 _ _ f d2 _ _ _ _ _ _ _ _ _ n s c ((b δ S f hf).1 u) (t δ S f hf) (fx δ S f hf 0))
  · obtain ⟨_, _, _, _, _, b⟩ := (b δ S f hf).2 u
    obtain ⟨Ω, _, _, _, _, _, _, _, _, g⟩ := g _ f d2 _ _ _ _ _ _ _ c b
    obtain ⟨_, p⟩ := p _ Ω f d2 _ _ _ _ _ _ _ g
    exact e (hBLe14 _ Ω f d2 _ _ _ _ _ _ _ _ c g p)

end
end SupplementaryConditions.TraceForms
