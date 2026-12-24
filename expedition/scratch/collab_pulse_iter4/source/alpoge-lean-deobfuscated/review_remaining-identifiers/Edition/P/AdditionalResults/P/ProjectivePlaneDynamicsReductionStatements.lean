/- Reading edition
Defines projective-plane endomorphism data, height frames, curve-chain structures and many
Prop-valued intermediate statements about pullback dependence, invariant curves and degree
growth, which together reduce a main emptiness claim.
-/

import P.AdditionalResults.P.ProjectiveDynamicsEstimateReductions
import P.AdditionalResults.D.DefinableFamiliesAndAlgebraicHeightStatements
import P.AdditionalResults.F.FlatnessImprovementAssembly
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConsequences.C
open MvPolynomial Module Matrix SupplementaryConditions.TraceForms
open ArithmeticBackground (Qbar FixedSlotDegreeForms CoordDual)
open BoundContext (algebraicTupleLogHeight)
noncomputable section

abbrev ProjectiveSelfMap (N : ℕ) : Type := ArithmeticBackground.HomogeneousSelfMap Qbar N
abbrev AlgebraicForms (N : ℕ) : Type := FixedSlotDegreeForms Qbar N
abbrev ProjCoords (N : ℕ) : Type := Fin (N + 1) → Qbar
def FrameReduction (f : ProjectiveSelfMap 2) (y : ProjCoords 2) : Prop := ∃ (m n : ℕ) (c : Qbar), m < n ∧ f.map_mem2^[n] y = c • f.map_mem2^[m] y
def TriBits (f : ProjectiveSelfMap 2) (g : GL (Fin 3) Qbar) (U : ℝ) : Prop := ∀ y, FrameReduction f y → algebraicTupleLogHeight (g.1 *ᵥ y) ≤ U
def homogeneousComponent_bind (A : AlgebraicForms 2) : ℝ := algebraicTupleLogHeight fun α : A.support => A.coeff α
def Condition (f : ProjectiveSelfMap 2) (H : ℝ) : Prop := 2 ≤ f.d ∧ 1 ≤ H ∧ TriBits f 1 H ∧ ∀ i α, algebraicTupleLogHeight ![1, (f.F i).coeff α] ≤ H
def IsBoundedDualForm (k : ℕ) (A : AlgebraicForms 2) : Prop := CoordDual A ∧ A.totalDegree ≤ k
def IsHomogeneousPair (e : ℕ) (A : Fin 2 → AlgebraicForms 2) : Prop := ∀ i, (A i).IsHomogeneous e
def CommutesWithPullback (f : ProjectiveSelfMap 2) (e : ℕ) (A : Fin 2 → AlgebraicForms 2) (ψ : ProjectiveSelfMap 1) : Prop := IsHomogeneousPair e A ∧ ψ.d = f.d ∧ ∀ i, f.pull (A i) = bind₁ A (ψ.F i)
def DependsOnAtMost {κ : Type} [Field κ] (A B : Fin 2 → FixedSlotDegreeForms κ 2) : Prop := ¬ AlgebraicIndependent κ ![survives (A 0) (A 1), survives (B 0) (B 1)]
def extendedDegree (k : ℕ) (ι : Fin 3 → AlgebraicForms 1) (A : Fin 2 → AlgebraicForms 2) : Prop := ∃ (k' : ℕ) (a : Fin 2 → AlgebraicForms 1), k' ≤ k ∧ a ≠ 0 ∧
  (∀ i, (a i).IsHomogeneous k') ∧ ∑ i, a i * bind₁ ι (A i) = 0
def pulledZeroSet (ι : Fin 3 → AlgebraicForms 1) (A : AlgebraicForms 2) : Set hMulBound6 := {a | eval (point2 ι a.rep) A = 0}
def JacobianDegenerateAt (ι : Fin 3 → AlgebraicForms 1) (t : ProjCoords 1) : Prop := ¬ LinearIndependent Qbar fun (s : Fin 2) (i : Fin 3) => eval t (pderiv s (ι i))
def IsNonrecurrentPrime (f : ProjectiveSelfMap 2) (E : AlgebraicForms 2) (L : ℕ) : Prop := Prime E ∧ CoordDual E ∧
  ∀ s t, s < t → t ≤ L → ∀ V, Prime V → E ∣ (f.pow s).pull V → ¬ E ∣ (f.pow t).pull V
def FourPointHypotheses (β : ℕ) (E : Fin 4 → AlgebraicForms 2) : Prop := (∀ i, Prime (E i) ∧ IsBoundedDualForm β (E i)) ∧ ∀ i j, E i ∣ E j → i = j
def IsCoordinateColumn (f : ProjectiveSelfMap 2) (J β : ℕ) (H : ℝ) : Prop := ∃ E V : Fin 4 → AlgebraicForms 2, FourPointHypotheses β E ∧
  ∀ i, IsBoundedDualForm β (V i) ∧ homogeneousComponent_bind (V i) ≤ H ∧ E i ∣ (f.pow J).pull (V i)
def DividesBoundedPullbacks {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (f : ArithmeticBackground.HomogeneousSelfMap κ 2) (b n : ℕ) (q : FixedSlotDegreeForms Ω 2) : Prop :=
  CoordDual q ∧ ∀ i ≤ n, ∃ r, CoordDual r ∧ r.totalDegree ≤ b ∧ q ∣ SupplementaryConditions.TraceForms.up Ω (f.pow i) r
structure TaggedSlotIndex (E : Fin 4 → AlgebraicForms 2) (e r : ℕ) (M : Fin (r + 3) → AlgebraicForms 2) : Prop where
  mon : ∀ k, ∃ (c : Qbar) (a : Fin 4 → ℕ), c ≠ 0 ∧ M k = C c * ∏ i, E i ^ a i
  hom : ∀ k, (M k).IsHomogeneous e
  sum : ∑ k, M k = 0
  ind : LinearIndependent Qbar fun k : Fin (r + 2) => M k.succ
def formsOneTwo {r : ℕ} (M : Fin (r + 3) → AlgebraicForms 2) : Fin 2 → AlgebraicForms 2 := ![M 1, M 2]
def residue_partition_sum_mem (A : Fin 2 → AlgebraicForms 2) (G : AlgebraicForms 2) : AlgebraicForms 2 := (of fun i j : Fin 3 => pderiv j (![A 0, A 1, G] i)).det
def residueCrossProduct (A H : Fin 2 → AlgebraicForms 2) : Fin 2 → AlgebraicForms 2 := ![residue_partition_sum_mem A (H 0) * H 1, residue_partition_sum_mem A (H 1) * H 0]
def DividesLinearCombination (A : Fin 2 → AlgebraicForms 2) (E : AlgebraicForms 2) : Prop := ∃ c : Fin 2 → Qbar, c ≠ 0 ∧ E ∣ ∑ i, c i • A i
def AdmissibleResiduePair (A H : Fin 2 → AlgebraicForms 2) : Prop := (∀ i, Prime (H i) ∧ CoordDual (H i) ∧ ¬ H i ∣ residue_partition_sum_mem A (H i)) ∧ ¬ H 0 ∣ H 1

def ex (δ : ℕ) : ℕ := T (220 * δ) δ
structure Datum2 (δ n : ℕ) : Type 1 where
  K : Type
  [kerFixedField : Field K]
  [binaryEquiv : NumberField K]
  f : SupplementaryConditions.ProjectiveEndomorphism K δ
  σ : K →+* Qbar
  (D J : ℕ)
  C : SupplementaryConditions.PreperiodicCurveChain f σ n D (n * (finrank ℚ K * D) ^ ex δ) (3 * J)
  g : GL (Fin 3) Qbar
  (U τ : ℝ)
  hundred_le_lam : n * D ^ ex δ ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : SupplementaryConditions.Flat f σ g U
  low : ∀ j ≤ 3 * J, SupplementaryConditions.ActiveKeysBounded τ (C.X j)
  badLocus : ¬ ∃ g', SupplementaryConditions.Flat f σ g' (n * (D : ℝ) ^ ex δ * (τ + U / (δ : ℝ) ^ J))
attribute [instance] Datum2.kerFixedField Datum2.binaryEquiv
structure PullbackChain (f : ProjectiveSelfMap 2) (R : ℕ) where
  m : ℕ → ℕ
  ι : ℕ → Fin 3 → AlgebraicForms 1
  q : ℕ → AlgebraicForms 2
  φ : ℕ → ProjectiveSelfMap 1
  pr : ∀ j, pairConsistencyIndicator (m j) (ι j) (q j)
  step : ∀ j < R, (φ j).d * m (j + 1) = f.d * m j ∧ (φ j).d ≤ f.d ^ 2 ∧
    ∃ c : Qbar, c ≠ 0 ∧ ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (f.F i)
  ne : ∀ i ≤ R, ∀ j ≤ R, q i ∣ q j → i = j
structure squareSite (f : ProjectiveSelfMap 2) (n J : ℕ) extends PullbackChain f (3 * J) where
  D : ℕ
  (U θ : ℝ)
  X : ℕ → Set (ProjCoords 1)
  scaleChain : Condition f U
  le : ∀ j ≤ 3 * J, m j ≤ D
  hundred_le_lam : n * D ^ ex f.d ≤ f.d ^ J
  pos : 1 ≤ θ
  gen : ∀ j ≤ 3 * J, SupplementaryConditions.GeneralPosition2 (n * D) (X j)
  maps : ∀ j < 3 * J, ∀ t ∈ X j, ∃ c : Qbar, c ≠ 0 ∧ c • (φ j).map_mem2 t ∈ X (j + 1)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, algebraicTupleLogHeight t ≤ θ
  t1 : ∀ j ≤ 2 * J, ∀ (k : ℕ) V, IsBoundedDualForm k V → homogeneousComponent_bind V ≤ k * U → ¬ q (j + J) ∣ V → ∀ t,
    eval (point2 (ι j) t) ((f.pow J).pull V) = 0 → algebraicTupleLogHeight t ≤ (k + 2) ^ 3 * θ
  t2 : ∀ i ≤ 2 * J, ∀ j ≤ 2 * J, i ≠ j → ∀ t, eval (point2 (ι j) t) (q i) = 0 → algebraicTupleLogHeight t ≤ θ
  hEstimate13 : ∀ j ≤ 2 * J, ∀ k ≤ J, ∀ t, JacobianDegenerateAt (fun i => bind₁ (ι j) ((f.pow k).F i)) t → algebraicTupleLogHeight t ≤ θ
  one : ∀ j ≤ 3 * J, ∀ (l k : ℕ) (G : AlgebraicForms 2) (Z : Set (ProjCoords 2)), 0 < l → IsBoundedDualForm k G → k * f.d ^ l ≤ n → (∀ y ∈ Z, eval y G = 0) →
    (∀ y ∈ Z, ∀ c : Qbar, c • y ∈ Z) → (∀ y, y ∈ Z ↔ (f.pow l).map_mem2 y ∈ Z) → {a : hMulBound6 | point2 (ι j) a.rep ∈ Z}.Subsingleton
  fx : ∀ l e A ψ, 0 < l → T 40 (f.d + l + e) ≤ n → CommutesWithPullback (f.pow l) e A ψ → ∀ j ≤ 3 * J, extendedDegree 0 (ι j) A
  badLocus : ∀ g, ¬ TriBits f g (n * D * θ)
def squareSite.IsAdaptedHeightBound {f n J} (c : squareSite f n J) (k : ℕ) (A : Fin 2 → AlgebraicForms 2) (j : ℕ) : Prop :=
  SupplementaryConditions.IsAdapted k (c.X j) fun t => algebraicTupleLogHeight (fun i => eval (point2 (c.ι j) t) (A i)) ≤ k * c.D * c.θ

def ExtendedDegreeCondition : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ n D m l e : ℕ) (f : SupplementaryConditions.ProjectiveEndomorphism K δ) (σ : K →+* Qbar) (C : SupplementaryConditions.ParametrizedPlaneCurve σ m)
  (X : Set (SupplementaryConditions.CoordSpace K 1)) (F : ProjectiveSelfMap 2) A ψ, 2 ≤ δ → F.d = δ → (∀ i, F.F i = map σ (f.F i)) → m ≤ D →
  SupplementaryConditions.GeneralPosition2 (n * (finrank ℚ K * D) ^ 1100) X → (∀ t ∈ X, f.FrameReduction fun i => eval t (C.ι i)) → 0 < l → T 40 (δ + l + e) ≤ n →
  CommutesWithPullback (F.pow l) e A ψ → extendedDegree 0 (fun i => map σ (C.ι i)) A
def SquareSiteExistence : Prop := ∀ δ n, 2 ≤ δ → T 30 δ ≤ n → ∀ d : Datum2 δ (n * n), ∃ f : ProjectiveSelfMap 2, f.d = δ ∧ Nonempty (squareSite f n d.J)
def ChainCompositionLaw : Prop := ∀ f R (c : PullbackChain f R) j k, j + k ≤ R → (comp (fun i => c.φ (j + i)) k).d * c.m (j + k) = f.d ^ k * c.m j ∧
  ∃ a : Qbar, a ≠ 0 ∧ ∀ i, (comp (fun i => c.φ (j + i)) k).pull (c.ι (j + k) i) = C a * bind₁ (c.ι j) ((f.pow k).F i)
def PullbackDegreeLowerBound : Prop := ∀ (F : ProjectiveSelfMap 2) (Φ : ProjectiveSelfMap 1) m ι q (ι' : Fin 3 → AlgebraicForms 1) (a : Qbar), pairConsistencyIndicator m ι q → a ≠ 0 →
  (∀ i, Φ.pull (ι' i) = C a * bind₁ ι (F.F i)) → (pulledZeroSet ι F.base_scale_input).Subsingleton → Φ.d < 2 * m
def SurvivorAlgebraicRelation : Prop := ∀ (κ : Type) [Field κ] (e : ℕ) (A B : Fin 3 → FixedSlotDegreeForms κ 2) (d : Fin 3 → ℕ), (∀ i, d i ≤ e ∧ B i ≠ 0 ∧
  (A i).IsHomogeneous (d i) ∧ (B i).IsHomogeneous (d i)) → ∃ R : MvPolynomial (Fin 3) κ, R ≠ 0 ∧ R.totalDegree ≤ T 2 e ∧
    aeval (fun i => survives (A i) (B i)) R = 0
def ExtendedDegreeBound : Prop := ∀ e d d' A B, d ≤ e → d' ≤ e → IsHomogeneousPair d A → IsHomogeneousPair d' B → ¬ DependsOnAtMost A B → ∃ G, IsBoundedDualForm (T 4 e) G ∧
  ∀ m ι q k, pairConsistencyIndicator m ι q → ¬ q ∣ G → extendedDegree k ι A → extendedDegree k ι B → m ≤ T 4 e * k
def PullbackDependenceSemiconjugacy : Prop := ∀ (f : ProjectiveSelfMap 2) e P, 2 ≤ f.d → IsHomogeneousPair e P → LinearIndependent Qbar P → DependsOnAtMost P (fun i => f.pull (P i)) →
  (∃ e' ≤ e, ∃ A ψ, CommutesWithPullback f e' A ψ ∧ ∃ (ρ : ProjectiveSelfMap 1) (h : AlgebraicForms 2), ∀ i, P i = h * bind₁ A (ρ.F i)) ∧
    (Prime (P 0) → ∃ ψ, CommutesWithPullback f e P ψ)
def FrameGluingCriterion : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (k₀ : Subfield k) (f : ArithmeticBackground.HomogeneousSelfMap k 2) (e : ℕ)
  (P : Fin 2 → FixedSlotDegreeForms k 2) (Y : Set (Fin 3 → k)), SupplementaryConditions.ThetaHeights.IsRelAlgClosed2 k₀ → 2 ≤ f.d → (∀ i, (P i).IsHomogeneous e) →
  ¬ DependsOnAtMost P (fun i => f.pull (P i)) → SupplementaryConditions.GeneralPosition2 (T 4 (e + f.d)) Y →
  (∀ y ∈ Y, ∀ i ≤ 2, ∃ a ∈ k₀, eval (f.map_mem2^[i] y) (P 0) = a * eval (f.map_mem2^[i] y) (P 1)) → SupplementaryConditions.ThetaHeights.ConjugateDefinedOver k₀ f.d f.F
def CoefficientHeightFrameBound : Prop := ∀ (f : ProjectiveSelfMap 2) (H : ℝ), 2 ≤ f.d → 1 ≤ H → (∀ i α, algebraicTupleLogHeight ![1, (f.F i).coeff α] ≤ H) → TriBits f 1 ((T 10 f.d : ℕ) * H)
def SmallOrbitHeightFrameExists : Prop := ∀ (f : ProjectiveSelfMap 2) e P (Y : Set (ProjCoords 2)) (H : ℝ), 2 ≤ f.d → 1 ≤ H → IsHomogeneousPair e P → ¬ DependsOnAtMost P (fun i => f.pull (P i)) →
  SupplementaryConditions.GeneralPosition2 (T 6 (e + f.d)) Y → (∀ y ∈ Y, ∀ i ≤ 2, algebraicTupleLogHeight (fun s => eval (f.map_mem2^[i] y) (P s)) ≤ H) →
    ∃ g, TriBits f g ((T 50 (e + f.d) : ℕ) * H)
def ChainDegenerateFromPullbackDependence : Prop := ∀ f n J (c : squareSite f n J) l e P, 0 < l → T 40 (f.d + l + e) ≤ n → IsHomogeneousPair e P → LinearIndependent Qbar P →
  DependsOnAtMost P (fun i => (f.pow l).pull (P i)) → ∀ j ≤ 3 * J, extendedDegree 0 (c.ι j) P
def AdaptedVanishingPropagation : Prop := ∀ f n J (c : squareSite f n J) l e k P (S : Finset ℕ), 0 < l → T 60 (f.d + l + e + k) ≤ n → IsHomogeneousPair e P →
  LinearIndependent Qbar P → T 10 (f.d + l + e) < ∑ j ∈ S, c.m j → (∀ j ∈ S, j + 2 * l ≤ 3 * J ∧ ∀ i ≤ 2, c.IsAdaptedHeightBound k P (j + i * l)) →
    ∀ j ≤ 3 * J, extendedDegree 0 (c.ι j) P
def FourPrimeUnitRelationExists : Prop := ∀ β E, FourPointHypotheses β E → ∃ e r M, e + r ≤ T 4 β ∧ TaggedSlotIndex E e r M
def HeightNormalizationOfForms : Prop := ∀ (τ : Type) [Fintype τ] (N : ℕ) (G : τ → AlgebraicForms 1) (H : ℝ), 0 ≤ H → (∀ k, G k ≠ 0 ∧ (G k).IsHomogeneous N ∧
  ∀ t, eval t (G k) = 0 → algebraicTupleLogHeight t ≤ H) → ∃ a : τ → Qbar, (∀ k, a k ≠ 0 ∧ ∀ α, algebraicTupleLogHeight ![1, a k * (G k).coeff α] ≤ N * (H + 1)) ∧
    ∀ t, algebraicTupleLogHeight (fun k => a k * eval t (G k)) ≤ Fintype.card τ * N * (H + algebraicTupleLogHeight t + 1)
def UnitRelationHeightBound : Prop := ∀ E e r M (Y : Set (ProjCoords 2)) (a : Fin (r + 3) → Qbar) (H : ℝ), TaggedSlotIndex E e r M → SupplementaryConditions.GeneralPosition2 e Y → 1 ≤ H → (∀ k, a k ≠ 0) →
  (∀ y ∈ Y, algebraicTupleLogHeight (fun k => a k * eval y (M k)) ≤ H) → ∀ y ∈ Y, algebraicTupleLogHeight (fun s => eval y (formsOneTwo M s)) ≤ (r + 5) ^ 3 * H
def IntersectionCountBound : Prop := ∀ b m ι q, pairConsistencyIndicator m ι q → slotDegree (T 20 b) 1 ≤ m → ∀ A, IsBoundedDualForm b A →
  (∀ B, IsBoundedDualForm b B → IsRelPrime A B → (pulledZeroSet ι A ∩ pulledZeroSet ι B).encard ≤ (8 * m : ℕ)) ∧
    (Squarefree A → {a : hMulBound6 | IsSingularPoint (bind₁ ι A) a.rep}.encard ≤ (8 * m : ℕ))
def PullbackChain.GateInput {f R} (c : PullbackChain f R) (L j₀ : ℕ) : Prop :=
  L ≤ j₀ ∧ j₀ + L ≤ R ∧ slotDegree (T 25 L) 1 ≤ c.m j₀ ∧ ∀ i ≤ L, c.m (j₀ + i) ≤ f.d * c.m j₀
structure ChainMapData {f R} (c : PullbackChain f R) (j₀ w b u : ℕ) (N : ℕ → ℕ → Set hMulBound6 → Prop) (φ : ℕ → hMulBound6 → hMulBound6) : Prop where
  app : ∀ j < j₀ + w, ∀ a, ∃ x : Qbar, point2 (c.ι (j + 1)) (φ j a).rep = x • f.map_mem2 (point2 (c.ι j) a.rep)
  mono : ∀ k k' j s s', k ≤ k' → s ⊆ s' → N k j s' → N k' j s
  union : ∀ k k' j s s', N k j s → N k' j s' → N (k + k') j (s ∪ s')
  pre : ∀ k, ∀ j < j₀ + w, ∀ s, N k (j + 1) s → N (f.d * k) j (φ j ⁻¹' s)
  commutant_bound_of_pow_sub : ∀ k, ∀ j < j₀ + w, ∀ s, N k j s → N (f.d * k) (j + 1) (φ j '' s)
  card : ∀ j < j₀ + w, j₀ ≤ j → N 1 (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ (c.φ j).d}
  inj : ∀ j < j₀ + w, ∀ a a', φ j a = φ j a' → (∃ x : Qbar, point2 (c.ι j) a'.rep = x • point2 (c.ι j) a.rep) → a ∉ pulledZeroSet (c.ι j) f.base_scale_input → a = a'
  pull : ∀ j < j₀ + w, j₀ ≤ j → ∃ s, N 1 j s ∧ ∀ A, CoordDual A → ∀ a ∉ s,
    (IsSingularPoint (bind₁ (c.ι j) (f.pull A)) a.rep ↔ IsSingularPoint (bind₁ (c.ι (j + 1)) A) (φ j a).rep)
  wittAdditionPullback : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A B, IsBoundedDualForm b A → IsBoundedDualForm b B → IsRelPrime A B → N 1 j (pulledZeroSet (c.ι j) A ∩ pulledZeroSet (c.ι j) B)
  sq : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A, IsBoundedDualForm b A → Squarefree ((f.pow u).pull A) → N 1 j {a | IsSingularPoint (bind₁ (c.ι j) A) a.rep}
def ChainMapExistence : Prop := ∀ f R (c : PullbackChain f R) L j₀ w b ω, 2 ≤ f.d → c.GateInput L j₀ → f.d + w + b + ω + 5 ≤ L →
  ∃ φ, ChainMapData c j₀ w b (ω + 5) (fun k j s => ω * s.encard ≤ (k * c.m j : ℕ)) φ
def StableDivisorBound : Prop := ∀ f R (c : PullbackChain f R) ω L j₀ j E, 2 ≤ f.d → T (200 * f.d) (f.d + ω) ≤ L → c.GateInput L j₀ → j₀ ≤ j → j ≤ j₀ + 4 →
  IsNonrecurrentPrime f E L → E ∣ f.base_scale_input → (c.m j : ℕ∞) < ω * (pulledZeroSet (c.ι j) E).encard → ∃ B, T 40 (B + f.d) ≤ L ∧ DividesBoundedPullbacks f B (T 40 (B + f.d)) E
def InvariantPencilExistence : Prop := ∀ f R (c : PullbackChain f R) j E, 2 ≤ f.d → j + 4 ≤ R → IsNonrecurrentPrime f E 4 → E ∣ f.base_scale_input → T 30 f.d ≤ c.m j →
  (∀ i ≤ 4, (T 20 f.d : ℕ) * (pulledZeroSet (c.ι (j + i)) E).encard ≤ c.m (j + i)) →
    ∃ e ≤ T 10 f.d, ∃ P, IsHomogeneousPair e P ∧ LinearIndependent Qbar P ∧ DependsOnAtMost P fun i => f.pull (P i)
def TranscendentalMembershipCriterion : Prop := SecondAuxIndex fun κ Ω _ _ _ f => ∀ b (q : FixedSlotDegreeForms Ω 2), Prime q → DividesBoundedPullbacks f b (T 10 (b + f.d)) q →
  (∃ a ∈ conjugationEndomorphism q, Transcendental κ a) → IsMember2 f b q
def InvariantCurveColumnsExist : Prop := ∀ f (H : ℝ) B E J, Condition f H → IsNonrecurrentPrime f E (T 40 (B + f.d)) → DividesBoundedPullbacks f B (T 40 (B + f.d)) E →
  IsCoordinateColumn f J B ((T 50 (B + f.d) : ℕ) * H)
def NoStableFactorDichotomy : Prop := ∀ f (H : ℝ) L J, Condition f H → 4 ≤ J → (∀ E, E ∣ f.base_scale_input → ¬ IsNonrecurrentPrime f E L) →
  IsCoordinateColumn f J (T 5 (L + f.d)) ((T 32 (L + f.d) : ℕ) * H) ∨ ∃ G, IsBoundedDualForm (T 3 f.d) G ∧ f.base_scale_input ∣ G ∧ ∀ y, eval y G = 0 ↔ eval (f.map_mem2 y) G = 0
def InvariantPairWitness : Prop := ∀ f n J (c : squareSite f n J) β j, f.d ≤ β → T 80 β ≤ n → j + 15 * β ≤ 2 * J → IsCoordinateColumn f J β (β * c.U) →
  T 20 β ≤ c.m j → False
def NoLongGateInput : Prop := ∀ f n J (c : squareSite f n J) j₀, T (300 * f.d) f.d ≤ n → j₀ ≤ J → ¬ c.GateInput (T (220 * f.d) f.d) j₀
def PullbackChain.IncidenceData {f R} (c : PullbackChain f R) (G : AlgebraicForms 2) (i j : ℕ) : Prop := i ≠ j ∧ ∃ y, eval y (c.q i) = 0 ∧ eval y (c.q j) = 0 ∧ eval y G ≠ 0
def ParametrizationSurjective : Prop := ∀ m (ι : Fin 3 → AlgebraicForms 1) q (y : ProjCoords 2), pairConsistencyIndicator m ι q → eval y q = 0 → ∃ t, point2 ι t = y
def TaggedSlotConsequence : Prop := ∀ f n J (c : squareSite f n J) (a : Fin 4 → ℕ) e r M j (S : Finset ℕ), TaggedSlotIndex (c.q ∘ a) e r M → e ≤ n → (∀ i, a i ≤ 2 * J) →
  j ≤ 2 * J → e < S.card → (∀ i ∈ S, i ≤ 2 * J ∧ c.IncidenceData (∏ k, c.q (a k)) i j) →
    c.IsAdaptedHeightBound (T 5 (e + r)) (formsOneTwo M) j ∧ ¬ ∀ i ≤ 3 * J, extendedDegree 0 (c.ι i) (formsOneTwo M)
def RepeatedDegreeDependentPair : Prop := ∀ f R (c : PullbackChain f R) Q j₀ w G (S : Finset ℕ), f.d ≤ Q → T 40 Q ≤ w → j₀ + w ≤ R → IsBoundedDualForm Q G → w ≤ Q * S.card →
  (∀ j ∈ S, j₀ ≤ j ∧ j < j₀ + w ∧ c.m j ≤ Q ∧ ¬ c.q j ∣ G ∧ {i | i ∈ S ∧ c.IncidenceData G i j}.ncard ≤ Q) →
  ∃ a ∈ S, ∃ a' ∈ S, ∃ l ≤ T 10 Q, 0 < l ∧ a ≠ a' ∧ c.m a = c.m a' ∧
    DependsOnAtMost ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def SemiconjugacyRamificationDichotomy : Prop := ∀ (f : ProjectiveSelfMap 2) e A ψ, CommutesWithPullback f e A ψ → IsRelPrime (A 0) (A 1) → 0 < e → (∃ H, AdmissibleResiduePair A H ∧ ∀ i, H i ∣ (f.pow 2).base_scale_input) ∨
  ∃ H, IsBoundedDualForm (3 * f.d) H ∧ (∀ y, eval y H = 0 ↔ eval (f.map_mem2 y) H = 0) ∧ ∀ k E, Prime E → E ∣ (f.pow k).base_scale_input → E ∣ H ∨ DividesLinearCombination A E
def NodeSpace : Prop := ∀ e A H, IsHomogeneousPair e A → AdmissibleResiduePair A H → LinearIndependent Qbar (residueCrossProduct A H) ∧ ¬ DependsOnAtMost A (residueCrossProduct A H) ∧
  IsHomogeneousPair (2 * e + (H 0).totalDegree + (H 1).totalDegree - 3) (residueCrossProduct A H)
def JacobianPairSmallHeightBound : Prop := ∀ f n J (c : squareSite f n J) l a a' ψ H β, l ≤ J → a' ≤ 2 * J → a ≤ 2 * J → a ≠ a' → f.d ^ l + c.m a ≤ β →
  CommutesWithPullback (f.pow l) (c.m a) ![c.q a, c.q a'] ψ → AdmissibleResiduePair ![c.q a, c.q a'] H → (∀ i, H i ∣ (f.pow l).base_scale_input) → ∃ G, IsBoundedDualForm (T 4 β) G ∧
    ∀ j ≤ 2 * J, extendedDegree 0 (c.ι j) ![c.q a, c.q a'] → ¬ c.q j ∣ G → c.IsAdaptedHeightBound (T 8 β) (residueCrossProduct ![c.q a, c.q a'] H) j
def DistinctSlotsIndependent : Prop := ∀ f n J (c : squareSite f n J) l a a' β, 0 < l → a ≤ 2 * J → a' ≤ 2 * J → a ≠ a' → c.m a = c.m a' →
  f.d + l + c.m a ≤ β → T 90 β ≤ n → ¬ DependsOnAtMost ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def SlotDegreeGrowth : Prop := ∀ f n J (c : squareSite f n J) b j₀, f.d ≤ b → T 120 b ≤ n → j₀ + T 60 b ≤ 2 * J → ∃ i ≤ T 60 b, b < c.m (j₀ + i)
def DegreeDataEventuallyEmpty : Prop := ∀ δ, 2 ≤ δ → ∃ n ≤ slotDegree (T (220 * δ + 27) δ) 1, IsEmpty (Datum2 δ n)
def MainReductionImplication : Prop := SquareSiteExistence → NoLongGateInput → SlotDegreeGrowth → DegreeDataEventuallyEmpty

end
end SupplementaryConsequences.C
