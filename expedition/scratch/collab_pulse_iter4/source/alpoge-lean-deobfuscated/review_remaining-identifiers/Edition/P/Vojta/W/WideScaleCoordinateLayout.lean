/- Reading edition
Lays out the coordinate index type for wide-scale data as nested sums, proves coordinate
extraction inverts the support map, and shows the index types have few optimal sizes for
bounded parameters.
-/

import P.Vojta.C.CurveFrameRulesAndAssemblyStatements
import P.SurfaceInequalities.U.UniformParameterBoundFinish

noncomputable section

namespace ArithmeticCore.Vojta.WideScaleLowerBound

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers
open BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9 (AuxiliaryCoordinateIndex)
open scoped Classical

abbrev WeightPlaceIndex (S : AuxiliaryParameters2) (w : ℕ) : Type := Fin S.g × Fin (dim S.g w) × Fin S.M

abbrev CurveCoords (S : AuxiliaryParameters2) : Type := Fin S.g ⊕ WeightPlaceIndex S 2 ⊕ WeightPlaceIndex S S.n₀ ⊕ WeightPlaceIndex S S.n₀ ⊕ WeightPlaceIndex S S.n₁ ⊕
  WeightPlaceIndex S (2 * S.n₀ + S.n₁ - 1) ⊕ WeightPlaceIndex S (2 * S.n₀ + S.n₁ + 1) ⊕ (Fin S.g × Fin S.r × Fin (dim S.g 2))

abbrev Sigma2 (S : AuxiliaryParameters2) : Type := CurveCoords S ⊕ Fin S.s ⊕ (Fin S.r × Fin S.s) ⊕ Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ ⊕
  (Fin (dim S.g S.m) × Fin S.M') ⊕ (Fin S.g × Fin S.M₁)

def canonicalParameters2 (S : AuxiliaryParameters2) : AuxiliaryCoordinates2 (Sigma2 S) S :=
  ⟨fun i => .inr (.inl i), fun a i => .inr (.inr (.inl (a, i))), fun j => .inr (.inr (.inr (.inl j))),
    fun j => .inr (.inr (.inr (.inr (.inl j)))), fun j => .inr (.inr (.inr (.inr (.inr (.inl j))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j))))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (i, j))))))), fun ν =>
    ⟨.inl (.inl ν), fun i j => .inl (.inr (.inl (ν, i, j))), fun i j => .inl (.inr (.inr (.inl (ν, i, j)))),
      fun i j => .inl (.inr (.inr (.inr (.inl (ν, i, j))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (ν, i, j))))))))⟩⟩

variable {S : AuxiliaryParameters2}

def coordinates4 {k : Type} (z : AuxiliaryCoordinates2 k S) : Sigma2 S → k :=
  Sum.elim (Sum.elim (fun ν => (z.c ν).q) <| Sum.elim (fun t => (z.c t.1).A t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).B t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).B' t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).C t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).D t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).E t.2.1 t.2.2) fun t => (z.c t.1).p t.2.1 t.2.2) <|
  Sum.elim z.b <| Sum.elim (fun t => z.u t.1 t.2) <| Sum.elim z.ξ <| Sum.elim z.xiPrime3 <| Sum.elim z.ξ₁ <|
    Sum.elim (fun t => z.V t.1 t.2) fun t => z.V₁ t.1 t.2

theorem copySupport_map_coord {k : Type} (z : AuxiliaryCoordinates2 k S) : (canonicalParameters2 S).map (coordinates4 z) = z := rfl

theorem map_inr_eq_of_coord {k W : Type} (y : W ⊕ Sigma2 S → k) (z : AuxiliaryCoordinates2 k S) (h : y ∘ Sum.inr = coordinates4 z) :
    ((canonicalParameters2 S).map Sum.inr).map y = z := by
  rw [← copySupport_map_coord z, ← h]
  rfl

theorem coord_map {k k' : Type} (z : AuxiliaryCoordinates2 k S) (φ : k → k') : coordinates4 (z.map φ) = φ ∘ coordinates4 z := by
  funext i
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i <;> rfl

theorem coord_mem_of_is_member {k : Type} {z : AuxiliaryCoordinates2 k S} {T : Set k} (h : z.HasEntriesIn T) (i : Sigma2 S) : coordinates4 z i ∈ T := by
  obtain ⟨h1, h2, h3, h4, h5, hSixth, h7, hLast⟩ := h
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i
  exacts [(hLast _).1, (hLast _).2.1 _ _, ((hLast _).2.2.1 _ _).1, ((hLast _).2.2.1 _ _).2, (hLast _).2.2.2.1 _ _,
    (hLast _).2.2.2.2.1 _ _, (hLast _).2.2.2.2.2.1 _ _, (hLast _).2.2.2.2.2.2 _ _, h1 _, h2 _ _, h3 _, h4 _, h5 _, hSixth _ _,
    h7 _ _]

abbrev IsEventuallyRegular (S : AuxiliaryParameters2) (n : ℕ) : Type := AuxiliaryCoordinateIndex S.g n S.n₀ S.n₁ S.s S.r

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (c : IsEventuallyRegular S n → k)

def parameterCoords : Fin S.s → k := fun j => c (.inr (.inl j))

def residueTable : Fin S.r → Fin S.s → k := fun a j => c (.inr (.inr (.inl (a, j))))

def weightMatrix (ν : Fin S.g) (w : ℕ) : Matrix (Fin (dim S.g w)) (Fin (dim S.g w)) k := fun i j =>
  if h : w ∈ auxiliaryWeights S.n₀ S.n₁ then c (.inr (.inr (.inr (.inr ⟨(ν, ⟨w, h⟩), (i, j)⟩)))) else 0

variable (X : Frame k K) (e : ∀ w, Fin (dim S.g w) → K)

def assembleDatum (f : Fin (dim S.g S.m) ⊕ Fin S.g → K) (Q : Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ → Place5 k K) : AuxiliaryFrameData k K S :=
  ⟨X, parameterCoords c, residueTable c, fun ν => c (.inr (.inr (.inr (.inl ν)))), fun ν w i => ∑ j, weightMatrix c ν w i j • e w j,
    fun i => f (.inl i), fun i => f (.inr i), fun j => Q (.inl j), fun j => Q (.inr (.inl j)),
    fun j => Q (.inr (.inr j))⟩

def Core (t : Sigma2 S → k) : Prop := ∃ f Q, (assembleDatum c X e f Q).IsWellFormed ∧ t = coordinates4 (assembleDatum c X e f Q).toAuxiliaryCoordinates

def IsCompatible5 (t : Sigma2 S → k) (z : Fin 2 → K) : Prop := ImportedModel (fun i => c (.inl i)) z ∧
  ∃ X e, IsNormalizedFrameData S.g S.n₀ S.n₁ S.L S.L z X (parameterCoords c) e ∧ Core c X e t

def weightCoordOrZero (f : PointedCurveExistence S.g S.n₀ S.n₁ → K) (w : ℕ) (j : Fin (dim S.g w)) : K :=
  if h : w ∈ auxiliaryWeights S.n₀ S.n₁ then f ⟨⟨w, h⟩, j⟩ else 0

theorem core_fillSegment : Core c X (weightCoordOrZero fun j => e j.1 j.2) = Core c X e := by
  have : assembleDatum c X (weightCoordOrZero fun j => e j.1 j.2) = assembleDatum c X e := by
    funext f Q
    unfold assembleDatum
    congr 1
    funext ν w i
    by_cases h : w ∈ auxiliaryWeights S.n₀ S.n₁ <;> simp [weightMatrix, weightCoordOrZero, h]
  unfold Core
  rw [this]

end

def HasCompatiblePlaneModel {n n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (y : IsEventuallyRegular S n ⊕ Sigma2 S → ℂ) : Prop :=
  IsTangentCondition p (parameterCoords (y ∘ .inl)) (residueTable (y ∘ .inl)) ∧ ∃ C : PlaneCurveField, C.HasBoundedRelation3 (2 * n) ∧ IsCompatible5 (y ∘ .inl) (y ∘ .inr) C.z

section
variable {P : Type} [HasSize P] {S : P → AuxiliaryParameters2}

structure ApproximationConditions (S : P → AuxiliaryParameters2) : Prop where
  g : ShiftChainCondition fun π => (S π).g
  n₀ : ShiftChainCondition fun π => (S π).n₀
  n₁ : ShiftChainCondition fun π => (S π).n₁
  m : ShiftChainCondition fun π => (S π).m
  s : ShiftChainCondition fun π => (S π).s
  r : ShiftChainCondition fun π => (S π).r
  M : ShiftChainCondition fun π => (S π).M
  M' : ShiftChainCondition fun π => (S π).M'
  M₁ : ShiftChainCondition fun π => (S π).M₁
  L : ShiftChainCondition fun π => (S π).L
  L' : ShiftChainCondition fun π => (S π).L'
  L₁ : ShiftChainCondition fun π => (S π).L₁

theorem size_eq_sum (S : AuxiliaryParameters2) :
    sz S = S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁ := rfl

theorem scaled_level_estimates_of_shift_chain (h : ShiftChainCondition S) : ApproximationConditions S := by
  constructor <;> exact h.of_sz_le fun π => by rw [size_eq_sum, sz_nat]; omega

theorem shift_chain_condition_dim {g w : P → ℕ} (hg : ShiftChainCondition g) (hw : ShiftChainCondition w) : ShiftChainCondition fun π => dim (g π) (w π) := by
  unfold BogomolovMiyaokaYauTheory.dim
  fun_prop

theorem shift_chain_condition_of_mem_weights {a b w : P → ℕ} (ha : ShiftChainCondition a) (hb : ShiftChainCondition b) (hw : ∀ π, w π ∈ auxiliaryWeights (a π) (b π)) : ShiftChainCondition w :=
  ShiftChainCondition.of_le2 (g := fun π => 2 * a π + b π + 2) (by fun_prop) fun π => by
    have := hw π
    simp only [auxiliaryWeights, Finset.mem_insert, Finset.mem_singleton] at this
    omega

theorem few_optimal_weights2 (a b : P → ℕ) : IsAdmissible8 fun π => auxiliaryWeights (a π) (b π) :=
  ⟨fun _ => inferInstance, (ShiftChainCondition.const 5).of_le2 fun π => by
    rw [Nat.card_eq_finsetCard]
    exact Finset.card_le_five⟩

theorem fewOptimal_sigma (h : ShiftChainCondition S) : IsAdmissible8 fun π => Sigma2 (S π) := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, -, -, -⟩ := scaled_level_estimates_of_shift_chain h
  have e {w : P → ℕ} (hw : ShiftChainCondition w) : IsAdmissible8 fun π => WeightPlaceIndex (S π) (w π) :=
    (IsAdmissible8.fin g).abelianProd ((IsAdmissible8.fin (shift_chain_condition_dim g hw)).abelianProd (.fin M))
  exact ((IsAdmissible8.fin g).sum2 <| (e (.const 2)).sum2 <| (e n₀).sum2 <| (e n₀).sum2 <| (e n₁).sum2 <| (e (by fun_prop)).sum2 <|
    (e (by fun_prop)).sum2 ((IsAdmissible8.fin g).abelianProd ((IsAdmissible8.fin r).abelianProd (.fin (shift_chain_condition_dim g (.const 2)))))).sum2 <|
    (IsAdmissible8.fin s).sum2 <| ((IsAdmissible8.fin r).abelianProd (.fin s)).sum2 <| (IsAdmissible8.fin M).sum2 <| (IsAdmissible8.fin M').sum2 <| (IsAdmissible8.fin M₁).sum2 <|
    ((IsAdmissible8.fin (shift_chain_condition_dim g m)).abelianProd (.fin M')).sum2 ((IsAdmissible8.fin g).abelianProd (.fin M₁))

theorem fewOptimal_gridBoundary (h : ShiftChainCondition S) {n : P → ℕ} (hn : ShiftChainCondition n) : IsAdmissible8 fun π => IsEventuallyRegular (S π) (n π) := by
  obtain ⟨g, n₀, n₁, -, s, r, -, -, -, -, -, -⟩ := scaled_level_estimates_of_shift_chain h
  have f1 : IsAdmissible8 fun π => Fin (n π + 1) := .fin (by fun_prop)
  have f2 : IsAdmissible8 fun p : Σ π, Fin (S π).g × auxiliaryWeights (S π).n₀ (S π).n₁ => Fin (dim (S p.1).g p.2.2) :=
    .fin (shift_chain_condition_dim (g.comp (.sigma2 .id')) (shift_chain_condition_of_mem_weights (n₀.comp (.sigma2 .id')) (n₁.comp (.sigma2 .id')) fun p => p.2.2.2))
  exact (f1.abelianProd f1).sum2 <| (IsAdmissible8.fin s).sum2 <| ((IsAdmissible8.fin r).abelianProd (.fin s)).sum2 <| (IsAdmissible8.fin g).sum2 <|
    ((IsAdmissible8.fin g).abelianProd (few_optimal_weights2 _ _)).sigma2 (f2.abelianProd f2)

end

end ArithmeticCore.Vojta.WideScaleLowerBound
