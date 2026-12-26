/- Reading edition
Defines the insertion of genus-zero line components at selected nodes of a component
skeleton, building the extended fields, the glued involution and model data, and the
compatibility conditions for the resulting model.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

structure IsProjectiveLineParametrization {K : Type} [Field K] [Algebra L K] (T : K) (pt : Option L → Place5 L K) : Prop where
  bij : Function.Bijective pt
  inf : ∀ c, (pt none).order3 (T - algebraMap L K c) = -1
  fin : ∀ l c, (pt (some l)).order3 (T - algebraMap L K c) = if l = c then 1 else 0
  genus2 : genus2 L K = 0

variable (L Ω F) in
structure ReductionChart where
  K : Type
  [field : Field K]
  [alg : Algebra L K]
  [saturated_of_lift_base : IsCurveFunctionField L K]
  X : Frame L K
  pt : Option L → Place5 L K
  line : IsProjectiveLineParametrization X.x pt
  m : Valuation F ℝ≥0
  red : F → K
  z : F
  τ : Place5 Ω F → Option L

attribute [instance] ReductionChart.field ReductionChart.alg ReductionChart.saturated_of_lift_base

abbrev ReductionChart.toSkeleton (C : ReductionChart L Ω F) : NodalConfiguration L where
  ι := Unit
  K _ := C.K
  X _ := C.X
  other4 := id
  pos := ⟨()⟩
  mapEq _ := rfl
  fin := by simp
  other _ h := (h rfl).elim

abbrev ReductionChart.toReductionData (C : ReductionChart L Ω F) : ReductionData5 F C.toSkeleton := ⟨fun _ => C.m, fun _ => C.red, fun _ => C.z⟩

structure IsCompatibleReductionChart (b : Valuation Ω ℝ≥0) {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (β : S.ComponentPlace) (c : Ω) (C : ReductionChart L Ω F) : Prop where
  lower_bound : M.IsAdmissibleScale b β c
  mid : M.IsMidValuation b β c C.m
  verts : IsReductionModel b C.toReductionData
  coord : C.z = M.par β / algebraMap Ω F c
  out : ∀ x, M.Over x β → (C.τ x = none ↔ b c < b (x.val (M.par β)))
  dir : ∀ x, M.Over x β → ∀ l, C.τ x = some l ↔ b (x.val (M.par β) / c - algebraMap L Ω l) < 1

namespace NodalConfiguration
variable (S : NodalConfiguration L)

def IsOneSidedNodeSet (E : Finset S.ComponentPlace) : Prop := ∀ β ∈ E, β ∈ S.nodeSupport2 ∧ S.other4 β ∉ E

def extendedField {E : Finset S.ComponentPlace} (C : E → ReductionChart L Ω F) : S.ι ⊕ E → Type
  | .inl i => S.K i
  | .inr e => (C e).K

instance instFieldExtendedField {E : Finset S.ComponentPlace} (C : E → ReductionChart L Ω F) : ∀ i, Field (S.extendedField C i)
  | .inl i => S.field i
  | .inr e => (C e).field

instance instAlgebraExtendedField {E : Finset S.ComponentPlace} (C : E → ReductionChart L Ω F) : ∀ i, Algebra L (S.extendedField C i)
  | .inl i => S.alg i
  | .inr e => (C e).alg

instance instCurveFunctionFieldExtended {E : Finset S.ComponentPlace} (C : E → ReductionChart L Ω F) : ∀ i, IsCurveFunctionField L (S.extendedField C i)
  | .inl i => S.saturated_of_lift_base i
  | .inr e => (C e).saturated_of_lift_base

def includeDirections {E : Finset S.ComponentPlace} (C : E → ReductionChart L Ω F) (β : S.ComponentPlace) : Σ i, Place5 L (S.extendedField C i) := ⟨.inl β.1, β.2⟩

def insertedLinePlace {E : Finset S.ComponentPlace} (C : E → ReductionChart L Ω F) (e : E) (l : Option L) : Σ i, Place5 L (S.extendedField C i) :=
  ⟨.inr e, (C e).pt l⟩

structure ExtendedPlaceInvolution {E : Finset S.ComponentPlace} (C : E → ReductionChart L Ω F) where
  other4 : (Σ i, Place5 L (S.extendedField C i)) → Σ i, Place5 L (S.extendedField C i)
  mapEq : ∀ β, other4 (other4 β) = β
  fin : {β | other4 β ≠ β}.Finite
  other : ∀ β, other4 β ≠ β → (other4 β).1 ≠ β.1
  keep : ∀ β, β ∉ E → S.other4 β ∉ E → other4 (S.includeDirections C β) = S.includeDirections C (S.other4 β)
  head : ∀ e : E, other4 (S.includeDirections C e.1) = S.insertedLinePlace C e none
  tail : ∀ e : E, other4 (S.includeDirections C (S.other4 e.1)) = S.insertedLinePlace C e (some 0)
  free : ∀ e l, l ≠ 0 → other4 (S.insertedLinePlace C e (some l)) = S.insertedLinePlace C e (some l)

def ExtendedPlaceInvolution.toSkeleton {S : NodalConfiguration L} {E : Finset S.ComponentPlace} {C : E → ReductionChart L Ω F} (I : S.ExtendedPlaceInvolution C) : NodalConfiguration L where
  ι := S.ι ⊕ E
  K := S.extendedField C
  X | .inl i => S.X i
    | .inr e => (C e).X
  other4 := I.other4
  pos := S.pos.map .inl
  mapEq := I.mapEq
  fin := I.fin
  other := I.other

def ExtendedPlaceInvolution.extendReductionData {S : NodalConfiguration L} {E : Finset S.ComponentPlace} {C : E → ReductionChart L Ω F} (I : S.ExtendedPlaceInvolution C) (V : ReductionData5 F S) : ReductionData5 F I.toSkeleton where
  v := Sum.elim V.v fun e => (C e).m
  red | .inl i => V.red i
      | .inr e => (C e).red
  z := Sum.elim V.z fun e => (C e).z

def next (T : Set S.ι) (β : S.ComponentPlace) : S.ComponentPlace := if (S.other4 β).1 ∈ T then S.proximity2 β else S.other4 β

structure ContractibleComponents (T : Set S.ι) : Prop where
  small : ∀ i ∈ T, genus2 L (S.K i) = 0 ∧ (S.val i = 1 ∨ S.val i = 2)
  hInjective41 : S.DisjointSupport T
  positiveDegreeBranches : ∀ β ∈ S.nodeSupport2, (S.other4 β).1 ∈ T → S.proximity2 β ≠ β → (S.proximity2 β).1 ≠ β.1

def includeComplementPlace (T : Set S.ι) (β : Σ i : {i // i ∉ T}, Place5 L (S.K i.1)) : S.ComponentPlace := ⟨β.1.1, β.2⟩

structure ComplementPlaceInvolution (T : Set S.ι) where
  other4 : (Σ i : {i // i ∉ T}, Place5 L (S.K i.1)) → Σ i : {i // i ∉ T}, Place5 L (S.K i.1)
  pos : Nonempty {i // i ∉ T}
  mapEq : ∀ β, other4 (other4 β) = β
  fin : {β | other4 β ≠ β}.Finite
  other : ∀ β, other4 β ≠ β → (other4 β).1 ≠ β.1
  spec : ∀ β, S.includeComplementPlace T (other4 β) = S.next T (S.includeComplementPlace T β)

def ComplementPlaceInvolution.toSkeleton {S : NodalConfiguration L} {T : Set S.ι} (D : S.ComplementPlaceInvolution T) : NodalConfiguration L where
  ι := {i // i ∉ T}
  K i := S.K i.1
  X i := S.X i.1
  other4 := D.other4
  pos := D.pos
  mapEq := D.mapEq
  fin := D.fin
  other := D.other

def HasNonnegDegrees : Prop := ∀ i, 0 ≤ S.d i ∧ (S.d i = 0 → genus2 L (S.K i) = 0)

end NodalConfiguration

namespace GaussianRayAgreement
variable {S S' : NodalConfiguration L} (M : GaussianRayAgreement Ω F S)

def SpecializesToComponent (i : S.ι) (x : Place5 Ω F) : Prop := ∃ γ : S.ComponentPlace, γ.1 = i ∧ M.Over x γ

def IsMidpointValuation (b : Valuation Ω ℝ≥0) (β : S.ComponentPlace) (m : Valuation F ℝ≥0) : Prop :=
  ∃ c, c ≠ 0 ∧ 2 * size2 (b c) = M.branchLength β ∧ M.IsMidValuation b β c m

def PreservesComponentValuations (j : SemilinearFieldIso Ω F F) : Prop := ∀ i, ∃ i', ∀ f, M.v i' (j.σ f) = M.v i f

def WittWeightAtLeast : Prop := ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.other4 β).1 (c' • a) = 1 →
  ∑ᶠ (x) (_ : M.Over x β), x.order3 a = β.2.order3 (M.red β.1 (c • a)) +
    if β ∈ S.nodeSupport2 then (S.other4 β).2.order3 (M.red (S.other4 β).1 (c' • a)) else 0

def HasNodalParameters (b : Valuation Ω ℝ≥0) : Prop := ∀ β, M.par β ∈ M.CoordPolynomial β ∧ β.2.order3 (M.red β.1 (M.par β)) = 1 ∧
  (β ∈ S.nodeSupport2 → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.other4 β) = algebraMap Ω F c)

def orthogonalCore (b : Valuation Ω ℝ≥0) : Prop :=
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.CoordPolynomial β, w a ≤ 1

def PreservesReductionData (M' : GaussianRayAgreement Ω F S') (e : S.ComponentPlace ≃ S'.ComponentPlace) : Prop := ∀ β, M'.v (e β).1 = M.v β.1 ∧ ∀ f, M.v β.1 f ≤ 1 →
  (e β).2.order3 (M'.red (e β).1 f) = β.2.order3 (M.red β.1 f) ∧ (e β).2.val (M'.red (e β).1 f) = β.2.val (M.red β.1 f)

def IsRegularLocalData (β : S.ComponentPlace) (p : F) : Prop :=
  (∀ x, M.SpecializesToComponent (S.other4 β).1 x → x.OrderAtLeast3 0 p) ∧ M.v β.1 p = 1 ∧ β.2.order3 (M.red β.1 p) = 1

structure ModelEmbedding (M' : GaussianRayAgreement Ω F S') where
  ι : S.ι ↪ S'.ι
  up : S.ComponentPlace ↪ S'.ComponentPlace
  fst : ∀ β, (up β).1 = ι β.1
  map_inl3 : ∀ (β' : S'.ComponentPlace) i, β'.1 = ι i → ∃ β, up β = β'
  genus2 : ∀ i, genus2 L (S'.K (ι i)) = genus2 L (S.K i)
  v : ∀ i, M'.v (ι i) = M.v i
  ord : ∀ β a, (up β).2.order3 (M'.red (up β).1 a) = β.2.order3 (M.red β.1 a)

def exists_conjugating {T : Set S.ι} (D : S.ComplementPlaceInvolution T) (sp : Place5 Ω F → D.toSkeleton.ComponentPlace) (p : S.ComponentPlace → F) : GaussianRayAgreement Ω F D.toSkeleton where
  v i := M.v i.1
  red i := M.red i.1
  z i := M.z i.1
  sp := sp
  par β := if (S.other4 (S.includeComplementPlace T β)).1 ∈ T then p (S.includeComplementPlace T β) else M.par (S.includeComplementPlace T β)

def modelWithSpecializationAndParameters {E : Finset S.ComponentPlace} {C : E → ReductionChart L Ω F} (I : S.ExtendedPlaceInvolution C) (sp : Place5 Ω F → I.toSkeleton.ComponentPlace) (p : I.toSkeleton.ComponentPlace → F) :
    GaussianRayAgreement Ω F I.toSkeleton := { I.extendReductionData M.toReductionData5 with sp := sp, par := p }

end GaussianRayAgreement

variable (L) in
def PreservesConstantsAndValuation (b : Valuation Ω ℝ≥0) (j : SemilinearFieldIso Ω F F) : Prop :=
  (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) ∧ ∀ c, b (j.τ c) = b c

structure IsInsertionRefinement {S S' : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {M' : GaussianRayAgreement Ω F S'} (e : M.ModelEmbedding M') (E : Finset S.ComponentPlace)
    (new : S.ComponentPlace → S'.ι) : Prop where
  all : ∀ i', (∃ i, e.ι i = i') ∨ ∃ β ∈ E, new β = i'
  newBranchProps : ∀ β ∈ E, (∀ i, e.ι i ≠ new β) ∧ genus2 L (S'.K (new β)) = 0 ∧ S'.val (new β) = 2
  inj : Set.InjOn new E
  nodes : ∀ β, e.up β ∈ S'.nodeSupport2 ↔ β ∈ S.nodeSupport2
  val : ∀ i, S'.val (e.ι i) = S.val i
  keep : ∀ β, β ∉ E → S.other4 β ∉ E → S'.other4 (e.up β) = e.up (S.other4 β)
  cut : ∀ β ∈ E, (S'.other4 (e.up β)).1 = new β ∧ (S'.other4 (e.up (S.other4 β))).1 = new β
  par : ∀ β, M'.par (e.up β) = M.par β

structure IsInsertedModel {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) {E : Finset S.ComponentPlace} {C : E → ReductionChart L Ω F} (I : S.ExtendedPlaceInvolution C)
    (sp : Place5 Ω F → I.toSkeleton.ComponentPlace) (p : I.toSkeleton.ComponentPlace → F) : Prop where
  keep : ∀ β, β ∉ E → S.other4 β ∉ E → ∀ x, (M.modelWithSpecializationAndParameters I sp p).Over x (S.includeDirections C β) ↔ M.Over x β
  cut : ∀ e l x, (M.modelWithSpecializationAndParameters I sp p).Over x (S.insertedLinePlace C e l) ↔ M.Over x e.1 ∧ (C e).τ x = l
  includeDirections : ∀ β, p (S.includeDirections C β) = M.par β
  inf : ∀ e, p (S.insertedLinePlace C e none) = (C e).z⁻¹
  fin : ∀ e l, p (S.insertedLinePlace C e (some l)) = (C e).z - algebraMap Ω F (algebraMap L Ω l)
  nodes : (∀ β, S.includeDirections C β ∈ I.toSkeleton.nodeSupport2 ↔ β ∈ S.nodeSupport2) ∧
    ∀ e l, S.insertedLinePlace C e l ∈ I.toSkeleton.nodeSupport2 ↔ l = none ∨ l = some 0
  cases : ∀ β' : I.toSkeleton.ComponentPlace, (∃ β, β' = S.includeDirections C β) ∨ ∃ e l, β' = S.insertedLinePlace C e l

end ArithmeticCore.ValuedFunctionFields
