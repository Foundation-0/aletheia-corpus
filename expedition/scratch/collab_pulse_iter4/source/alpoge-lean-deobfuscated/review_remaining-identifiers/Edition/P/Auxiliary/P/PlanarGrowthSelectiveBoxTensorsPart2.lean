/- Reading edition
Defines auxiliary nodes, selection and grade exposure predicates, coordinate readout and
selective box factors for planar growth tensors, and proves that swapping node assignments
is an involution compatible with readouts.
-/

module

public import P.Auxiliary.D.DecoratedGraphEvaluationsPart3
public import P.Auxiliary.B.BooleanIndicatorWeightedProductSumsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorGrowth
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type}

abbrev Q (D : PlanarGrowthData B) : Type := D.A ⊕ D.J ⊕ D.J

def auxNode (D : PlanarGrowthData B) : Q D → B := Sum.elim D.node (Sum.elim D.segmentNode D.segmentNode)

def auxClass (D : PlanarGrowthData B) : Q D → Option D.C :=
  Sum.elim D.indexOf (Sum.elim (fun j => some (D.component3 j)) fun _ => none)

variable {D : PlanarGrowthData B}

def IsSelected (H : Finset D.C) (q : Q D) : Prop := ∃ i ∈ H, auxClass D q = some i

def IsGradeExposed (H : Finset D.C) (q : Q D) : Prop := IsSelected H q ∨ (q.isLeft ∧ D.pt (auxNode D q) = true)

theorem not_selected_empty (q : Q D) : ¬IsSelected ∅ q := by simp [IsSelected]

theorem selected_insert_iff {H : Finset D.C} {i : D.C} {q : Q D} :
    IsSelected (insert i H) q ↔ auxClass D q = some i ∨ IsSelected H q := by simp [IsSelected]

theorem selected_singleton_iff {i : D.C} {q : Q D} : IsSelected {i} q ↔ auxClass D q = some i := by simp [IsSelected]

theorem not_selected_of_class_not_mem {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D}
    (hq : auxClass D q = some i) :
    ¬IsSelected H q := fun ⟨_, hi', h⟩ => hi (by rwa [Option.some.inj (hq.symm.trans h)])

section good
variable [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.Good ε γ₀)
include hD

omit [Fintype B] in
theorem node_eq {i : D.C} : ∀ {q : Q D}, auxClass D q = some i → auxNode D q = D.nodeOfIndex i := by
  rintro (a | j | j) h
  exacts [hD.hNodeOfIndex a i h, hD.hNodeOfIndex _ _ ((hD.hIndexOfEdge j).trans h), by simp [auxClass] at h]

omit [Fintype B] in
theorem not_exposed_of_class_not_mem {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D}
    (hq : auxClass D q = some i) : ¬IsGradeExposed H q :=
  fun h => h.elim (not_selected_of_class_not_mem hi hq) fun h => by simp [node_eq hD hq, hD.ptFalse] at h

end good

variable (t : Decoration D Z W)

abbrev LabelAssignment : Type := (B → t.ExtendedLabel) × (D.J → t.Db)
abbrev CoordinatePair : Type := t.ExtendedLabel × t.Db
abbrev SegmentOutputs : Type := ∀ j, t.Dc j

def readCoordinate : Q D → LabelAssignment t → CoordinatePair t
  | .inl a, e => (e.1 (D.node a), Classical.arbitrary _)
  | .inr (.inl j), e => (e.1 (D.segmentNode j), e.2 j)
  | .inr (.inr j), e => (Classical.arbitrary _, e.2 j)

def post : Q D → CoordinatePair t → SegmentOutputs t → ℚ
  | .inr (.inl j), k, o => t.η j k.1 (o j) k.2
  | _, _, _ => 1

open Classical in
def boxCoord (a : Prop) (q : Q D) (k x : CoordinatePair t) (o : SegmentOutputs t) : ℚ :=
  if a then post t q k o else indicator2 (x = k)

theorem box_coord_of_active {a : Prop} (h : a) (q : Q D) (k x : CoordinatePair t) (o : SegmentOutputs t) :
    boxCoord t a q k x o = post t q k o := if_pos h

theorem box_coord_of_inactive {a : Prop} (h : ¬a) (q : Q D) (k x : CoordinatePair t) (o : SegmentOutputs t) :
    boxCoord t a q k x o = indicator2 (x = k) := if_neg h

def singleCoordinateWeight (a : Prop) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → CoordinatePair t) (o : SegmentOutputs t) : ℚ :=
  boxCoord t a q (k ι₀) (x ι₀) o * indicator2 (∀ ι, ι ≠ ι₀ → x ι = k ι)

theorem indexed_box_of_inactive {a : Prop} (h : ¬a) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → CoordinatePair t) (o : SegmentOutputs t) :
    singleCoordinateWeight t a q ι₀ k x o = indicator2 (x = k) := by
  unfold singleCoordinateWeight
  rw [box_coord_of_inactive t h, ← boolIndicator_and]
  exact boolIndicator_congr ⟨fun ⟨h0, h1⟩ => funext fun ι => (eq_or_ne ι ι₀).elim (· ▸ h0) (h1 ι),
    fun e => ⟨congrFun e ι₀, fun ι _ => congrFun e ι⟩⟩

def selectedBoxFactor (V : Type) (H : Finset D.C) : V ⊕ Q D → LabelAssignment t → CoordinatePair t × SegmentOutputs t → ℚ :=
  Sum.elim (fun _ _ _ => 1) fun q e x => boxCoord t (IsSelected H q) q (readCoordinate t q e) x.1 x.2

def selectedBoxTensor [Fintype B] [DecidableEq B] (V : Type) [Fintype V] (H : Finset D.C) :
    (V ⊕ Q D → CoordinatePair t × SegmentOutputs t) → ℚ :=
  weightedProductSum (fun _ => 1) (selectedBoxFactor t V H)

section swap
variable [DecidableEq Z₀] (c : B → Option Z₀)

def swapNodeAssignments (e : LabelAssignment t × (Z₀ → LabelAssignment t)) : LabelAssignment t × (Z₀ → LabelAssignment t) :=
  ((fun b => (c b).elim (e.1.1 b) fun ι => (e.2 ι).1 b,
      fun j => (c (D.segmentNode j)).elim (e.1.2 j) fun ι => (e.2 ι).2 j),
    fun ι => (fun b => if c b = some ι then e.1.1 b else (e.2 ι).1 b,
      fun j => if c (D.segmentNode j) = some ι then e.1.2 j else (e.2 ι).2 j))

theorem swap_node_assignments_twice (e : LabelAssignment t × (Z₀ → LabelAssignment t)) : swapNodeAssignments t c (swapNodeAssignments t c e) = e := by
  refine Prod.ext (Prod.ext (funext fun b => ?_) (funext fun j => ?_))
    (funext fun ι => Prod.ext (funext fun b => ?_) (funext fun j => ?_))
  · cases h : c b <;> simp [swapNodeAssignments, h]
  · cases h : c (D.segmentNode j) <;> simp [swapNodeAssignments, h]
  · by_cases h : c b = some ι <;> simp [swapNodeAssignments, h]
  · by_cases h : c (D.segmentNode j) = some ι <;> simp [swapNodeAssignments, h]

theorem read_coordinate_swap_fst (e : LabelAssignment t × (Z₀ → LabelAssignment t)) (q : Q D) :
    readCoordinate t q (swapNodeAssignments t c e).1 = (c (auxNode D q)).elim (readCoordinate t q e.1) fun ι => readCoordinate t q (e.2 ι) := by
  cases h : c (auxNode D q) <;> rcases q with a | j | j <;> simp_all [readCoordinate, swapNodeAssignments, auxNode]

theorem read_coordinate_swap_snd (e : LabelAssignment t × (Z₀ → LabelAssignment t)) (q : Q D) (ι : Z₀) :
    readCoordinate t q ((swapNodeAssignments t c e).2 ι) =
      if c (auxNode D q) = some ι then readCoordinate t q e.1 else readCoordinate t q (e.2 ι) := by
  by_cases h : c (auxNode D q) = some ι <;> rcases q with a | j | j <;> simp_all [readCoordinate, swapNodeAssignments, auxNode]

theorem read_swap_family_eq_update (e : LabelAssignment t × (Z₀ → LabelAssignment t)) (q : Q D) {ι : Z₀} (h : c (auxNode D q) = some ι) :
    (fun ι' => readCoordinate t q ((swapNodeAssignments t c e).2 ι')) =
      Function.update (fun ι' => readCoordinate t q (e.2 ι')) ι (readCoordinate t q e.1) := by
  funext ι'
  rw [read_coordinate_swap_snd, h, Function.update_apply]
  split_ifs <;> simp_all

theorem read_swap_family_of_none (e : LabelAssignment t × (Z₀ → LabelAssignment t)) (q : Q D) (h : c (auxNode D q) = none) :
    (fun ι' => readCoordinate t q ((swapNodeAssignments t c e).2 ι')) = fun ι' => readCoordinate t q (e.2 ι') := by
  simp [read_coordinate_swap_snd, h]

def swapAssignmentsEquiv {G : Type} (c : G → B → Option Z₀) :
    (G × (Z₀ → LabelAssignment t)) × LabelAssignment t ≃ LabelAssignment t × G × (Z₀ → LabelAssignment t) where
  toFun h := ((swapNodeAssignments t (c h.1.1) (h.2, h.1.2)).1, h.1.1, (swapNodeAssignments t (c h.1.1) (h.2, h.1.2)).2)
  invFun h := ((h.2.1, (swapNodeAssignments t (c h.2.1) (h.1, h.2.2)).2), (swapNodeAssignments t (c h.2.1) (h.1, h.2.2)).1)
  left_inv h := by simp only [Prod.mk.eta, swap_node_assignments_twice]
  right_inv h := by simp only [Prod.mk.eta, swap_node_assignments_twice]

theorem indicator_update_eq (x k : Z₀ → CoordinatePair t) (ι : Z₀) (y : CoordinatePair t) :
    indicator2 (Function.update x ι y = k) = indicator2 (y = k ι) * indicator2 (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [Function.update_eq_iff, boolIndicator_and]

theorem indicator_off_update_eq (x k : Z₀ → CoordinatePair t) (ι : Z₀) (y l : CoordinatePair t) :
    indicator2 (∀ ι', ι' ≠ ι → Function.update x ι y ι' = Function.update k ι l ι') =
      indicator2 (∀ ι', ι' ≠ ι → x ι' = k ι') :=
  boolIndicator_congr (forall₂_congr fun _ h => by rw [Function.update_of_ne h, Function.update_of_ne h])

theorem indicator_update_eq_update (x k : Z₀ → CoordinatePair t) (ι : Z₀) (y l : CoordinatePair t) :
    indicator2 (Function.update x ι y = Function.update k ι l) =
      indicator2 (y = l) * indicator2 (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [indicator_update_eq, Function.update_self]
  congr 1
  exact boolIndicator_congr (forall₂_congr fun _ h => by rw [Function.update_of_ne h])

theorem indexed_box_update_other (a : Prop) (q : Q D) {ι₀ ι : Z₀} (h : ι₀ ≠ ι) (k x : Z₀ → CoordinatePair t)
    (y l : CoordinatePair t) (o : SegmentOutputs t) :
    indicator2 (x ι = k ι) * singleCoordinateWeight t a q ι₀ (Function.update k ι l) (Function.update x ι y) o =
      singleCoordinateWeight t a q ι₀ k x o * indicator2 (y = l) := by
  simp only [singleCoordinateWeight, Function.update_of_ne h]
  rw [mul_left_comm, mul_assoc]
  congr 1
  rw [← boolIndicator_and, ← boolIndicator_and]
  refine boolIndicator_congr ⟨fun ⟨h1, h2⟩ => ⟨fun ι' h' => ?_, by simpa using h2 ι h.symm⟩,
    fun ⟨h1, h2⟩ => ⟨h1 ι h.symm, fun ι' h' => ?_⟩⟩
  · rcases eq_or_ne ι' ι with rfl | h''
    · exact h1
    · simpa [Function.update_of_ne h''] using h2 ι' h'
  · rcases eq_or_ne ι' ι with rfl | h''
    · simpa using h2
    · simpa [Function.update_of_ne h''] using h1 ι' h'

end swap

variable (X X₀ Z₀ W₀) in
abbrev CombinedTensorIndex : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (Z₀ → LabelAssignment t)

variable (Z₀ W₀) in
abbrev SampleDomain : Type := (Z₀ × W₀) × (Z₀ → CoordinatePair t) × SegmentOutputs t

def gen (hz a : Prop) (q : Q D) (ι₀ : Z₀) (w : W₀) (k : Z₀ → CoordinatePair t) (x : SampleDomain Z₀ W₀ t) : ℚ :=
  indicator2 (q.isLeft → x.1.2 = w) * indicator2 (hz → x.1.1 = ι₀) * singleCoordinateWeight t a q ι₀ k x.2.1 x.2.2

def growthFactor (hz a : Q D → Prop) (ι₀ : Q D → (B → Z₀) → Z₀) :
    ∀ p, CombinedTensorIndex Z₀ W₀ X X₀ t → sumFamily (fun v => X v × X₀ v) (fun _ : Q D => SampleDomain Z₀ W₀ t) p → ℚ
  | .inl v, h, x => indicator2 (x = h.1.1 v)
  | .inr q, h, x => gen t (hz q) (a q) q (ι₀ q h.1.2.1) (h.1.2.2 (auxNode D q))
      (fun ι => readCoordinate t q (h.2 ι)) x

variable [Fintype B] [DecidableEq B] [Fintype Z]

def nodeWeightedContraction (T : StructuralData B Z W V X) (l : B → t.ExtendedLabel) : (∀ v, X v) → ℚ :=
  T.weightedContraction (fun b => t.u b (l b)) fun b => t.θ b (l b)

variable (T : StructuralData B Z W V X) (T₀ : StructuralData B Z₀ W₀ V X₀)

def wt (s : B → Finset Z₀) (h : CombinedTensorIndex Z₀ W₀ X X₀ t) : ℚ :=
  indicator2 (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    nodeWeightedContraction t T (fun b => (h.2 (h.1.2.1 b)).1 b) fun v => (h.1.1 v).1)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]

def growthTensor (s : B → Finset Z₀) (H : Finset D.C) :
    (∀ p, sumFamily (fun v => X v × X₀ v) (fun _ : Q D => SampleDomain Z₀ W₀ t) p) → ℚ :=
  weightedProductSum (wt t T T₀ s) (growthFactor t (IsGradeExposed H) (IsSelected H) fun q z => z (auxNode D q))

end AuxiliaryTheory.PlanarValuation.TensorGrowth
