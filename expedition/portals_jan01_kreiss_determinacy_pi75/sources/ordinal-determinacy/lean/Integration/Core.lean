import Integration.Bridge

/-! A single abstract implication. Every conclusion below refers to the
same D. The tower has one definable height function through all ordinals. -/
namespace UniversalDet.Integration
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure Forcing TA Boundary
variable {D I J U V X Y K W F G R i j : Z}

local notation "C" => CountableIn

def Joined (D I J U V : Z) :=
  let S := I ∪ J
  let A := enlargeTo D S U
  let B := enlargeTo D S V
  S ∈ D ∧ IsMeasure D S A ∧ IsMeasure D S B ∧
    ¬ ProductTest D S S A B ∧ ¬ Boundary.Square D S S A B

theorem joined (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (b : ¬ Boundary.Square D I J U V) : Joined D I J U V := by
  have s : I ⊆ I ∪ J := fun _ h => mem_union.mpr (.inl h)
  have t : J ⊆ I ∪ J := fun _ h => mem_union.mpr (.inr h)
  have d := m.un (dom u) (dom v)
  have l := enlarge_measure m u d s
  have r := enlarge_measure m v d t
  have fail : ¬ ProductTest D (I ∪ J) (I ∪ J) (enlargeTo D (I ∪ J) U)
      (enlargeTo D (I ∪ J) V) :=
    fun p => b (square_of_test m u v (retract_test m u v d s t p))
  exact ⟨d,l,r,fail,fun a => fail ((square_iff m l r).mp a)⟩

theorem failure (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) (k : OmegaOne D K)
    (hi : i ∈ D) (o : i.IsOrdinal) (a : j ∈ i) :
    let X := level D K j
    let Y := level D K i
    let I := C D X
    let J := C D Y
    let U := quasi D X
    let V := quasi D Y
    let p := fun t => t ∩ X
    Boundary.Projects D I J U V p ∧ ¬ Boundary.Square D I J U V ∧ ¬ Boundary.Square D J I V U ∧
      ¬ ProductTest D I J U V ∧ ¬ Disintegrates D I J U V p ∧
      (∀ hp : Fn D p, ¬ InternalFactor I J U V hp) ∧ Joined D I J U V := by
  obtain ⟨p,b,c,t,d,e⟩ := tower_boundary m dc ta k hi o a
  have f := level_definable m k.old
  exact ⟨p,b,c,t,d,e,joined m (quasi_ultra m dc ta (f.val (m.trans _ hi a))).measure
    (quasi_ultra m dc ta (f.val hi)).measure b⟩

theorem common_support (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    (∃ S ∈ D, ∃ A B, IsMeasure D S A ∧ IsMeasure D S B ∧
      ¬ ProductTest D S S A B ∧ ¬ Boundary.Square D S S A B) ∧ ¬ ArbitraryUA D := by
  obtain ⟨K,k⟩ := first_uncountable m
  obtain ⟨_,_,_,_,_,_,h,u,v,p,b⟩ :=
    Integration.failure m dc ta k (m.adjoin m.empty m.empty) (isOrdinal_succ isOrdinal_empty)
      (mem_insert _ _)
  exact ⟨⟨_,h,_,_,u,v,p,b⟩,fun ua => b (ua _ h _ _ u v)⟩

def Heights (D : Z) :=
  ∀ X ∈ D, ∀ Y ∈ D, X ⊆ Y →
    let U := quasi D X
    let V := quasi D Y
    let I := C D X
    let J := C D Y
    let p := fun t => t ∩ X
    Boundary.Projects D I J U V p ∧
      (∀ Z ∈ D, Z ⊆ X → ∀ t ∈ J, (t ∩ X) ∩ Z = t ∩ Z) ∧
      (Boundary.Square D I J U V ↔ ProductTest D I J U V) ∧
      (ProductTest D I J U V ↔ Disintegrates D I J U V p) ∧
      ∃ hp : Fn D p,
        (∀ a b : Unary D, (Same U a b ↔ Same V (pre a hp) (pre b hp)) ∧
          (Boundary.Belongs U a b ↔ Boundary.Belongs V (pre a hp) (pre b hp))) ∧
        (∀ x (h : x ∈ D), Same V (pre (Unary.ground h) hp) (Unary.ground h)) ∧
        (Disintegrates D I J U V p ↔ InternalFactor I J U V hp)

theorem heights (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) : Heights D := by
  intro X x Y y sub
  obtain ⟨p,a,b,e,f,g,h⟩ := all_heights m dc ta x y sub
  exact ⟨p,h,e,f,_,a,b,g⟩

def ClassTower (D K : Z) :=
  OmegaOne D K ∧ Fn D (level D K) ∧ Fn D (fun i => quasi D (level D K i)) ∧
  (∀ X ∈ D, X.IsOrdinal → ∃ i ∈ D, i.IsOrdinal ∧ X ∈ level D K i) ∧
  (∀ i ∈ D, i.IsOrdinal →
    graphOn i (fun j => pair (level D K j) (quasi D (level D K j))) ∈ D ∧
    level D K i ∈ D ∧ (level D K i).IsOrdinal ∧ i ⊆ level D K i ∧ K ⊆ level D K i ∧
    FineMeasure D (level D K i) (quasi D (level D K i)) ∧
    ∀ j ∈ i,
      let X := level D K j
      let Y := level D K i
      let I := C D X
      let J := C D Y
      let U := quasi D X
      let V := quasi D Y
      let p := fun t => t ∩ X
      X ∈ Y ∧ Boundary.Projects D I J U V p ∧
      (∀ l ∈ j, ∀ t ∈ J, p t ∩ level D K l = t ∩ level D K l) ∧
      ¬ Boundary.Square D I J U V ∧ ¬ Boundary.Square D J I V U ∧
      ¬ ProductTest D I J U V ∧ ¬ Disintegrates D I J U V p ∧
      (∀ hp : Fn D p, ¬ InternalFactor I J U V hp) ∧ Joined D I J U V) ∧
  ∀ I ∈ D, I.IsOrdinal → ∀ U, IsMeasure D I U →
    (Principal D I U ↔ ∀ i ∈ D, i.IsOrdinal →
      Boundary.Square D I (C D (level D K i)) U (quasi D (level D K i)))

theorem tower (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    ∃ K, ClassTower D K := by
  obtain ⟨K,k,f,q,r,cof⟩ := proper_class m dc ta
  refine ⟨K,k,f,q,cof,?_,fun _ _ o _ u => tower_principal m dc ta k u o⟩
  intro i hi o
  obtain ⟨s,h,l,b,c,u,p⟩ := r i hi o
  refine ⟨s,h,l,b,c,u,?_⟩
  intro j a
  obtain ⟨z,_,t⟩ := p j a
  obtain ⟨e,x⟩ := Integration.failure m dc ta k hi o a
  exact ⟨z,e,t,x⟩

def UniformBound (D : Z) :=
  ∀ I ∈ D, I.IsOrdinal → bound D I I ∈ D ∧ (bound D I I).IsOrdinal ∧
    ∀ L ∈ D, L.IsOrdinal → bound D I I ⊆ L →
      ∀ U, IsMeasure D I U → ¬ Principal D I U →
        ¬ Boundary.Square D I (C D L) U (quasi D L)

theorem uniform_bound (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    UniformBound D := by
  intro I hi o
  obtain ⟨h,k,p⟩ := uniform_failure m dc ta hi o
  exact ⟨h,k,fun L l r a U u b t => p L l r a U u b (t.to_internal m)⟩

def Core (D : Z) :=
  TA.UA D ∧ Boundary.OrdinalUA D ∧
  (∀ I J U V : Z, I.IsOrdinal → J.IsOrdinal → IsMeasure D I U → IsMeasure D J V →
    Boundary.Square D I J U V) ∧
  (∀ I ∈ D, I.IsOrdinal → TA.WellOrdered (IsMeasure D I) (Ketonen D I)) ∧
  (∀ κ : Ord, CardinalIn D κ → TA.WellOrdered (OrdNormal D κ.toZFSet) (Mitchell D κ.toZFSet)) ∧
  (∀ I ∈ D, I.IsOrdinal → ∀ U V, IsMeasure D I U → OrdNormal D I V →
    (Mitchell D I U V ↔ Ketonen D I U V)) ∧
  (∀ X ∈ D, ∃! U : Z, FineMeasure D X U) ∧ TA.Consequences D ∧
  Heights D ∧ (∃ K, ClassTower D K) ∧ UniformBound D ∧
  (∃ S ∈ D, ∃ A B, IsMeasure D S A ∧ IsMeasure D S B ∧
    ¬ ProductTest D S S A B ∧ ¬ Boundary.Square D S S A B) ∧ ¬ ArbitraryUA D

theorem core (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) : Core D := by
  obtain ⟨k,_,a,b,u,h⟩ := TA.verified m dc ta
  have ord := (ordinal_iff m).mp a
  exact ⟨a,ord,fun _ _ _ _ => different_ordinals m ord,k,b,
    fun _ hi o _ _ => mitchell_iff m dc ta hi o,u,h,heights m dc ta,
    tower m dc ta,uniform_bound m dc ta,common_support m dc ta⟩

end
end UniversalDet.Integration
