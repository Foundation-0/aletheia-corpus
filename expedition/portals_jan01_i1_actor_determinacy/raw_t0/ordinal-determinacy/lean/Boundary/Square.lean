import Boundary.Bridge
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Classical

/-!
A literal common target formulation with no normalization hypothesis.
The presentation of the upper map uses the iterated-ultrafilter identity
of Goldberg §2.2. Its values on first-stage functions are the classes
of their pullbacks along the first projection.
-/
structure Unary (D : Z) where
  val : Z → Z
  code : Fn D val

instance : CoeFun (Unary D) (fun _ => Z → Z) := ⟨Unary.val⟩

def Unary.ground (h : x ∈ D) : Unary D := ⟨fun _ => x,Tm.const h⟩
def Unary.lift (a : Unary D) : Pt D := ⟨fun i _ => a i,a.code.use (Tm.var (some ()))⟩

theorem Unary.graph (m : ModelsZF D) (hi : I ∈ D) (a : Unary D) :
    graphOn I a.val ∈ D := graph_mem m hi a.code
theorem Unary.all (m : ModelsZF D) {f : Z → Z} (hf : graphOn I f ∈ D) :
    ∃ a : Unary D, ∀ i ∈ I, a i = f i :=
  ⟨⟨ev (graphOn I f),by model⟩,fun _ h => ev_graph h⟩

structure Raw (D I U : Z) where
  base : IsMeasure D I U
  Y : Z
  W : Z
  hy : Y ∈ D
  hw : W ∈ D
  good : AE U fun i => IsMeasure D (ev Y i) (ev W i)

def Raw.test (r : Raw D I U) (p : Z → Z → Prop) := AE U fun i => AE (ev r.W i) (p i)
def Step.raw (S : Step D I U) : Raw D I U :=
  ⟨S.base,S.Y,S.W,S.hy,S.hw,AE.of_all S.base S.fiber⟩

theorem Raw.normalize (r : Raw D I U) (m : ModelsZF D) :
    ∃ S : Step D I U, (AE U fun i => ev S.Y i = ev r.Y i ∧ ev S.W i = ev r.W i) ∧
      ∀ p, r.test p ↔ S.big p := by
  obtain ⟨A,a,k⟩ := r.good
  have hi := dom r.base
  have ha := (r.base.parts a).1
  have hu := r.base.internal
  have hw := r.hw
  have hy := r.hy
  let y := fun i => if i ∈ A then ev r.Y i else I
  let w := fun i => if i ∈ A then ev r.W i else U
  have t (i : Z) (b : i ∈ I) : IsMeasure D (ev (graphOn I y) i) (ev (graphOn I w) i) := by
    rw [ev_graph b,ev_graph b]
    unfold y w
    split
    · exact k _ (by assumption)
    · exact r.base
  let S : Step D I U := ⟨r.base,graphOn I y,graphOn I w,
    graph_mem m hi (by unfold y; model),graph_mem m hi (by unfold w; model),t⟩
  have l : AE U fun i => ev S.Y i = ev r.Y i ∧ ev S.W i = ev r.W i := by
    refine ⟨A,a,?_⟩
    intro i b
    have c := (r.base.parts a).2 b
    simp only [S,ev_graph c,y,w,ite_eq_left b,and_self]
  refine ⟨S,l,fun p => AE.by_agreement r.base ?_⟩
  exact l.mono r.base fun i _ e => by rw [e.2]

/-- A presentation onto the common membership structure. No
extensionality, well-foundedness or elementary transfer assumed. -/
structure Upper {N : Type 1} (R : N → N → Prop) (r : Raw D I U) where
  toTarget : Pt D → N
  onto : Function.Surjective toTarget
  eq : ∀ a b, toTarget a = toTarget b ↔ r.test fun i x => a i x = b i x
  mem : ∀ a b, R (toTarget a) (toTarget b) ↔ r.test fun i x => a i x ∈ b i x

def Upper.arrow {N : Type 1} {R : N → N → Prop} {r : Raw D I U}
    (h : Upper R r) (a : Unary D) := h.toTarget a.lift

def Square (D I J U V : Z) :=
  ∃ (N : Type 1) (R : N → N → Prop) (r : Raw D I U) (s : Raw D J V)
    (a : Upper R r) (b : Upper R s),
    ∀ (x : Z) (h : x ∈ D), a.arrow (Unary.ground h) = b.arrow (Unary.ground h)

theorem Square.to_internal (h : Square D I J U V) (m : ModelsZF D) : Internal D I J U V := by
  obtain ⟨N,R,r,s,a,b,comm⟩ := h
  obtain ⟨S,_,k⟩ := r.normalize m
  obtain ⟨T,_,l⟩ := s.normalize m
  refine ⟨S,T,⟨⟨fun x y => a.toTarget x = b.toTarget y,?_,?_,?_,?_,fun h => comm _ h⟩⟩⟩
  · intro x
    obtain ⟨y,e⟩ := b.onto (a.toTarget x)
    exact ⟨_,e.symm⟩
  · exact fun y => a.onto (b.toTarget y)
  · intro x y z w t u
    apply Iff.trans ((a.eq x z).trans (k _)).symm
    rw [t,u]
    exact (b.eq y w).trans (l _)
  · intro x y z w t u
    apply Iff.trans ((a.mem x z).trans (k _)).symm
    rw [t,u]
    exact (b.mem y w).trans (l _)

def Step.setoid (S : Step D I U) : Setoid (Pt D) :=
  ⟨S.eq,⟨S.refl,S.symm,S.trans⟩⟩

def Step.rel (S : Step D I U) : Quotient S.setoid → Quotient S.setoid → Prop :=
  Quotient.lift₂ S.mem fun _ _ _ _ h k => propext (S.respects h k)

def Step.upper (S : Step D I U) : Upper S.rel S.raw where
  toTarget := Quotient.mk S.setoid
  onto := Quotient.mk_surjective
  eq := fun _ _ => ⟨Quotient.exact,fun h => @Quotient.sound _ S.setoid _ _ h⟩
  mem := fun _ _ => Iff.rfl

theorem square_of_test (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (h : ProductTest D I J U V) : Square D I J U V := by
  obtain ⟨Q,P,c⟩ := h
  let S := rect m u (dom v) c.row
  let T := rect m v (dom u) c.col
  let a : Upper T.rel S.raw := {
    toTarget := fun x => T.upper.toTarget x.swap
    onto := fun z => by
      obtain ⟨x,rfl⟩ := T.upper.onto z
      exact ⟨x.swap,rfl⟩
    eq := fun x y => (T.upper.eq x.swap y.swap).trans (Iff.symm
      (c.flip m u v (E := fun i j => x i j = y i j) (by unfold Pred₂; pointwise)))
    mem := fun x y => (T.upper.mem x.swap y.swap).trans (Iff.symm
      (c.flip m u v (E := fun i j => x i j ∈ y i j) (by unfold Pred₂; pointwise))) }
  exact ⟨_,T.rel,S.raw,T.raw,a,T.upper,fun _ _ => rfl⟩

theorem square_iff (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V) :
    Square D I J U V ↔ ProductTest D I J U V :=
  ⟨fun h => diagram_test m (h.to_internal m),square_of_test m u v⟩


end
end UniversalDet.Boundary

