import Boundary.Product

/-!
Goldberg §2.2, using the iterated-ultrafilter presentation. Represent
a point by an internal two-variable function. The coordinates are
i ∈ I and x ∈ Y(i). Equality and membership are both taken modulo the
sum. The fiber support Y is unrestricted. Normalizing on a null set
does not require selecting points from any of the supports.
-/
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

structure Step (D I U : Z) where
  base : IsMeasure D I U
  Y : Z
  W : Z
  hy : Y ∈ D
  hw : W ∈ D
  fiber : ∀ i ∈ I, IsMeasure D (ev Y i) (ev W i)

structure Pt (D : Z) where
  val : Z → Z → Z
  code : Tm D (fun v : Option Unit → Z => val (v (some ())) (v none))

instance : CoeFun (Pt D) (fun _ => Z → Z → Z) := ⟨Pt.val⟩

theorem Pt.use {α : Type} (f : Pt D) (a b : α) :
    Tm D (fun v => f.val (v a) (v b)) :=
  f.code.lift (Option.elim · b (fun _ => a))

macro "pointwise" : tactic =>
  `(tactic| repeat' first | apply Pt.use | modelStep)

def Pt.fst (D : Z) : Pt D := ⟨fun i _ => i,Tm.var (some ())⟩
def Pt.snd (D : Z) : Pt D := ⟨fun _ x => x,Tm.var none⟩
def Pt.const (h : x ∈ D) : Pt D := ⟨fun _ _ => x,Tm.const h⟩
def Pt.paired (m : ModelsZF D) (a b : Pt D) : Pt D :=
  ⟨fun i x => pair (a i x) (b i x),Tm.ordered m a.code b.code⟩
def Pt.singleton (m : ModelsZF D) (a : Pt D) : Pt D :=
  ⟨fun i x => {a i x},Tm.single m a.code⟩
def Pt.double (m : ModelsZF D) (a b : Pt D) : Pt D :=
  ⟨fun i x => {a i x,b i x},Tm.double m a.code b.code⟩

/-- Every arbitrary internal array of functions is allowed. -/
def Pt.read (m : ModelsZF D) (h : F ∈ D) : Pt D :=
  ⟨fun i x => ev (ev F i) x,by model⟩

/-- Conversely the displayed term has a graph in D on the actual varying fibers. -/
theorem Pt.array (a : Pt D) (m : ModelsZF D) (S : Step D I U) :
    ∃ F ∈ D, ∀ i ∈ I, ∀ x ∈ ev S.Y i, ev (ev F i) x = a i x := by
  have hi := dom S.base
  have hy := S.hy
  refine ⟨graphOn I (fun i => graphOn (ev S.Y i) (a i)),graph_mem m hi ?_,?_⟩
  · apply Tm.graphOn' m (q := fun v x => a (v ()) x) (by model)
    exact a.code
  · intro i h x k
    rw [ev_graph h,ev_graph k]

namespace Step
variable (S : Step D I U) {p q : Z → Z → Prop}

def big (p : Z → Z → Prop) := AE U fun i => AE (ev S.W i) (p i)
def eq (a b : Pt D) := S.big fun i x => a i x = b i x
def mem (a b : Pt D) := S.big fun i x => a i x ∈ b i x

theorem full (h : ∀ i ∈ I, ∀ x ∈ ev S.Y i, p i x) : S.big p :=
  .of_all S.base fun i a => .of_all (S.fiber i a) (h i a)

theorem mono (h : S.big p) (e : ∀ i ∈ I, ∀ x ∈ ev S.Y i, p i x → q i x) : S.big q :=
  AE.mono h S.base fun i a t => t.mono (S.fiber i a) (e _ a)

theorem conj (h : S.big p) (k : S.big q) : S.big fun i x => p i x ∧ q i x :=
  (AE.and h S.base k).mono S.base fun i a t => t.1.and (S.fiber i a) t.2

theorem get (h : S.big p) : ∃ i ∈ I, ∃ x ∈ ev S.Y i, p i x := by
  obtain ⟨i,a,b⟩ := AE.get h S.base
  exact ⟨_,a,b.get (S.fiber i a)⟩

theorem neg (m : ModelsZF D) (hp : Pred₂ D p) (h : ¬ S.big p) :
    S.big fun i x => ¬ p i x := by
  have hw := S.hw
  have r : Pred D (fun i => AE (ev S.W i) (p i)) :=
    Rel.event (P := fun v x => p (v ()) x) m (by model) hp
  apply (AE.other h m S.base r).mono S.base
  intro i a b
  apply AE.other b m (S.fiber i a)
  have t : Rel D (fun v : Option Unit → Z => p (v none) (v (some ()))) :=
    hp.use
  have d := m.trans _ (dom S.base) a
  exact (Tm.const d).subst (P := fun v x => p x (v ())) t

theorem refl (a : Pt D) : S.eq a a := S.full fun _ _ _ _ => rfl

theorem symm {a b : Pt D} (h : S.eq a b) : S.eq b a :=
  S.mono h fun _ _ _ _ k => k.symm

theorem trans {a b c : Pt D} (h : S.eq a b) (k : S.eq b c) : S.eq a c :=
  S.mono (S.conj h k) fun _ _ _ _ t => t.1.trans t.2

theorem respects {a b c d : Pt D} (h : S.eq a b) (k : S.eq c d) :
    S.mem a c ↔ S.mem b d := by
  have l := S.conj h k
  exact ⟨fun t => S.mono (S.conj l t) fun _ _ _ _ e => e.1.1 ▸ e.1.2 ▸ e.2,
    fun t => S.mono (S.conj l t) fun _ _ _ _ e => e.1.1.symm ▸ e.1.2.symm ▸ e.2⟩

theorem not_mem (m : ModelsZF D) {a b : Pt D} (h : ¬ S.mem a b) :
    S.big fun i x => a i x ∉ b i x :=
  S.neg m (p := fun i x => a i x ∈ b i x) (by unfold Pred₂; pointwise) h

theorem proj : ∀ h : I ∈ D, S.mem (Pt.fst D) (Pt.const h) :=
  fun _ => S.full fun _ a _ _ => a

end Step

/-- A bijection between the uncollapsed quotients, specified by a total
relation on representatives. In particular neither direction requires a
simultaneous selection of representatives. -/
structure Over (S : Step D I U) (T : Step D J V) where
  link : Pt D → Pt D → Prop
  forth : ∀ a, ∃ b, link a b
  back : ∀ b, ∃ a, link a b
  eq : ∀ {a b c d}, link a b → link c d → (S.eq a c ↔ T.eq b d)
  mem : ∀ {a b c d}, link a b → link c d → (S.mem a c ↔ T.mem b d)
  ground : ∀ {x : Z} (h : x ∈ D), link (Pt.const h) (Pt.const h)

def Internal (D I J U V : Z) := ∃ (S : Step D I U) (T : Step D J V), Nonempty (Over S T)

def Over.symm {S : Step D I U} {T : Step D J V} (e : Over S T) : Over T S :=
  ⟨fun b a => e.link a b,e.back,e.forth,fun h k => (e.eq h k).symm,
    fun h k => (e.mem h k).symm,e.ground⟩


end
end UniversalDet.Boundary

