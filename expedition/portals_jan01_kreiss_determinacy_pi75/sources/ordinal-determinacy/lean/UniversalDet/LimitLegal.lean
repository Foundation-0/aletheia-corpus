import UniversalDet.LimitFamily
import UniversalDet.StageProjection
import UniversalDet.SuccessorPaste

/-!
# Structural consequences of the actual countable stage presentation

The elementary projection includes existence of greatest joint
extensions, verified here by the literal prefix and suffix. The
quantification over generics in Identifies occurs only in the
countable-ground proof. The consequences used later are first order.
-/
namespace UniversalDet.Limit.Family
noncomputable section
open ZFSet Forcing Search.Code Iteration
variable {r : Recurrence.Rule} {D P R A B p q : Z} {S : Stages.Series} {i j : Ord}

structure Legal (r : Recurrence.Rule) (D : Z) (S : Stages.Series) : Prop
    extends Process r D S where
  prior : ∀ i : Ord, i.toZFSet ∈ D → Stages.Prior D S i
  hom : ∀ i : Ord, i.toZFSet ∈ D → RelativeHomogeneous D (S i).P (S i).R {∅}
  closed : ∀ i : Ord, i.toZFSet ∈ D → LiteralClosed D (S i).P (S i).R

structure Basic (D : Z) (i : Ord) (P R : Z) : Prop where
  base : GroundOrder D P R
  top : IsTop P R ∅
  hom : RelativeHomogeneous D P R {∅}
  closed : LiteralClosed D P R
  tidy : ∀ p ∈ P, Stages.Tidy i.toZFSet p

structure Nested (i : Ord) (P R A B : Z) : Prop where
  proj : Projection P R A B
  reflects : ∀ p ∈ A, ∀ q ∈ A, relates R p q → relates B p q
  take : ∀ p ∈ P, takeBelow i.toZFSet p ∈ A
  paste : Successor.Paste P R A B

structure System (r : Recurrence.Rule) (D : Z) (S : Stages.Series) : Prop
    extends Process r D S where
  basic : ∀ i : Ord, i.toZFSet ∈ D → Basic D i (S i).P (S i).R
  nested : ∀ i j : Ord, i < j → j.toZFSet ∈ D → Nested i (S j).P (S j).R (S i).P (S i).R
  low : ∀ i, Reflected D i → (S i).P ⊆ rankIn D i

namespace Legal
variable (w : Legal r D S)
include w

theorem actual (hi : i.toZFSet ∈ D) : Stages.Identifies D S i (S i).P (S i).R :=
  (w.prior (i+1) (by rw [Ordinal.toZFSet_add_one]; exact w.model.adjoin hi hi)).prev _
    (Order.lt_succ i)

theorem basic (hi : i.toZFSet ∈ D) : Basic D i (S i).P (S i).R :=
  ⟨((w.actual hi).base (w.prior i hi) (w.fields hi).1 (w.fields hi).2.1).order,
    (w.actual hi).top (w.prior i hi).toBackground,w.hom i hi,w.closed i hi,
    fun _ hp => (((w.actual hi).carrier _).mp hp).tidy⟩

theorem paste (lt : i < j) (hj : j.toZFSet ∈ D) :
    Successor.Paste (S j).P (S j).R (S i).P (S i).R := by
  have c := w.prior j hj
  have d := w.actual hj
  have e := c.prev i lt
  intro p hp q hq adm
  have a := (d.carrier _).mp hp
  have b := (e.carrier _).mp hq
  have z := c.projects a lt
  have u := d.sub c lt
  have k := adm _ z ((d.rel _ _).mpr ⟨hp,u z,(Stages.through_cut lt.le).mpr Stages.reflexive⟩)
  let x := Stages.joinAt i q p
  have hx : x ∈ (S j).P := (d.carrier _).mpr (a.join c.toBackground lt.le b)
  refine ⟨x,hx,(d.rel _ _).mpr ⟨hx,hp,Stages.strong_join b.tidy ((e.rel _ _).mp k).2.2⟩,
    (d.rel _ _).mpr ⟨hx,u hq,?_⟩,?_⟩
  · have h : Stages.Strong D S j x (takeBelow i.toZFSet x) :=
      (Stages.through_cut lt.le).mpr Stages.reflexive
    unfold x at h
    rwa [Stages.join_take b.tidy] at h
  · intro y hy yp yq
    apply (d.rel _ _).mpr
    refine ⟨hy,hx,?_⟩
    intro b' l
    unfold x
    rcases lt_or_ge b' i with h|h
    · rw [Stages.join_low h]
      exact ((d.rel _ _).mp yq).2.2 b' l
    · rw [Stages.join_high b.tidy h]
      exact ((d.rel _ _).mp yp).2.2 b' l

theorem nested (lt : i < j) (hj : j.toZFSet ∈ D) :
    Nested i (S j).P (S j).R (S i).P (S i).R := by
  have c := w.prior j hj
  have d := w.actual hj
  exact ⟨d.projection c lt,fun _ hp _ hq => (d.restrict c lt hp hq).mpr,
    fun _ hp => c.projects ((d.carrier _).mp hp) lt,w.paste lt hj⟩

theorem low (h : Reflected D i) : (S i).P ⊆ rankIn D i := by
  intro p hp
  have c := w.prior i h.mem
  have a := ((w.actual h.mem).carrier _).mp hp
  obtain ⟨b,lt,all⟩ := a.fits i le_rfl (w.cut h)
  have t : Stages.Tidy b.toZFSet p := by
    intro z hz
    obtain ⟨k,hk,x,rfl⟩ := a.tidy _ hz
    obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hk
    exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (all _ hj ⟨_,hz⟩),x,rfl⟩
  have u := c.projects a lt
  rw [t.fixed] at u
  exact rankIn_iff.mpr ⟨a.mem,(rank_lt_of_mem u).trans ((w.cut h).2 b lt).1⟩

theorem system : System r D S :=
  ⟨w.toProcess,fun _ hi => w.basic hi,fun _ _ lt hj => w.nested lt hj,fun _ h => w.low h⟩

end Legal
end
end UniversalDet.Limit.Family
