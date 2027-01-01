import Continuum.ShiftSeries
import UniversalDet.LimitRun

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Recurrence
variable {M H G F N V D x y z a b u I J K : Z}
    {i j k γ δ ε α β : Ord} {ι : Type}
local notation "ι₀" => i.toZFSet
local notation "ι₁" => j.toZFSet
open UniversalDet.Stages (Series Data Background Table Over over_iff)
variable {S : Series} {φ : Form (Fin 1)} {P R Y t : Z}

open UniversalDet.Limit
open UniversalDet.Limit.Family (Process Basic Nested System)
variable {r : Recurrence.Rule}

/- From UniversalDet.LimitLegal, with the actual mixed condition test. -/
structure Legal (r : Recurrence.Rule) (D : Z) (S : Stages.Series) : Prop
    extends Process r D S where
  prior : ∀ i : Ord, i.toZFSet ∈ D → Block.Prior D S i
  hom : ∀ i : Ord, i.toZFSet ∈ D → RelativeHomogeneous D (S i).P (S i).R {∅}
  closed : ∀ i : Ord, i.toZFSet ∈ D → LiteralClosed D (S i).P (S i).R

namespace Legal
variable (w : Legal r D S)
include w

theorem actual (hi : i.toZFSet ∈ D) : Block.Identifies D S i (S i).P (S i).R :=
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
  have k := adm _ z ((d.rel _ _).mpr ⟨hp,u z,(Block.through_cut lt.le).mpr Block.reflexive⟩)
  let x := Stages.joinAt i q p
  have hx : x ∈ (S j).P := (d.carrier _).mpr (a.join c.toBackground lt.le b)
  refine ⟨x,hx,(d.rel _ _).mpr ⟨hx,hp,Block.strong_join b.tidy ((e.rel _ _).mp k).2.2⟩,
    (d.rel _ _).mpr ⟨hx,u hq,?_⟩,?_⟩
  · have h : Block.Strong D S j x (takeBelow i.toZFSet x) :=
      (Block.through_cut lt.le).mpr Block.reflexive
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

theorem legal (φ : Form (Fin 1)) (b : Basis M) (cnt : (M : Set Z).Countable) :
    Legal (iteration φ) M (stages φ M) := by
  refine ⟨⟨iteration_code φ,b.model,fun _ h => (built_at φ b cnt h).coded⟩,
    fun _ h => (layer b cnt h).toPrior,fun _ h => (built_at φ b cnt h).hom,?_⟩
  intro i h
  let r := layer (φ := φ) b cnt h
  have u := setup (φ := φ) b cnt h
  have st := r.staged (fun _ k => (u _ k).top) (fun _ k => (u _ k).reservoir)
  have lv := levels (C := r.coding) (fun _ k => k.2) u
  have ok := st.closed lv r.top_empty
  rw [r.rel_eq] at ok
  exact ok

theorem system (φ : Form (Fin 1)) (b : Basis M) (cnt : (M : Set Z).Countable) :
    Family.System (iteration φ) M (stages φ M) := (legal φ b cnt).system

end
end CanonicalContinuum.Flat.Shift
