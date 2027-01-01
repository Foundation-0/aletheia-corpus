import Continuum.ShiftSystem

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Limit.Packing
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F N V D : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j k γ δ ε : Ord} {t : P}
variable {φ : Form (Fin 1)} {κ : Ord} {Y : Z}
variable (d : Staged a S H) (e : Levels C S)
    (top : ∀ i < T.endPt, T.read t i = ∅)

open UniversalDet.Limit

namespace Staged
include d e top

theorem columns (u : Before φ M S T.endPt (C.code t)) (gen : GenericOver a M G) :
    SuccessorColumns a (fun i => (S i).γ) G := by
  constructor
  · rintro _ ⟨j,rfl⟩ h
    have l := (lt_succ _).trans h
    have p := d.passage e top gen l ((u _ l).start ⟨_,rfl⟩)
    exact p.induction_step.ready.below.trans_eq (u _ h).middle.1.symm
  rintro _ ⟨j,rfl⟩ h L q ne
  have l := (lt_succ _).trans h
  have p := d.passage e top gen l ((u _ l).start ⟨_,rfl⟩)
  have s : M ⊆ front M S G T.endPt (3*j) := by
    rw [front,ite_eq_left l]
    exact (u _ l).ctx.base.ground (d.project l gen)
  rw [(u _ h).middle.1] at q
  have k := p.row.covers p.model s (u _ l).ctx.high p.level q ne
  rw [front,ite_eq_left h] at k
  rw [d.earlier _ h]
  exact k

def concrete {B : Ord → Prop}
    (literal : ∀ i ≤ T.endPt, ∀ p, C.code (T.proj i p) = takeBelow i.toZFSet (C.code p))
    (direct : ∀ i ≤ T.endPt, B i → i ∈ C.cuts)
    (u : Before φ M S T.endPt (C.code t)) :
    Concrete a (d.tower e) (fun i => (S i).γ) B where
  pres := d.pres
  realized := d.realized _
  tokens := d.tokens _
  size := d.size _
  top := t
  empty := top
  tail := d.tail
  literal := literal
  direct := direct
  real _ := d.real
  all _ := d.all
  early _ := d.early _
  columns _ gen := d.columns e top u gen

end Staged

def Realization (D A R : Z) (i : Ord) (B : Ord → Prop) :=
  ∃ (Q : Type 1) (_ : Preorder Q) (T : Iteration.Frame Ord Q Z Z)
    (C : Coding D T) (a : Alphabet C) (worlds : Bundle C) (γ : Ord → Ord),
    Nonempty (Concrete a worlds γ B) ∧ T.endPt = i ∧ C.poset = A ∧ a.relation = R

theorem realization (φ : Form (Fin 1)) (b : Basis M) (cnt : (M : Set Z).Countable)
    (h : i.toZFSet ∈ M) :
    Realization M (stages φ M i).P (stages φ M i).R i (Reflected M) := by
  let r := layer (φ := φ) b cnt h
  have u := setup (φ := φ) b cnt h
  have st := r.staged (fun _ k => (u _ k).top) (fun _ k => (u _ k).reservoir)
  have lv := levels (C := r.coding) (fun _ k => k.2) u
  have direct : ∀ j ≤ r.frame.endPt, Reflected M j → j ∈ r.coding.cuts :=
    fun _ l z => ⟨l,(system φ b cnt).cut z⟩
  have k := st.concrete lv r.top_empty (r.literal (C := r.coding) (fun _ => rfl)) direct (φ := φ) u
  exact ⟨r.Point,inferInstance,r.frame,r.coding,r.alphabet,_,_,⟨k⟩,rfl,rfl,r.rel_eq⟩

end
end CanonicalContinuum.Flat.Shift
