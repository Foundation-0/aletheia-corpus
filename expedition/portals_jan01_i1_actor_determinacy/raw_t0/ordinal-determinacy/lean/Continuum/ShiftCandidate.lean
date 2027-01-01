import Continuum.ShiftBefore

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

def Candidate (φ : Form (Fin 1)) (M : Z) (S : Stages.Series) (H P R t : Z) (i : Ord) :=
  ∃ γ δ : Ord, γ.toZFSet ∈ M ∧ δ.toZFSet ∈ M ∧
    (∀ G, Generic M P R G → Rows.Level (extension M G) γ) ∧
    (∀ j < i, Boundary j ∨ Boundary i → (S j).γ ≤ γ) ∧
    ∀ K ∈ M, ∀ D ∈ M, Select φ M H i.toZFSet P R t K D ↔
      K = γ.toZFSet ∧ D = δ.toZFSet

namespace Staged
include d e top

theorem choose_row (s : Seed.Supply M)
    (r : Z → Prop) (mem : κ.toZFSet ∈ M)
    (level : ∀ G, GenericOver a M G → Rows.Level (extension M G) κ)
    (above : ∀ j < T.endPt, Boundary j ∨ Boundary T.endPt → (S j).γ ≤ κ)
    (spec : ∀ K ∈ M, r K ↔ K = κ.toZFSet)
    (eq : ∀ K D, Select φ M H T.endPt.toZFSet C.poset a.relation (C.code t) K D ↔
      r K ∧ Seed.Chosen M C.poset a.relation (C.code t) K D) :
    Candidate φ M S H C.poset a.relation (C.code t) T.endPt := by
  obtain ⟨B,⟨hb,u⟩,un⟩ := d.choose e top s level
  obtain ⟨G,g⟩ := d.exists_filter t
  have pos := Ordinal.omega0_pos.trans (level G g).infinite
  have rfl' := (d.choice_result e top mem pos hb u).1
  refine ⟨κ,B.rank,mem,d.ctx.model.rankOrdinal hb,level,above,?_⟩
  intro K k D b
  rw [eq,spec _ k,rfl']
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,un _ ⟨b,h⟩⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,u⟩

omit e in
theorem make (w : Candidate φ M S H C.poset a.relation (C.code t) T.endPt) :
    ∃ x : Stages.Data, x.P = C.poset ∧ x.R = a.relation ∧
      Ready φ M S T.endPt (C.code t) x ∧
      ∀ Y ∈ M, proposed φ M (C.code t) T.endPt.toZFSet H C.poset a.relation Y ↔ Y = x.code := by
  obtain ⟨γ,δ,k,h,l,r,u⟩ := w
  have ht := groundTop d.pres a top
  obtain ⟨G,g⟩ := d.exists_filter t
  have pos := Ordinal.omega0_pos.trans (l G g).infinite
  obtain ⟨U,⟨hu,b⟩,one⟩ := UniversalDet.Row.unique d.base ht d.ctx.count h
  let x : Stages.Data := ⟨C.poset,a.relation,γ,δ,U⟩
  have v := (u _ k _ h).mpr ⟨rfl,rfl⟩
  refine ⟨x,rfl,rfl,⟨⟨d.base,d.ctx.count,k,h,pos⟩,ht,hu,b,l,r,H,d.ctx,d.table,v⟩,?_⟩
  intro Y _
  constructor
  · rintro ⟨K,hk,D,hd,V,hv,f,z,rfl⟩
    obtain ⟨rfl,rfl⟩ := (u _ hk _ hd).mp f
    rw [one V ⟨hv,z⟩]
    rfl
  rintro rfl
  exact ⟨_,k,_,h,_,hu,v,b,rfl⟩

end Staged

end
end CanonicalContinuum.Flat.Shift
