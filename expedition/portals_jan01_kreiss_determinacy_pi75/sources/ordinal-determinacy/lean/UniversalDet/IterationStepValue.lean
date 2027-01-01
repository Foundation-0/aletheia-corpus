import UniversalDet.IterationSettled

/-! The complete recursive value at one step. Existence and uniqueness
hold over all ground sets, including malformed candidates. The output
contains exactly the level and row data used by subsequent stages. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing Order
variable {M H I P R t K Y X : Z} {α : Type} {S : Series} {i j σ κ : Ord}

theorem Success.code_mem {x : Data} (h : Success M S i t x) : x.code ∈ M := by
  have m := h.ctx.base.model
  exact m.ordered (m.ordered h.ctx.base.order.conditions h.ctx.base.order.order)
    (m.ordered (m.ordered h.ctx.row h.ctx.high) h.terms)

theorem Success.increasing {x : Data} (h : Success M S i t x) (hj : j < i) :
    (S j).γ ≤ x.γ := h.above j hj

theorem Success.advances_at {x : Data} (h : Success M S i t x)
    (prev : Success M S j t (S j)) (eq : j+1 = i) : (S j).γ < x.γ :=
  prev.advances.trans_eq (h.adj j eq)

def Output (M H I P R t : Z) (x : Data) : Prop :=
  x.P = P ∧ x.R = R ∧ x.code ∈ M ∧ StepValue M H I P R t x.code ∧
    ∀ Y ∈ M, StepValue M H I P R t Y → Y = x.code

theorem Output.unique {d : Data} (h : Output M H I P R t d) :
    ∃! Y, Y ∈ M ∧ StepValue M H I P R t Y :=
  ⟨_,⟨h.2.2.1,h.2.2.2.1⟩,fun _ a => h.2.2.2.2 _ a.1 a.2⟩

theorem Output.result {d : Data} (h : Output M H I P R t d) (hy : Y ∈ M)
    (ok : StepValue M H I P R t Y) : Y = d.code := h.2.2.2.2 _ hy ok

end
end UniversalDet.Stages

namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j : Ord} {g : Set P}

open Stages
variable {t : P} {κ : Ord}
namespace Staged
variable (d : Staged a S H) (e : Levels C S)

include d e
variable (top : ∀ i < T.endPt, T.read t i = ∅)
include top

theorem finish (s : Seed.Supply M) (k : Stages.Settled M H C.poset a.relation
    (C.code t) S T.endPt κ) :
    ∃ x, Output M H T.endPt.toZFSet C.poset a.relation (C.code t) x ∧
      Success M S T.endPt (C.code t) x := by
  obtain ⟨B,⟨hb,choice⟩,unique⟩ := d.choose e top s k.level
  obtain ⟨G,gen⟩ := d.exists_filter t
  have pos := Ordinal.omega0_pos.trans (k.level G gen).infinite
  obtain ⟨eq,lt⟩ := d.choice_result e top k.mem pos hb choice
  have ht := groundTop d.pres a top
  have high := d.ctx.model.rankOrdinal hb
  obtain ⟨U,⟨hu,r⟩,u⟩ := UniversalDet.Row.unique d.base ht d.ctx.count high
  let x : Data := ⟨C.poset,a.relation,κ,B.rank,U⟩
  have ch : Seed.Chosen M C.poset a.relation (C.code t) κ.toZFSet B.rank.toZFSet :=
    by rwa [eq]
  have h : Success M S T.endPt (C.code t) x :=
    ⟨⟨d.base,d.ctx.count,k.mem,high,pos⟩,ht,hu,r,ch,k.level,k.above,k.adj,lt⟩
  refine ⟨x,⟨rfl,rfl,h.code_mem,⟨_,k.mem,_,high,_,hu,k.chose,ch,r,rfl⟩,?_⟩,h⟩
  rintro Y _ ⟨K,hk,D,hd,V,hv,v,b,z,rfl⟩
  obtain rfl := k.unique _ hk v
  have w := (unique D ⟨hd,b⟩).trans eq.symm
  subst D
  rw [u V ⟨hv,z⟩]
  rfl

theorem complete (dc : Forcing.DC M) (s : Seed.Supply M)
    (prev : ∀ j, j+1 = T.endPt →
      Seed.Chosen M (S j).P (S j).R (C.code t) (S j).γ.toZFSet (S j).δ.toZFSet) :
    ∃ x, Output M H T.endPt.toZFSet C.poset a.relation (C.code t) x ∧
      Success M S T.endPt (C.code t) x := by
  obtain ⟨κ,k⟩ := d.settled e top dc prev
  exact d.finish e top s k

theorem complete_at (empty : C.code t = ∅) (dc : Forcing.DC M) (s : Seed.Supply M)
    (prev : ∀ j < T.endPt, Success M S j ∅ (S j)) :
    ∃ x, Output M H T.endPt.toZFSet C.poset a.relation ∅ x ∧
      Success M S T.endPt ∅ x := by
  rw [← empty] at prev ⊢
  exact d.complete e top dc s (fun j hj => (prev j ((Order.lt_succ j).trans_eq hj)).choice)

end Staged

end
end UniversalDet.Iteration.Frame
