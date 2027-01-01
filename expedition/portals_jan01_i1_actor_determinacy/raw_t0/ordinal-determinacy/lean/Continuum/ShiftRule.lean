import Continuum.ShiftCases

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

def proposed (φ : Form (Fin 1)) (M t I H P R Y : Z) :=
  ∃ K ∈ M, ∃ D ∈ M, ∃ U ∈ M, Select φ M H I P R t K D ∧
    Row.Reservoir M P R t D U ∧ Y = Stages.record P R K D U

def iteration (φ : Form (Fin 1)) : Recurrence.Rule := fun M t I H Y =>
  ∃ P ∈ M, ∃ R ∈ M, Block.CarrierTest M H I P ∧ Block.OrderTest M H I P R ∧
    proposed φ M t I H P R Y

theorem iteration_code (φ : Form (Fin 1)) : Recurrence.Code (iteration φ) := by
  intro α z i f y
  unfold iteration
  iterate 2 apply Expressible.bound
  apply Expressible.conj
  · apply Block.carrier_code
  apply Expressible.conj
  · apply Block.order_code
  unfold proposed
  iterate 3 apply Expressible.bound
  apply Expressible.conj
  · apply select_code
  apply Expressible.conj
  · apply Row.reservoir_code
  apply Stages.record_code

/- Carrier and relation extensionality as in Long.iteration_iff. -/
theorem iteration_iff (d : Block.Layer M S i H P R) :
    iteration φ M t i.toZFSet H Y ↔ proposed φ M t i.toZFSet H P R Y := by
  have hc (p : Z) (hp : p ∈ M) := Block.carrier_iff d.toBackground d.tab hp
  have u := Block.actual d.toPrior d.tab
  have c : Block.carrier M H i.toZFSet = P := ZFSet.ext fun p =>
    (u.carrier p).trans (d.ident.carrier p).symm
  rw [c] at u
  have eq : R = Block.relation M H i.toZFSet P := by
    ext z
    constructor
    · intro h
      obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (d.ident.typed h)
      exact (u.rel x y).mpr ((d.ident.rel x y).mp h)
    intro h
    obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (u.typed h)
    exact (d.ident.rel x y).mpr ((u.rel x y).mp h)
  constructor
  · rintro ⟨p,hp,r,_,v,o,b⟩
    have e : p = P := ZFSet.ext fun x => ((hc _ hp).mp v x).trans (d.ident.carrier x).symm
    subst p
    rwa [(Block.order_iff.mp o).trans eq.symm] at b
  exact fun y => ⟨P,d.carrier,R,d.relation,(hc _ d.carrier).mpr d.ident.carrier,
    Block.order_iff.mpr eq,y⟩


structure Ready (φ : Form (Fin 1)) (M : Z) (S : Series) (i : Ord) (t : Z) (d : Data) : Prop where
  ctx : Row.Context M d.P d.R d.γ d.δ
  top : IsTop d.P d.R t
  terms : d.U ∈ M
  reservoir : Row.Reservoir M d.P d.R t d.δ.toZFSet d.U
  level : ∀ G, Generic M d.P d.R G → Rows.Level (extension M G) d.γ
  above : ∀ j < i, Boundary j ∨ Boundary i → (S j).γ ≤ d.γ
  history : ∃ H, Background M S i ∧ Table M S i H ∧
    Select φ M H i.toZFSet d.P d.R t d.γ.toZFSet d.δ.toZFSet

theorem Ready.code_mem {d : Data} (u : Ready φ M S i t d) : d.code ∈ M := by
  have m := u.ctx.base.model
  exact m.ordered (m.ordered u.ctx.base.order.conditions u.ctx.base.order.order)
    (m.ordered (m.ordered u.ctx.row u.ctx.high) u.terms)

end
end CanonicalContinuum.Flat.Shift
