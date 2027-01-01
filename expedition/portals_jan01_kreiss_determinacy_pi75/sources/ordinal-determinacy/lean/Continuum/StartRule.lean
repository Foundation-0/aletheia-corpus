import Continuum.ChooseLevel
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit

variable {φ : Form (Fin 1)} {S₁ : Stages.Series} {i₁ j₁ : UniversalDet.Ord}
open UniversalDet.Stages

def proposal (φ : Form (Fin 1)) (M t P R Y : Z) :=
  ∃ K ∈ M, ∃ D ∈ M, ∃ U ∈ M, startAt φ M K ∧
    Seed.Chosen M P R t K D ∧ Row.Reservoir M P R t D U ∧ Y = record P R K D U

def proposed (φ : Form (Fin 1)) (M t I H P R Y : Z) :=
  (Vacant I ∧ proposal φ M t P R Y) ∨ (¬ Vacant I ∧ StepValue M H I P R t Y)

def iteration (φ : Form (Fin 1)) : Recurrence.Rule := fun M t I H Y =>
  ∃ P ∈ M, ∃ R ∈ M, CarrierTest M H I P ∧ Stages.OrderTest M H I P R ∧ proposed φ M t I H P R Y

theorem first_code (φ : Form (Fin 1)) (t p r y : ι) :
    Expressible (fun M v => proposal φ M (v t) (v p) (v r) (v y)) := by
  unfold proposal
  iterate 3 apply Expressible.bound
  apply Expressible.conj (start_code _ _)
  apply Expressible.conj
  · apply Seed.chosen_code
  apply Expressible.conj
  · apply Row.reservoir_code
  apply Stages.record_code

theorem iteration_code (φ : Form (Fin 1)) : Recurrence.Code (iteration φ) := by
  intro α z i f y
  unfold iteration
  iterate 2 apply Expressible.bound
  apply Expressible.conj
  · apply carrier_code
  apply Expressible.conj
  · apply Stages.order_code
  unfold proposed Vacant
  apply Expressible.disj
  · apply Expressible.conj
    · firstOrder
    apply first_code
  apply Expressible.conj
  · firstOrder
  apply stepValue_code

theorem iteration_iff (d : Layer M S₁ i₁ H P R) :
    iteration φ M t i₁.toZFSet H Y ↔ proposed φ M t i₁.toZFSet H P R Y := by
  have hc (p : Z) (hp : p ∈ M) := carrier_iff d.toBackground d.tab hp
  have u := actual d.toPrior d.tab
  have c : Stages.carrier M H i₁.toZFSet = P := ZFSet.ext fun p =>
    (u.carrier p).trans (d.ident.carrier p).symm
  rw [c] at u
  have eq : R = Stages.relation M H i₁.toZFSet P := by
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
    rwa [(Stages.order_iff.mp o).trans eq.symm] at b
  exact fun y => ⟨P,d.carrier,R,d.relation,(hc _ d.carrier).mpr d.ident.carrier,
    Stages.order_iff.mpr eq,y⟩

theorem vacant_iff : Vacant i₁.toZFSet ↔ i₁ = 0 := by
  constructor
  · intro h
    by_contra z
    exact h ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (show 0 < i₁ from bot_lt_iff_ne_bot.mpr z),rfl⟩
  rintro rfl
  rw [Ordinal.toZFSet_zero]
  exact fun ⟨x,h,_⟩ => (notMem_empty x h).elim
end
end CanonicalContinuum.Long
