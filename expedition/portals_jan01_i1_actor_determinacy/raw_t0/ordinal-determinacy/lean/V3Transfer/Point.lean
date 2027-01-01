import V3Transfer.Reflect
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}

variable {ι : UniversalDet.Ord}
local notation "L₁" => ι.toZFSet
local notation "D₁" => δ.toZFSet
local notation "P₀" => CanonicalContinuum.Collapse.conditions B L₁ D₁

local notation "A₁" => extension B G
local notation "C₁" => extension A₁ H
local notation "I₁" => Tag.vertices B β
local notation "R₁" => Tag.relation B β
local notation "P₁" => poset A₁ I₁ R₁ κ.toZFSet I₁
local notation "S₁" => inclusion P₁
open CanonicalContinuum.Definition CanonicalContinuum.Recovery

theorem first_short (u : StageOne B ι δ G) (b : Omega.Big B κ) (r : PowerBound B κ) :
    Short B κ P₀ := by
  have m := u.ground.1
  have i : ι ≤ δ := by
    by_contra! e
    exact CanonicalContinuum.Collapse.uncountable m ((u.source.small _ e).chain u.target.cover m
      m.omega_mem u.target.mem (reals_mem m))
  have d : δ < κ := by
    obtain ⟨α,l,F,f,q,z⟩ := r _ b.uncountable
    exact lt_of_le_of_lt (le_of_not_gt (fun e => u.target.least _ e ⟨_,f,isFunc_unique q,z⟩)) l
  have p := Low.short_product m b r u.source.mem u.target.mem
    (small_ordinal m b.card.1 (i.trans_lt d)) (small_ordinal m b.card.1 d)
  have y := m.product u.source.mem u.target.mem
  exact (p.power m b.card.1 r y).sub m (m.power _ y) u.first.base.order.conditions
    ⟨_,u.first.greatest.1⟩ (fun _ k => (mem_sep.mp k).1)

theorem first_orders (u : StageOne B ι δ G) : Preserves B A₁ :=
  small_preserves u.ground u.first.base u.generic (fun _ => first_short u)

def FirstPoint (M : Z) (η κ : UniversalDet.Ord) :=
  η.toZFSet ∈ M ∧ η < κ ∧ Inacc M κ ∧ ∀ α, η < α → α < κ → ¬ Inacc M α

theorem first_above (m : ModelsZFC M) (l : UnboundedExtendibles M) (k : η.toZFSet ∈ M) :
    ∃ κ, FirstPoint M η κ := by
  obtain ⟨γ,a,e⟩ := l _ k
  have x : ∃ γ, η < γ ∧ Inacc M γ := ⟨γ,a,High.big m.1 e,High.strong m e⟩
  obtain ⟨κ,⟨j,y⟩,p⟩ := (wellFounded_lt : WellFounded ((· < ·) : UniversalDet.Ord → _ → Prop)).has_min
    {γ | η < γ ∧ Inacc M γ} x
  exact ⟨_,k,j,y,fun α b d z => p α ⟨b,z⟩ d⟩

theorem point_up (u : StageOne B ι δ G) (p : FirstPoint B η κ) : FirstPoint A₁ η κ := by
  have o := u.first.base
  have s := o.ground u.generic
  have v := o.zf u.generic
  obtain ⟨a,l,⟨b,r⟩,e⟩ := p
  have t := first_short u b r
  refine ⟨s a,l,⟨big_up o u.generic t b,power_up o u.generic t b r⟩,?_⟩
  rintro α k n ⟨j,y⟩
  have w := b.low u.ground.1 n
  exact e α k n ⟨big_down s w j,power_down u.ground v s w j y⟩

theorem nonmeasurable_point (m : ModelsZFC M) (v : ModelsZFC V) (s : M ⊆ V)
    (p : FirstPoint M η κ) : ¬ Cutoffs.Measurable V κ := by
  intro h
  obtain ⟨α,k,n,j,y⟩ := many_inacc v h p.2.1
  have w := p.2.2.1.1.low m.1 n
  exact p.2.2.2 α k n ⟨big_down s w j,power_down m v.1 s w j y⟩

def Bounds (B P I : Z) (β η : UniversalDet.Ord) :=
  β + Ω₀ ≤ η ∧ Lists B η.toZFSet P ∧ Lists B η.toZFSet I

theorem point_exists (u : StageOne B ι δ G) (l : UnboundedExtendibles B) (a : β.toZFSet ∈ B) :
    ∃ η κ, Bounds B P₀ I₁ β η ∧ FirstPoint B η κ := by
  obtain ⟨γ,j,_,_,w,_⟩ := High.select u.first.base u.generic l a
  have m := u.ground
  have k := High.big m.1 w
  have h := k.low m.1 j
  have i := Tag.nodes_mem m.1 h (m.1.power _ a)
  have n : (I₁).Nonempty := Tag.nonempty (Tag.extra β)
  obtain ⟨μ,d⟩ := size_exists m i n
  obtain ⟨ν,q⟩ := size_exists m u.first.base.order.conditions ⟨_,u.first.greatest.1⟩
  have max_mem {α ν : UniversalDet.Ord} (b : α.toZFSet ∈ B) (c : ν.toZFSet ∈ B) : (max α ν).toZFSet ∈ B := by
    rcases le_total α ν with i | i
    · rwa [max_eq_right i]
    rwa [max_eq_left i]
  have e := max_mem (max_mem h d.mem) q.mem
  obtain ⟨κ,f⟩ := first_above m l e
  exact ⟨_,_,⟨(le_max_left _ _).trans (le_max_left _ _),
    q.cover.adjust (sub (le_max_right _ _)) (fun _ z => z),
    d.cover.adjust (sub ((le_max_right _ _).trans (le_max_left _ _))) (fun _ z => z)⟩,f⟩

end
end V3Transfer
