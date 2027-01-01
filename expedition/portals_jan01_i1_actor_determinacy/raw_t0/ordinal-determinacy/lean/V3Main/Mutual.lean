import V3Main.CrossClub
import Continuum.Crossing
import Continuum.OwnLegal
import Continuum.Acquires
import V3Invariant.Positive
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
open UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
open CanonicalContinuum.Width CanonicalContinuum.Stationary CanonicalContinuum.Definition
open UniversalDet.Companion UniversalDet.Search.Code.Small CanonicalContinuum.Obstruction
open UniversalDet.ClubGame
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {κ η θ α β δ μ σ γ ρ ν : UniversalDet.Ord} {ι : Type} {φ : Form (Fin 2)}
local notation "V₁" => extension M G
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Σ₀" => σ.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "w₀" => omegaZ

namespace Across
local notation "Υ" => μ.toZFSet

theorem full (m : ModelsZF M) : Full M M :=
  ⟨m,m,fun _ h => h,fun _ _ _ h _ => h⟩

structure SharedBook (M N J : Z) (μ : UniversalDet.Ord)  : Prop extends Bundle M J μ where
  crossing : ∀ (κ : UniversalDet.Ord), κ.toZFSet ∈ M → κ.toZFSet ∈ N →
    (κ.toZFSet).Nonempty → ∀ H ∈ Thin M μ.toZFSet κ.toZFSet κ.toZFSet,
    Queries (Possible visibleForm) M J (Thin M μ.toZFSet κ.toZFSet κ.toZFSet) μ.toZFSet H → H ∈ N

theorem shared (s : Geology.Ground M V) (n : Geology.Ground N V) :
    ∃ γ μ : UniversalDet.Ord, γ.toZFSet ∈ M ∧ SharedBook M N (rankIn M γ) μ := by
  obtain ⟨m,P,R,G,b,g,rfl⟩ := s
  obtain ⟨κ,δ,t,T,c⟩ := Width.prepare m b g n
  obtain ⟨γ,z,l,_,_,_,v⟩ := c.bound
  have w := m.1.rank_mem z
  have y := Successor.old_ordinal b c.big.card.1
  have a := rankIn_iff.mpr ⟨y,(Ordinal.rank_toZFSet _).trans_lt l⟩
  obtain ⟨α,h⟩ := Collapse.size_exists m w ⟨_,a⟩
  have j := Width.max_mem h.mem y
  obtain ⟨μ,u⟩ := next_exists m.1 j
  have d := u.above m.1 j
  have o := c.big.uncountable.le.trans (le_max_right α _)
  have t₀ : Omega.Big M μ :=
    ⟨u.initial m.1 j,o.trans_lt d,u.regular m.1 j o (history m j)⟩
  refine ⟨γ,μ,z,⟨m,w,t₀,h.cover.adjust (sub ((le_max_left _ _).trans d.le)) (fun _ h => h)⟩,?_⟩
  intro ρ i k e H r q
  apply Width.acquires m b g c.big c.short c.other (full m.1) i k e u.mem
    ((le_max_right _ _).trans d.le) b.order.conditions b.order.order c.point c.name _ _ r q
  · intro p x
    have p' := b.point (g.cond _ x)
    exact rankIn_iff.mpr ⟨m.1.ordered (m.1.ordered b.order.conditions b.order.order)
      (m.1.ordered (m.1.ordered (b.point (g.cond _ c.point)) c.name) p'),v _ x⟩
  intro X x
  obtain ⟨f,t⟩ := in_space.mp (mem_sep.mp x).1
  exact c.reads (full (b.zf g)) ((eval_extension _ _ _).mpr ⟨T,c.name,rfl⟩)
    (b.ground g i) (b.ground g t) f

end Across
end
end V3Main
