import V3Transfer.Point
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

open CanonicalContinuum.Arithmetic

local notation "P₁" => poset M I R Λ I
local notation "S₁" => inclusion P₁

theorem second_small (d : Setting M I R κ) (b : Omega.Big M γ)
    (r : PowerBound M γ) (l : κ < γ) : Short M γ P₁ := by
  have m := d.zfc.1
  have x := d.base.order.conditions
  have y := m.product x d.levels
  have t := Low.short_product m b r x d.levels (longer d.size l.le) (small_ordinal m b.card.1 l)
  exact ((t.power m b.card.1 r y).power m b.card.1 r (m.power _ y)).sub m
    (m.power _ (m.power _ y)) (d.forcing d.toBoard.all.1).order.conditions ⟨_,d.greatest.1⟩
    (fun _ k => (mem_sep.mp k).1)

theorem closed_second (d : Setting M I R κ) (g : Generic M P₁ S₁ G) :
    ShortLists M (extension M G) κ :=
  let o := d.forcing d.toBoard.all.1
  ⟨d.zfc.1,o.zf g,o.ground g,fun _ i _ => d.old_lists i g⟩

theorem second_orders (d : Setting M I R κ) (g : Generic M P₁ S₁ G)
    (q : FirstPoint M η κ) : Preserves M (extension M G) := by
  have m := d.zfc
  have o := d.forcing d.toBoard.all.1
  have v := o.zfc g m.2
  have s := o.ground g
  intro α h
  have b : Inacc M α := by
    rcases h with t | t
    · exact measurable_large m t
    obtain ⟨b,r⟩ := measurable_large v t
    have k := Successor.old_ordinal o b.card.1
    exact ⟨big_down s k b,power_down m v.1 s k b r⟩
  rcases lt_trichotomy α κ with k | k | k
  · exact closed_secure m v (closed_second d g) d.big d.limit k b.1
  · subst α
    exact (h.elim (nonmeasurable_point m m (fun _ i => i) q) (nonmeasurable_point m v s q)).elim
  exact secure_small m o g (second_small d b.1 b.2 k) b.1

end
end V3Transfer
