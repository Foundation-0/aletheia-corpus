import V3Transfer.Second
import V3Transfer.Parameters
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

open CanonicalContinuum.Geology CanonicalContinuum.Width

structure ChoiceData (B : Z) (ι δ : UniversalDet.Ord) (G : Z)
    (β η κ : UniversalDet.Ord) (H : Z) : Prop where
  stage : StageOne B ι δ G
  large : UnboundedExtendibles B
  infinite : Ω₀ ≤ β
  firstBound : Threshold B β
  nextBound : Threshold (extension B G) β
  bound : Bounds B (CanonicalContinuum.Collapse.conditions B ι.toZFSet δ.toZFSet) (Tag.vertices B β) β η
  least : FirstPoint B η κ
  second : Generic (extension B G)
    (poset (extension B G) (Tag.vertices B β) (Tag.relation B β) κ.toZFSet (Tag.vertices B β))
    (inclusion (poset (extension B G) (Tag.vertices B β) (Tag.relation B β) κ.toZFSet
      (Tag.vertices B β))) H

structure Chosen (B C : Z) : Prop where
  data : ∃ ι δ G β η κ H, ChoiceData B ι δ G β η κ H ∧ C = extension (extension B G) H
  extensionOf : Ground B C
  ch : CH C
  unbounded : UnboundedExtendibles C
  transfer : Transfer B C
  recovered : Class C IsOrdinal B
  identity : CanonicalContinuum.Canonical.Identity B C
  preserves : Preserves B C

namespace ChoiceData
variable (d₀ : ChoiceData B ι δ G β η κ H)
include d₀

theorem middle : FirstPoint A₁ η κ := point_up d₀.stage d₀.least

theorem setting : Setting A₁ I₁ R₁ κ :=
  d₀.stage.first.setting d₀.middle.2.2.1.1 d₀.middle.2.2.1.2 (d₀.bound.1.trans_lt d₀.least.2.1)

theorem closed :
    rankIn C₁ κ = rankIn A₁ κ ∧ ¬ Cutoffs.Measurable A₁ κ ∧ ¬ Cutoffs.Measurable C₁ κ := by
  have m := d₀.setting.zfc
  have s := d₀.setting.forcing d₀.setting.toBoard.all.1
  have v := s.zfc d₀.second m.2
  exact ⟨closed_ranks m (closed_second d₀.setting d₀.second) d₀.setting.big d₀.setting.limit,
    nonmeasurable_point m m (fun _ i => i) d₀.middle,
    nonmeasurable_point m v (s.ground d₀.second) d₀.middle⟩

theorem chosen : Chosen B C₁ := by
  have u := d₀.stage
  have a := u.first.shared
  have t := d₀.setting
  have o := t.forcing t.toBoard.all.1
  have l := High.unbounded u.first.base u.generic d₀.large
  have h := d₀.bound.1.trans_lt d₀.least.2.1
  have b := first_ground u
  have g : Ground A₁ C₁ := ⟨a.model,_,_,_,o,d₀.second,rfl⟩
  have m := g.zfc.1
  have old := o.old (dc_zfc a.model) t.countably_closed d₀.second (eval_extension _ _)
  obtain ⟨f,r,q,_,_⟩ := u.first.combined t.big t.limit h d₀.second
  have y : Def C₁ IsOrdinal β.toZFSet := parameter (g.sub d₀.nextBound.1) (isOrdinal_toZFSet _)
  have e : Def C₁ IsOrdinal (space A₁ β.toZFSet) := r ▸ y.power m
  have z := threshold_class m (fun _ k => k) (class_self C₁ _) g old d₀.nextBound e
  have p := oldPower t d₀.second z (parameter (g.sub t.levels) (isOrdinal_toZFSet _)) y f.shared.ground q
  have w := threshold_class m g.sub z b a.plays d₀.firstBound p
  have id := CanonicalContinuum.Canonical.identity_of_agreement
    (CanonicalContinuum.Canonical.trans (CanonicalContinuum.Canonical.first u d₀.large)
      (CanonicalContinuum.Canonical.closed a.model a.count l o t.greatest t.countably_closed d₀.second))
  exact ⟨⟨_,_,_,_,_,_,_,d₀,rfl⟩,Composition.nested b g,u.ch_second t.big t.limit h d₀.second,
    High.unbounded o d₀.second l,f,w,id,
    preserves_trans (first_orders u) (second_orders t d₀.second d₀.middle)⟩

end ChoiceData

theorem companion (m : ModelsZFC B) (n : (B : Set Z).Countable) (l : UnboundedExtendibles B) :
    ∃ C, Chosen B C := by
  obtain ⟨ι,δ,G,u⟩ := choose_first m n
  obtain ⟨β,i,q,p⟩ := CanonicalContinuum.Canonical.common_threshold u l
  obtain ⟨η,κ,a,k⟩ := point_exists u l q.1
  obtain ⟨b,r⟩ := (point_up u k).2.2.1
  have d := u.first.setting b r (a.1.trans_lt k.2.1)
  obtain ⟨H,g,_⟩ := (d.forcing d.toBoard.all.1).through u.first.shared.count d.greatest.1
  have w : ChoiceData B ι δ G β η κ H := ⟨u,l,i,q,p,a,k,g⟩
  exact ⟨_,w.chosen⟩

namespace Chosen
variable (d₀ : Chosen B C)
include d₀

theorem shared : Shared B C := d₀.transfer.shared
theorem zfc : ModelsZFC C := d₀.shared.model
theorem count : (C : Set Z).Countable := d₀.shared.count

theorem parameter_hod (a : x ∈ B) : Parameters.hereditary C {x} = Parameters.hereditary B {x} :=
  (fixed_parameter d₀.transfer d₀.recovered a).1

theorem measurable : Cutoffs.Measurable B κ ↔ Cutoffs.Measurable C κ :=
  ⟨fun h => (d₀.preserves _ (.inl h)).measurable.mp h,
   fun h => (d₀.preserves _ (.inr h)).measurable.mpr h⟩

end Chosen

end
end V3Transfer
