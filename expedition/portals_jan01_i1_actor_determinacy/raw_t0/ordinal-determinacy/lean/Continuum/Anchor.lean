import Continuum.GroundIntersection
namespace CanonicalContinuum.Geology
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Definition
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q W N L U F H D E S J : Z}
variable {α β κ ι δ : UniversalDet.Ord} {T : Z → Prop}
open CanonicalContinuum.Collapse
local notation "A₁" => extension B G
local notation "C₁" => extension A₁ H

/-- The direction of the intermediate-model result required here. -/
def Downward (V : Z) :=
  ∀ W A, Ground W V → Ground A V → W ⊆ A → Ground W A

structure Inputs (V : Z) : Prop where
  uniform : Uniform V
  minimum : ∃ M, Minimum M V
  downward : Downward V

theorem contained (a : Ground A V) (m : Minimum M A)
    (v : Inputs V) (w : Ground W V) : M ⊆ W := by
  obtain ⟨D,d⟩ := v.minimum
  have k := m.2 _ (v.downward _ _ d.1 a (d.2 _ a))
  exact fun _ i => d.2 _ w (k i)

theorem first_ground (a : StageOne B ι δ G) : Ground B A₁ :=
  ⟨a.ground,_,_,_,a.first.base,a.generic,rfl⟩

theorem second_ground (u : Pairing B ι δ G β κ H) : Ground A₁ C₁ :=
  ⟨u.first.shared.model,_,_,_,u.base,u.second,rfl⟩

structure Anchor (M B A : Z) (β : UniversalDet.Ord) : Prop where
  least : Minimum M A
  infinite : Ordinal.omega0 ≤ β
  forA : GeneratesFrom M A β
  forB : GeneratesFrom M B β

theorem anchor (b : Ground B A) (v : Inputs A) : ∃ M β, Anchor M B A β := by
  obtain ⟨M,m⟩ := v.minimum
  have h := v.downward _ _ m.1 b (m.2 _ b)
  obtain ⟨β,s,i,j⟩ := common_code m.1 h
  exact ⟨M,β,m,s,i,j⟩

namespace Anchor
variable (a : Anchor M B A β)
include a
theorem bound (b : Ground B A) : β.toZFSet ∈ B := a.least.2 _ b a.forB.1

theorem middle (h : Ground A C) (v : Inputs C)
    (e : space C β.toZFSet = space A β.toZFSet) :
    Class C ZFSet.IsOrdinal A := by
  have i := a.least.1.sub a.forA.1
  have r : Def C ZFSet.IsOrdinal β.toZFSet := parameter (h.sub i) (isOrdinal_toZFSet _)
  exact recovered (fun _ t => t) (class_self C _) v.uniform h (fun _ w => contained h a.least v w)
    a.forA i (e ▸ r.power h.zfc.1)

theorem earlier (b : Ground B A) (h : Ground A C) (v : Uniform A)
    (f : Class C ZFSet.IsOrdinal A) (p : Def C ZFSet.IsOrdinal (space B β.toZFSet)) :
    Class C ZFSet.IsOrdinal B :=
  recovered h.sub f v b a.least.2 a.forB (a.bound b) p
end Anchor

theorem define_pair (u : Pairing B ι δ G β κ H) (a : Anchor M B A₁ β)
    (w : Uniform A₁) (v : Inputs C₁) :
    Class C₁ ZFSet.IsOrdinal A₁ ∧ OD C₁ (space B β.toZFSet) ∧ Class C₁ ZFSet.IsOrdinal B := by
  have b := first_ground u.toStageOne
  have h := second_ground u
  have f := a.middle h v u.unchanged
  have d := u.transfer.shared
  have l := oldPower u.setting u.second f
    (parameter (h.sub u.regular.card.1) (isOrdinal_toZFSet _))
    (parameter (d.ground (a.bound b)) (isOrdinal_toZFSet _)) d.ground u.recovered
  exact ⟨f,od_iff.mpr l,a.earlier b h w f l⟩
end
end CanonicalContinuum.Geology
