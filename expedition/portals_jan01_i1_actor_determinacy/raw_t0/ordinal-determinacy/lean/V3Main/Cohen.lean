import V3Main.Count
import Continuum.Reduction
import Continuum.Unbounded
import V3Transfer.Secure
import Continuum.Names
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}
open UniversalDet.Search.Code.Small CanonicalContinuum.Long
variable {L E U V q₀ : Z}
local notation "w₀" => omegaZ

open Tracks

open CanonicalContinuum.Gap CanonicalContinuum.Coding UniversalDet.Foundations.Levy
namespace Bits
local notation "Δ" => δ.toZFSet
local notation "Ε" => ε.toZFSet

open CanonicalContinuum.Binary CanonicalContinuum.ChainCondition
open UniversalDet.Search.Code.Collapse
variable {Q T Y₁ : Z}
local notation "P₀" => Binary.conditions M w₀ Ε
local notation "R₀" => reverse P₀
local notation "V₁" => extension M G

theorem next_inacc (m : ModelsZF M) (n : Next M α β)
    (b : Omega.Big M κ) (s : PowerBound M κ) (l : α < κ) : β < κ := by
  obtain ⟨ρ,k,F,f,g,h⟩ := s _ l
  by_contra! a
  have z := n.small _ (k.trans_le a)
  have i := low m b.card.1 l
  exact Arithmetic.cantor m i (z.chain ⟨_,f,isFunc_unique g,h⟩ m i (low m b.card.1 k) (m.power _ i))

theorem short (m : ModelsZF M) (n : Next M Ω₀ δ) (t : Next M δ ε) (p : P ∈ M)
    (ne : P.Nonempty) (x : Lists M Ε P) (b : Omega.Big M κ) (s : PowerBound M κ) :
    Short M κ P := by
  obtain ⟨f,h,u,c⟩ := x
  exact ⟨ε,next_inacc m t b s (next_inacc m n b s b.uncountable),Columns.total m t.mem p ne h u c⟩

theorem cardinals (m : ModelsZFC M) (w : Control M P R δ) (n : Next M Ω₀ δ)
    (g : Generic M P R G) (κ : UniversalDet.Ord) :
    CardinalIn M κ ↔ CardinalIn V₁ κ := by
  have z := w.base.zf g
  have old := w.base.ground g
  have ground : Geology.Ground M V₁ := ⟨m,P,R,G,w.base,g,rfl⟩
  constructor
  · intro v
    refine ⟨old v.1,?_⟩
    rintro α l ⟨F,f,u,c⟩
    have collapse : Lists V₁ α.toZFSet κ.toZFSet := ⟨F,f,isFunc_unique u,c⟩
    by_cases h : α < Ω₀
    · by_cases b : Ω₀ ≤ κ
      · exact (collapse.adjust (fun _ e => e) (sub b)).contra z (Branches.omega_card z) h
      obtain ⟨j,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge b)
      obtain ⟨i,rfl⟩ := Ordinal.lt_omega0.mp h
      have y : F ∈ M := by
        have h := Referee.fixed_of (n := i) m.1 (natZ_mem m.1 j) u
        exact m.1.trans _ (Referee.fixed_mem m.1 (natZ_mem m.1 j) (natZ_mem m.1 i)) h
      exact v.2 _ l ⟨_,y,u,c⟩
    have d := low m.1 v.1 l
    obtain ⟨β,q⟩ := next_exists m.1 d
    have b : β ≤ κ := le_of_not_gt (fun k => (q.small _ k).contra m.1 v l)
    have a : δ ≤ β := by
      by_contra! a
      exact q.large ((n.small _ a).adjust (sub (le_of_not_gt h)) (fun _ e => e))
    exact (w.next a (level m d (le_of_not_gt h) q) g d q).large
      (collapse.adjust (fun _ e => e) (sub b))
  · exact fun ⟨k,d⟩ => ⟨ground.ordinal k,fun a l ⟨F,f,u⟩ => d a l ⟨F,old f,u⟩⟩

theorem continuum (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (n : Next M Ω₀ δ)
    (t : Next M δ ε) (g : Generic M P₀ R₀ G) (h : CH M) :
    Next V₁ Ω₀ δ ∧ Next V₁ δ ε ∧ EqualSize V₁ Ε (space V₁ w₀) := by
  have w := control m cnt n t
  have c := w.base.zfc g m.2
  have z := c.1
  have v := w.base.ground g
  have i := n.above m.1 m.1.omega_mem
  have b := t.above m.1 n.mem
  have l := i.trans b
  have k := (level m n.mem i.le t)
  have s := w.next b.le k g n.mem t
  have p := w.base.order.conditions
  have r := z.power _ z.omega_mem
  have y := count_names m w n g
  have f := name_bound m n t h p (force_bound m t.mem l.le)
  have q := sequences_in m.1 (sequences_in m.1 (m.1.adjoin p p))
  have top := (Gap.enlarge f (fun _ x => v x)).chain y z s.mem (v q) r
  obtain ⟨F,hF,u,a⟩ := large (context m t.mem l) g
  have rev := Collapse.reverse_list z s.mem r hF u a
  have j := w.next le_rfl (level m m.1.omega_mem le_rfl n) g m.1.omega_mem n
  refine ⟨j,s,Arithmetic.equal_size z (Coding.history c s.mem) ⟨s.mem,top,?_⟩ r
    ⟨_,Coding.empty_space z _⟩⟩
  intro α d o
  exact (o.chain rev z (low z s.mem d) r s.mem).contra z (s.initial z j.mem) d

structure Cohen (M : Z) (δ ε : UniversalDet.Ord) (G : Z) : Prop where
  model : ModelsZFC M
  count : (M : Set Z).Countable
  first : Next M Ω₀ δ
  second : Next M δ ε
  generic : Generic M (Binary.conditions M w₀ ε.toZFSet)
    (reverse (Binary.conditions M w₀ ε.toZFSet)) G

namespace Cohen
variable (w : Cohen M δ ε G)
include w

theorem ctl : Control M P₀ R₀ δ := control w.model w.count w.first w.second
theorem ground : Geology.Ground M V₁ := ⟨w.model,_,_,_,w.ctl.base,w.generic,rfl⟩
theorem two (h : CH M) : Canonical.ContinuumTwo V₁ :=
  ⟨δ,ε,continuum w.model w.count w.first w.second w.generic h⟩
theorem large_cardinals (u : UnboundedExtendibles M) : UnboundedExtendibles V₁ :=
  High.unbounded w.ctl.base w.generic u
theorem preserves : V3Transfer.Preserves M V₁ := by
  have l := (w.first.above w.model.1 w.model.1.omega_mem).trans (w.second.above w.model.1 w.first.mem)
  exact V3Transfer.small_preserves w.model w.ctl.base w.generic (fun _ b p =>
    short w.model.1 w.first w.second w.ctl.base.order.conditions
      ⟨_,(top (context w.model w.second.mem l)).1⟩ (force_bound w.model w.second.mem l.le) b p)

end Cohen

theorem obtain_cohen (m : ModelsZFC M) (cnt : (M : Set Z).Countable) :
    ∃ δ ε G, Cohen M δ ε G := by
  obtain ⟨δ,n⟩ := next_exists m.1 m.1.omega_mem
  obtain ⟨ε,t⟩ := next_exists m.1 n.mem
  have l := (n.above m.1 m.1.omega_mem).trans (t.above m.1 n.mem)
  have y := context m t.mem l
  obtain ⟨G,g,_⟩ := (base y).through cnt (top y).1
  exact ⟨δ,ε,G,m,cnt,n,t,g⟩

end Bits
end
end V3Main
