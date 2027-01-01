import V3Main.Finite
import V3Transfer.Five
import Continuum.ArbitraryTop
import V3Invariant.Escape
import V3Transfer.Many
import Continuum.Relative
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

open UniversalDet.Measure UniversalDet.TA UniversalDet.Foundations
open UniversalDet.MitchellChoice.Descent UniversalDet.Search.Code.Foundation
open UniversalDet.Foundations.Berkeley UniversalDet.Expanded
open V3Invariant
variable {W₁ W₂ S₁ : Z}
local notation "Λ" => κ.toZFSet
local notation "J₀" => V3Invariant.J B
namespace Trace

open CanonicalContinuum.Referee
variable {π : Z → Prop} {σ : Type}

open V3Transfer
open UniversalDet.Search.Code.Collapse
variable {T₁ : Z}
local notation "P₀" => Binary.conditions W w₀ ε.toZFSet
local notation "R₀" => reverse P₀
local notation "V₁" => extension W H

theorem transferred (j : Integration.Joint Ω D K W) (w : Bits.Cohen W δ ε H) :
    Weak.Universal (V3Invariant.J V₁) := by
  have t := j.ta
  rw [j.identity] at t
  exact V3Invariant.ta j.zfc j.countable (unbounded_supercompacts j.zfc.1 j.exteriorLarge) t w.ground

/-- Use one forcing decision with the actual condition, not a fresh
    choice of generic for each measure in the family. -/
theorem same_family (j : Integration.Joint Ω D K W) (a₀ : Actual D W G)
    (w : Bits.Cohen W δ ε H) (h : Cutoffs.Measurable W κ) (u : OrdNormal W Λ U)
    (r : AtRank W Λ U a) :
    ∃ X, U ∈ X ∧ NormalFamily W Λ X ∧ Lists W X (TA.powers W Λ) ∧
      Expanded.Named.Defines D W X ∧
      ∀ V ∈ X, V ∩ TA.powers D Λ = U ∩ TA.powers D Λ ∧ AtRank W Λ V a ∧
        plus V₁ Λ V ∩ TA.powers (V3Invariant.J V₁) Λ =
        plus V₁ Λ U ∩ TA.powers (V3Invariant.J V₁) Λ := by
  have b := w.preserves _ (.inl h)
  have c := b.ground
  have k := c.card.1
  have ord := isOrdinal_toZFSet κ
  have m := j.zfc
  obtain ⟨z,rw,oz,atZ⟩ := Descent.existence m k ord u
  obtain rfl := Descent.unique m.1 k u atZ r
  have ords (y : Z) (v : y ∈ W) (o : y.IsOrdinal) : y ∈ D :=
    o.toZFSet_rank_eq ▸ a₀.ords _ (o.toZFSet_rank_eq.symm ▸ v)
  have i := a₀.ords _ k
  have q := (traceMeasure j k u.toIsMeasure).internal
  have q₁ := j.zf.power _ i
  obtain ⟨f,n⟩ := Descent.named j.zf m.1 a₀.sub i q₁ q (ords _ rw oz)
  have d := (def_named a₀.sub).mpr (Expanded.Named.defined m.1 f n)
  have point := fun {x} => Descent.member (U := x) (A := TA.powers D Λ)
    (T := U ∩ TA.powers D Λ) m.1 k rw
  have v := b.corr.up u
  have l := w.large_cardinals j.exteriorLarge
  have cnt := extension_countable w.count H
  have k' := b.corr.sub k
  obtain ⟨tr,al⟩ := view w.ground.zfc cnt l (transferred j w) k' v
  have t := predicate w.ground.zfc.1 k' ord (b.corr.sub rw) oz al tr
  have val := (statement_iff (V := U) (A := TA.powers (V3Invariant.J V₁) Λ)
    (T := plus V₁ Λ U ∩ TA.powers (V3Invariant.J V₁) Λ) w.ground.zfc.1 k' (b.corr.sub rw)).mpr
    ⟨v,rfl,b.corr.rank_up u r⟩
  obtain ⟨_,p,rp⟩ := same_poset m.1 j.zf (a₀.ords _ w.second.mem) w.second.mem
  obtain ⟨X,x,s,e,o⟩ := pull m w.ctl.base w.generic ords p rp j.zf d
    (point.mpr ⟨u,rfl,r⟩) t val
  have normal : NormalFamily W Λ X := ⟨s.1,fun _ y => (point.mp (e y)).1⟩
  refine ⟨X,x,normal,abundance j a₀ c normal ⟨_,x⟩ s,(def_named a₀.sub).mp s,?_⟩
  intro V y
  have old := point.mp (e y)
  exact ⟨old.2.1,old.2.2,((statement_iff w.ground.zfc.1 k' (b.corr.sub rw)).mp (o V y)).2.1⟩

theorem many (j : Integration.Joint Ω D K W) (a₀ : Actual D W G) (w : Bits.Cohen W δ ε H) :
    V3Transfer.Many (V3Invariant.J V₁) V₁ := by
  intro κ h
  have s := w.preserves κ (.inr h)
  have l := w.large_cardinals j.exteriorLarge
  have c := extension_countable w.count H
  have m := w.ground.zfc
  have d := V3Invariant.canonical m c (unbounded_supercompacts m.1 l)
  have k := s.target.card.1
  refine many_from_old s d.zf (Berkeley.sub _) (d.ordinals _ k (isOrdinal_toZFSet _))
    (fun _ u => (inner m c l k (s.corr.up u)).toIsMeasure.internal) ?_
  intro U u a p
  obtain ⟨X,_,t,z,_,b⟩ := same_family j a₀ w (s.measurable.mpr h) u p
  exact ⟨X,t,z,fun x q => (b x q).2⟩

def LargeFamily (M I X : Z) :=
  NormalFamily M I X ∧ ∃ F ∈ M, IsFunc (TA.powers M I) X F ∧ Bounds.Injects (TA.powers M I) X F

theorem big_family (m : ModelsZFC M) (k : I ∈ M) (x : NormalFamily M I X)
    (l : Lists M X (TA.powers M I)) : LargeFamily M I X :=
  ⟨x,V3Transfer.inject m x.1 (m.1.power _ k) l⟩

def UniqueLift (M I U V : Z) :=
  OrdNormal M I V ∧ U ⊆ V ∧ ∀ V', OrdNormal M I V' → U ⊆ V' → V' = V

theorem unique_lift (s : Transport W B I) (u : OrdNormal W I U) :
    UniqueLift B I U (plus B I U) :=
  ⟨s.up u,V3Transfer.inside s.sub u,fun _ v => s.unique_extension u v⟩

def Simultaneous (D W J B C I : Z) :=
  (∀ V, OrdNormal B I V → ∃ U, OrdNormal W I U ∧ V = plus B I U) ∧
  (∀ V, OrdNormal C I V → ∃ U, OrdNormal W I U ∧ V = plus C I (plus B I U)) ∧
  ∀ U, OrdNormal W I U → ∀ a, AtRank W I U a →
    ∃ X, U ∈ X ∧ Expanded.Named.Defines D W X ∧ LargeFamily W I X ∧
      LargeFamily B I (lifted W B I X) ∧ LargeFamily C I (lifted B C I (lifted W B I X)) ∧
      ∀ V ∈ X, V ∩ TA.powers D I = U ∩ TA.powers D I ∧ AtRank W I V a ∧
        UniqueLift B I V (plus B I V) ∧ UniqueLift C I (plus B I V) (plus C I (plus B I V)) ∧
        AtRank B I (plus B I V) a ∧ AtRank C I (plus C I (plus B I V)) a ∧
        plus B I V ∩ TA.powers J I = plus B I U ∩ TA.powers J I ∧
        plus C I (plus B I V) ∩ TA.powers J I = plus B I U ∩ TA.powers J I

theorem simultaneous (j : Integration.Joint Ω D K W) (a₀ : Actual D W G)
    (w : Bits.Cohen W δ ε H) (t : Chosen V₁ C) (h : Cutoffs.Measurable W κ) :
    Simultaneous D W (V3Invariant.J V₁) V₁ C Λ := by
  have s := w.preserves κ (.inl h)
  have q := t.preserves κ (.inl (s.measurable.mp h))
  refine ⟨fun V v => ?_,fun V v => ?_,?_⟩
  · obtain ⟨U,u,e⟩ := s.corr.onto v
    exact ⟨U,u,e.symm⟩
  · obtain ⟨Y,y,d⟩ := q.corr.onto v
    obtain ⟨U,u,e⟩ := s.corr.onto y
    exact ⟨U,u,by rw [e,d]⟩
  intro U u a r
  obtain ⟨X,x,n,b,d,p⟩ := same_family j a₀ w h u r
  have n₁ := s.corr.family n
  have l := keep_large s n b
  have m := keep_large q n₁ l
  refine ⟨X,x,d,big_family j.zfc s.ground.card.1 n b,
    big_family s.corr.tgt s.target.card.1 n₁ l,
    big_family q.corr.tgt q.target.card.1 (q.corr.family n₁) m,?_⟩
  intro V y
  obtain ⟨e,k,g⟩ := p V y
  have v := n.2 _ y
  have i := s.corr.up v
  have a' := s.corr.rank_up v k
  refine ⟨e,k,unique_lift s.corr v,unique_lift q.corr i,a',q.corr.rank_up i a',g,?_⟩
  exact (q.corr.trace i (fun _ z => mem_powers.mpr
    ⟨Berkeley.sub _ (mem_powers.mp z).1,(mem_powers.mp z).2⟩)).trans g

end Trace
end
end V3Main
