import Erdos1183.WorldConnections
import Erdos1183.WorldExtract

/-! Physical layout and the retained masks give all wiring conditions,
including disjoint residual events at distinct origin signs. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {α : Type*} {R : α → Record} {g : Near.Schedule.Slot}
  {z q : P.Item S L}
variable [Fintype α] {ν : Law α} {K : P.KeysAt S g.1 g.2}
variable {ι Y : Type*} [Fintype ι] [DecidableEq ι]
namespace Station
variable (v : Station P J S L R ν g K)
variable {h l₀ m₀ : List (P.Item S L)} {c : Circuit P S L J ι}
variable {w : Fin n} {hz : v.live z}

theorem slow_main {x y : ℕ} (h : P.baseName x = P.baseName y) (i : ℕ) :
    P.phase.main i x = P.phase.main i y :=
  P.phase.main_eq.mpr (Layout.plus_V (Layout.w_plus h _ _))

theorem common {x y : S} (hu : P.Spans L J u) (ht : P.Spans L J t) {b : ι}
    (ha : b ∈ c.residual u (P.phase.key S u 0 x))
    (hb : b ∈ c.residual t (P.phase.key S t 0 y)) : P.baseName x.val = P.baseName y.val :=
  c.trackMask u hu x y y.property b ha (c.keptMask _ ht y hb)

theorem wired {p : Bank ι} {r : (ι → Bool) → Record} (hc : c.Realizes r p) :
    (v.lane c w hz).Wired ((P.task J S L R).raw.whole p g n) (epoch P.B) := by
  refine ⟨rfl,v.initial_reads,fun _ _ _ => rfl,v.unsigned,?_,fun _ _ => v.pin_injective,
    fun _ _ hu _ _ ht => v.separate hu ht,fun _ _ => v.earlier,
    fun _ _ => v.different,?_,?_,fun u l _ => Full.double_at (z.good.path.double u l),?_,?_,?_,?_⟩
  · intro j
    exact hc.fair _ z.member _ (z.good.covers j)
  · intro u h₁ h₂ k j h
    exact c.raw _ z.member _ (z.good.covers j) _ (v.reach hz h₁ h₂) k (Full.seed_mem.mp h)
  · intro u h₁ h₂ k t m ht q
    exact v.noPin ht (v.reach hz h₁ h₂) q k
  · intro u t l _ ht _ _ j k he
    exact z.good.path.refinement ht le_rfl he
  · intro u l _ _ j k he
    exact congrArg Sum.inl (c.same _ z.member _ (z.good.covers j) _ (z.good.covers k)
      (P.phase.plus _ (Phase.key_eq.mp he)))
  · intro u t hu h₁ ht h₂ j k hne
    apply disjoint_left.mpr
    intro b hb hb'
    obtain ⟨a,ha,rfl⟩ := Full.seed_extract hb
    have h₃ := v.reach hz (z.scale.epoch.trans hu) h₁
    have h₄ := v.reach hz (z.scale.epoch.trans ht) h₂
    have he := common (c := c) (x := z.good.path.site j) (y := z.good.path.site k)
      h₃ h₄ ha (Full.seed_mem.mp hb')
    exact hne (congrArg Sum.inl (c.same _ z.member _ (z.good.covers j) _ (z.good.covers k)
      (Layout.w_plus he _ _)))
  intro u l _ hu k
  exact v.pin_rate hc hu k

end Station
end World
end
end Erdos1183
