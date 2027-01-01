import Erdos1183.WorldBill
import Erdos1183.WorldView

/-! A comparison for the prior in one assignment region. Observations
are deterministic site lists. The billed slow names must be distinct. -/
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
variable {Ξ Y ι : Type*} [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]

structure Prior (P : World) (J : ℕ) (S L : Finset ℕ) (R : α → Record) (ν : Law α)
    (Ξ Y ι : Type*) [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι] where
  source : Source α Ξ Y ι
  circuit : Ξ → Y → Circuit P S L J ι
  realizes : ∀ ξ y, (circuit ξ y).Realizes (fun f => R (source.decode ξ y f)) (source.bank ξ y)
  rate : ℝ
  nn : 0 ≤ rate
  light : rate * (4*2^nextEpoch J) ≤ 1
  compare : ∀ T ⊆ S, Dominates ν source.law Set.univ (fun x => Record.view T (R x))
    (Real.exp (rate * T.card))
  reserve : ∀ ξ, ∀ t < nextEpoch J, ∀ O : ℕ → ℕ, (∀ x, 2 ≤ O x) →
    ∀ I ⊆ S, Set.InjOn P.baseName ↑I → (∀ x ∈ I, O x ∈ L) →
    ∃ a : Register ℕ Y, Allocation (circuit ξ) (source.bank ξ) t O a ∧
      Selected (source.old ξ) I a.fees.times a.hit a.mass

namespace Station
variable (v : Station P J S L R ν g K) (a : P.Prior J S L R ν Ξ Y ι)
variable {h l₀ : List (P.Item S L)}

theorem register (h : List (P.Item S L)) (ξ : Ξ) :
    ∃ d : Register ℕ Y, Allocation (a.circuit ξ) (a.source.bank ξ) g.1 (v.origin h) d ∧
      Selected (a.source.old ξ) (priorScope v.plan.sites h) d.fees.times d.hit d.mass :=
  a.reserve ξ _ v.time.2 _ (v.grown h) _ (fun _ hx => (v.owner hx).2.1) (v.distinct h)
    (fun _ hx => (v.owner hx).2.2)

theorem sound (hg : ∀ i > P.B, P.FeesAt i) {d : Register ℕ Y} {ξ : Ξ}
    (hd : Allocation (a.circuit ξ) (a.source.bank ξ) g.1 (v.origin h) d) :
    (v.run (a.circuit ξ) h).Sound
      (fun y => (P.task J S L R).raw.whole (a.source.bank ξ y) g h.length) d := by
  constructor
  · intro y l j ho hj
    rw [hd.starts]
    exact v.wired (a.realizes ξ y)
  · intro y l j ho hj b e he
    exact (a.circuit ξ y).match_sign j.member (j.good.covers b) (j.good.covers e) (Sum.inl.inj he)
  · intro y l j ho hj m k hk
    exact v.pair _ y ho hk
  intro y l j ho hj hf ha
  exact v.charged hd hg y ho hf ha

end Station
end World
end
end Erdos1183
