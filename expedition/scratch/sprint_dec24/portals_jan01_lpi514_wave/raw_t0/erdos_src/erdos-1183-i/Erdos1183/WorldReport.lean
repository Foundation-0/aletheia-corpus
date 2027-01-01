import Erdos1183.WorldGround
import Erdos1183.WorldDisplay

/-! No symbolic hit, token or copy choices remain.
One sitewise comparison law suffices for every ordinary key. -/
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
namespace Station
variable (v : Station P J S L R ν g K) (a : P.Prior J S L R ν Ξ Y ι)
variable {h : List (P.Item S L)}

theorem report (prior : P.Prior J S L R ν Ξ Y ι) (hg : ∀ i > P.B, P.FeesAt i) (hh : h.length = moment g.1) :
    ∃ d : (P.plot J S L R ν).atlas.Report (v.batch.fit R) v.listed K h Record.View Ξ Y ι,
      d.charge ≤ Levy.seed g.1 := by
  let a := prior
  choose d h₁ h₂ using v.register a h
  refine ⟨⟨a.source,fun x => Record.view (ground h) (R x),a.rate * (ground h).card,
    a.compare _ (ground_subset h),d,fun ξ => v.run (a.circuit ξ) h,h₂,
    fun ξ => v.sound a hg (h₁ ξ),?_,?_⟩,v.rented a hh⟩
  · intro ξ y l z ho hj
    exact ⟨(a.circuit ξ y).trial,fun _ _ => rfl⟩
  intro ξ y f x hx he l z ho hj
  refine v.display (w := ho.place) (hz := hj) (a.realizes ξ y) ?_ hx
  intro j
  exact Record.view_iff.mp he _ (needs ho.member j)
end Station

theorem Batch.pass (v : P.Batch J S L) (hg : ∀ i > P.B, P.FeesAt i)
    (hlegal : ∀ x, 0 < ν.mass x → (R x).Legal P S)
    (ha : (P.task J S L R).admitted ν)
    (a : P.Prior J S L R ν Ξ Y ι) :
    ∃ μ, (P.task J S L R).done ν μ := by
  apply v.ordinary (β := Record.View) (Ξ := Ξ) (Y := Y) (ι := ι) hlegal ha
  intro g hs K h hh
  have w : Station P J S L R ν g K := ⟨v,hs,hlegal⟩
  exact w.report a hg hh
end World
end
end Erdos1183
