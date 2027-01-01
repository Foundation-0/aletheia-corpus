import Erdos1183.WorldBlocks
import Erdos1183.CleanChecks

/-! Every ordinary gate can be run as soon as the input history
admits the list observations, with the allotted common seed price. -/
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

namespace Batch
variable {β Ξ Y ι : Type*} [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]

theorem ordinary (v : P.Batch J S L)
    (hlegal : ∀ x, 0 < ν.mass x → (R x).Legal P S)
    (ha : (P.task J S L R).admitted ν)
    (hr : ∀ g, ∀ hg : g ∈ (P.task J S L R).slots, ∀ K, ∀ hist : List (P.Item S L),
       hist.length = moment g.1 →
       ∃ d : (P.plot J S L R ν).atlas.Report (v.fit R) hg K hist β Ξ Y ι,
         d.charge ≤ Levy.seed g.1) :
    ∃ μ, (P.task J S L R).done ν μ := by
  apply (P.plot J S L R ν).atlas.execute (β := β) (Ξ := Ξ) (Y := Y) (ι := ι)
    (δ := Header) (B := Label) (v.fit R) (v.limits R) (v.applied R).light ha
  intro g hg K
  have w : Station P J S L R ν g K := ⟨v,hg,hlegal⟩
  exact ⟨⟨moment g.1,Levy.net g.1,Levy.seed g.1,
    (v.late _ (v.tested.trans_le (v.unpack hg).1)).1.fees,
    fun hist _ => ⟨w.catalog hist⟩,hr g hg K⟩⟩
end Batch
end World
end
end Erdos1183
