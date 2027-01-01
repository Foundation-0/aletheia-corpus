import Erdos1183.WorldCells
import Erdos1183.WorldLetters

/-! Every charged cell supplies an actual slice and a physical
role certificate. Equality only uses the positive incoming support. -/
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
namespace Station
variable (v : Station P J S L R ν g K)
variable {hist : List (P.Item S L)} {c : Cut} {r : Role} {D : Header}

include v in
theorem epoch_read : P.phase.exacted g.1 = exacted J := by
  obtain ⟨ha,hb,_⟩ := v.batch.unpack v.listed
  exact congrArg exacted (v.batch.at_epoch ha hb)

theorem upper (hz : v.live z) : g.2 ≤ group z.val.1.i+1 := by
  rcases (v.basic hz).1.eq_or_lt with he|he
  · rw [he]
    exact (v.batch.unpack v.listed).2.2.trans (Nat.le_succ _)
  exact ((v.basic hz).2 he).2

theorem sectioned (hd : (i,d,(n,c),k,r) ∈ v.classes hist) :
    Slice P S (fun z : P.Item S L => z.val) (v.cell hist (i,d,(n,c),k,r)) i
      (exacted J) n (2^(d+1)) k (group i ⊔ g.2) := by
  obtain ⟨y,hy⟩ := v.witness hd
  refine ⟨⟨y,hy⟩,fun z _ => z.complete,fun _ hz => (v.describe hz).1,
    fun _ hz => (v.describe hz).2.2.1.1,?_,?_,?_,?_⟩
  · intro z hz
    rw [octave_eq,(v.describe hz).2.1]
  · rw [← (v.describe hy).2.2.2.1,← (v.describe hy).2.2.1.1]
    exact v.within (v.active hy)
  · intro x hx z hz
    have he := (v.reading (v.active hx)).trans (v.reading (v.active hz)).symm
    rw [(v.describe hx).2.2.2.1,(v.describe hz).2.2.2.1] at he
    rw [← v.epoch_read]
    exact (Prod.mk.inj he).1
  intro x hx z hz he
  obtain ⟨h₁,_,⟨h₂,h₃⟩,_⟩ := v.describe hx
  obtain ⟨g₁,_,⟨g₂,g₃⟩,_⟩ := v.describe hz
  apply v.identified (v.active hx) (v.active hz) (h₁.trans g₁.symm)
    (h₂.trans g₂.symm) (h₃.trans g₃.symm)
  rw [h₁,h₂]
  exact he

theorem part (hd : (i,d,(n,c),k,r) ∈ v.classes hist) :
    Part v.plan hist (v.cell hist (i,d,(n,c),k,r)) i r := by
  obtain ⟨y,hy⟩ := v.witness hd
  have hi := (v.describe hy).1
  refine ⟨hi ▸ y.good.ipos,fun _ hz => v.active hz,fun _ hz => (v.describe hz).1,?_,
    fun _ hz => (v.describe hz).2.2.2.2,?_,?_⟩
  · intro x hx
    rfl
  · intro z _
    rw [← hi]
    exact (P.plot J S L R ν).signs (v.batch.fit _) y z
  intro l _ _ z _
  rw [← hi]
  exact (P.plot J S L R ν).labels (v.batch.fit _) y z l
end Station
end World
end
end Erdos1183
