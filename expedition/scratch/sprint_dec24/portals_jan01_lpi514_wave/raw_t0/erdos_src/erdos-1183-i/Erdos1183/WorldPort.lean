import Erdos1183.WorldCircuit

/-! An occurrence can use just the current round or earlier tested
columns after its origin. The distinction is uniform in all positions. -/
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

abbrev ports (P : World) (J : ℕ) (S L : Finset ℕ) (R : α → Record) :=
  (P.task J S L R).table

include v in
theorem time : J ≤ g.1 ∧ g.1 < nextEpoch J := by
  have hp := v.batch.unpack v.listed
  exact ⟨hp.1,hp.2.1⟩

theorem reach (hz : v.live z) (hb : (v.plan.form z hz).J ≤ u) (ht : u ≤ g.1) :
    P.Spans L J u :=
  ⟨ht.trans_lt v.time.2,_,z.member,hb⟩

theorem visible (hz : v.live z) (hu : (v.plan.form z hz).listed u l) :
    (u,l) ∈ ports P J S L R ↔ J ≤ u := by
  change (u,l) ∈ (P.task J S L R).slots.toFinset ↔ _
  rw [List.mem_toFinset,Round.slots,mem_program]
  exact ⟨And.left,fun h => ⟨h,(hu.2.1.trans_lt v.time.2).trans_eq (finish_at J).symm,hu.2.2.1⟩⟩

theorem imported (hz : v.live z) (hu : (v.plan.form z hz).listed u l)
    (ho : (u,l) ∉ ports P J S L R) : P.Carries L J u l :=
  ⟨v.reach hz hu.1 hu.2.1,lt_of_not_ge (mt (v.visible hz hu).mpr ho),hu.2.2.1⟩

theorem rate (hz : v.live z) (hu : (v.plan.form z hz).listed u l)
    (ho : (u,l) ∈ ports P J S L R) :
    ((P.task J S L R).raw.rate (u,l)).1 = gate (epoch P.B u) u (budget u) l := by
  have hl := (v.visible hz hu).mp ho
  have hs := (P.ready u (v.batch.tested.trans_le hl)).scale J hl (2^u)
    (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_mul_of_pos_left _ (by decide))
  rw [v.batch.at_epoch hl (hu.2.1.trans_lt v.time.2)]
  exact drawRate_eq (R := (P.task J S L R).rates) hs.large hl hs.pos.le hs.slow

end Station
end World
end
end Erdos1183
