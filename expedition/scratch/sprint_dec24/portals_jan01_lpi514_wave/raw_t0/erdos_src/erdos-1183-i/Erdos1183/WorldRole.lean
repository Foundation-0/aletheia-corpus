import Erdos1183.WorldSection

/-! Exactly the five roles of the scheduled gate, with a common
order for every band. -/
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

theorem role_fresh {κ : ℕ → ℕ → Type*} {H : Hits n} {a : Form n κ}
    (he : H.role a = .fresh) : group a.i ≤ a.h := by
  have h : a.actual := by unfold Hits.role at he;split_ifs at he <;> first | assumption | contradiction
  exact h.elim (fun hi => (a.reached hi).1) (fun hi => hi.ge)

theorem role_short {κ : ℕ → ℕ → Type*} {H : Hits n} {a : Form n κ}
    (he : H.role a = .shortage) : a.h ≤ group a.i := by
  have h : ¬a.actual := by unfold Hits.role at he;split_ifs at he <;> first | assumption | contradiction
  have hx : a.i = a.t := le_antisymm a.lower (le_of_not_gt (fun ht => h (Or.inl ht)))
  rw [hx]
  exact a.slot

namespace Station
variable (v : Station P J S L R ν g K)
variable {hist : List (P.Item S L)} {c : Cut} {r : Role} {D : Header}

theorem tests (hd : (i,d,(n,c),k,r) ∈ v.classes hist) :
    Thresholds P.book (back i) (exacted J) i (border i) (pad i) (moment g.1) (burst i) := by
  obtain ⟨z,hz⟩ := v.witness hd
  have hx := (v.describe hz).1
  obtain ⟨ha,hb,_⟩ := v.batch.unpack v.listed
  have h₁ := v.batch.opened _ z.member
  have h₂ := v.batch.live _ z.member
  rw [hx] at h₂
  have h₃ := v.batch.short
  exact (v.sectioned hd).prepared.thresholds _ _ (by omega) ha (by omega)

theorem spare (hd : (i,d,(n,c),k,r) ∈ v.classes hist) :
    Bits (extension (group i)).period (burst i) ∧ g.2 ≤ group i+1 := by
  obtain ⟨z,hz⟩ := v.witness hd
  rw [← (v.describe hz).1]
  exact ⟨(v.batch.late _ z.good.active).2.1,v.upper (v.active hz)⟩

theorem shared (hd : (i,d,(n,c),k,.fresh) ∈ v.classes hist) :
    Erdos1183.Row.Fixed (v.cell hist (i,d,(n,c),k,.fresh))
      (fun z => (channels (group i)).symbol (P.fast + z.val.1.point k)) := by
  intro x hx y hy
  have h₁ := v.describe hx
  have h₂ := v.describe hy
  have he := (v.reading (v.active hx)).trans (v.reading (v.active hy)).symm
  rw [h₁.2.2.2.1,h₂.2.2.2.1] at he
  have hg : group i ≤ g.2 := by
    rw [← h₁.1]
    exact role_fresh h₁.2.2.2.2
  exact symbols hg ((P.phase.positive ((group_pos i).trans_le hg)).mp he).2

theorem short_prefix (hd : (i,d,(n,c),k,.shortage) ∈ v.classes hist) :
    g.2 ≤ group i := by
  obtain ⟨z,hz⟩ := v.witness hd
  rw [← (v.describe hz).1]
  exact role_short (v.describe hz).2.2.2.2

theorem current_prefix (hd : (i,d,(n,c),k,.current) ∈ v.classes hist) :
    group i ≤ g.2 := by
  obtain ⟨z,hz⟩ := v.witness hd
  rw [← (v.describe hz).1]
  exact ((v.basic (v.active hz)).2 (Hits.paid_current (v.describe hz).2.2.2.2).1).1
end Station
end World
end
end Erdos1183
