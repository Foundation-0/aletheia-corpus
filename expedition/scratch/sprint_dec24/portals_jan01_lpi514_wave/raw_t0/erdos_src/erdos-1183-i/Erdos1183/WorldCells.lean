import Erdos1183.WorldStation
import Erdos1183.WorldHeader

/-! The physical partition is fixed by the requested letter and
the list prefix. Empty classes are never charged any fees. -/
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

def header (hist : List (P.Item S L)) (z : P.Item S L) : Header :=
  (z.val.1.i,P.octave z.val.1,Ticket.tag z.val,v.pivot z,
    if h : v.live z then (v.plan.hits hist z h).role (v.plan.form z h) else .fresh)

def present := univ.filter v.live

def classes (hist : List (P.Item S L)) := v.present.image (v.header hist)

def cell (hist : List (P.Item S L)) (D : Header) :=
  v.present.filter fun z => v.header hist z = D

theorem includes (hz : v.live z) (hist : List (P.Item S L)) :
    ∃ d ∈ v.classes hist, z ∈ v.cell hist d := by
  have hx : z ∈ v.present := mem_filter.mpr ⟨mem_univ _,hz⟩
  exact ⟨_,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩

theorem witness (hd : D ∈ v.classes hist) : (v.cell hist D).Nonempty := by
  obtain ⟨z,hz,he⟩ := mem_image.mp hd
  exact ⟨z,mem_filter.mpr ⟨hz,he⟩⟩

theorem active (hz : z ∈ v.cell hist D) : v.live z :=
  (mem_filter.mp (mem_filter.mp hz).1).2

theorem describe (hz : z ∈ v.cell hist (i,d,(n,c),k,r)) :
    z.val.1.i = i ∧ P.octave z.val.1 = d ∧ (z.val.1.n = n ∧ z.val.2 = c) ∧
      v.pivot z = k ∧
      (v.plan.hits hist z (v.active hz)).role (v.plan.form z (v.active hz)) = r := by
  have he := (mem_filter.mp hz).2
  simp only [header,Ticket.tag,Prod.mk.injEq,dite_eq_left (v.active hz)] at he
  exact he

theorem section_band (hz : z ∈ v.cell hist D) : z.val.1.i = D.1 :=
  congrArg Prod.fst (mem_filter.mp hz).2

theorem price (hist : List (P.Item S L)) :
    (v.classes hist).card ≤ 2^((g.1+1)^6) := by
  have h₀ := (v.batch.unpack v.listed).1
  apply le_trans _ (headers_price (v.batch.high.trans h₀)).le
  apply card_le_card
  intro d hd
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  have ha : v.live z := (mem_filter.mp hz).2
  have hi := (v.basic ha).1
  have hn := z.good.bound.trans (pad_mono hi)
  have he := (octave_bound z.good).trans (pad_mono hi)
  have hp := (v.within ha).le.trans hn
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le he),
      mem_product.mpr ⟨label_mem hn z.cut,mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hp),mem_univ _⟩⟩⟩⟩

theorem slack (hd : D ∈ v.classes hist) :
    Levy.net g.1 + (((g.1+1)^6:ℕ):ℝ) ≤ saving D.1 := by
  obtain ⟨z,hz⟩ := v.witness hd
  rw [← v.section_band hz]
  have ht := (v.batch.unpack v.listed).2.1
  have hu := v.batch.live _ z.member
  exact (v.batch.late _ z.good.active).2.2 _ (v.basic (v.active hz)).1 (by omega)
end Station
end World
end
end Erdos1183
