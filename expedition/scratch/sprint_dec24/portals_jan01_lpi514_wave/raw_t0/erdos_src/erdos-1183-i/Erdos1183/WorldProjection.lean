import Erdos1183.WorldFrozen
import Erdos1183.WorldInk

/-! A site projection of the ordinary table is closed under the
gate overwrites. Its cost is at most one entry per requested site. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B : ℕ} {α β : Type*} [Fintype α] {R : α → Record} {μ ν ρ : Law α} {c : ℝ}
variable {w w' : (P.task J S L R).Space}

abbrev Scan := Record.View × Record.View

def asked (P : World) (ht : T ⊆ S) : Near.Schedule.Keys Scan (P.KeysAt S) :=
  fun _ g => T.attach.image fun x => P.phase.key S g.1 g.2 ⟨x.val,ht x.property⟩

def trace (P : World) (J A B : ℕ) (ht : T ⊆ S) (L : Finset ℕ) (R : α → Record) :=
  project (U := (P.task J S L R).table) (fun x => P.peek S A B T (R x))
    (P.asked ht) (P.task J S L R).slots

theorem asked_size (q : Scan) (g : Near.Schedule.Slot) (ht : T ⊆ S) :
    (P.asked ht q g).card ≤ T.card := card_image_le.trans (card_attach ..).le

theorem ink_prior (hb : B ≤ J) :
    (P.ink J S L R w).before A B = (R w.1).before A B := by
  have ht : ((P.ink J S L R w).before A B).trial = ((R w.1).before A B).trial := by
    funext u l x
    by_cases he : u < B
    · simp only [Record.before,ite_eq_left he,ink_before (he.trans_le hb)]
    simp only [Record.before,ite_eq_right he]
  exact congrArg (fun t => Record.mk (R w.1).base ((R w.1).before A B).signBit
    ((R w.1).before A B).super t) ht

theorem trace_read {ht : T ⊆ S} (he : P.trace J A B ht L R w = P.trace J A B ht L R w')
    (hx : x ∈ T) : (P.ink J S L R w).site x = (P.ink J S L R w').site x := by
  have h₀ : P.peek S A B T (R w.1) = P.peek S A B T (R w'.1) := congrArg Prod.fst he
  have hp := Record.view_iff.mp (congrArg Prod.fst h₀) x hx
  refine Prod.ext (Record.Same.base hp) (Prod.ext (funext (Record.Same.sign hp))
    (Prod.ext (funext (Record.Same.cover hp)) ?_))
  funext u l
  by_cases hu : (u,l) ∈ (P.task J S L R).table
  · let j : S := ⟨x,ht hx⟩
    have hj : P.phase.key S u l j ∈ P.asked ht (P.peek S A B T (R w.1)) (u,l) :=
      mem_image.mpr ⟨⟨x,hx⟩,mem_attach _ _,rfl⟩
    exact (ink_new hu j).trans ((project_value he (List.mem_toFinset.mp hu) hj).trans
      (ink_new hu j).symm)
  change (P.ink J S L R w).trial u l x = (P.ink J S L R w').trial u l x
  simp only [ink,ite_eq_right hu,Record.Same.trial hp]

theorem trace_closed {ht : T ⊆ S} (hb : B ≤ J)
    (he : P.trace J A B ht L R w = P.trace J A B ht L R w') :
    P.peek S A B T (P.ink J S L R w) = P.peek S A B T (P.ink J S L R w') := by
  refine Prod.ext (Record.view_iff.mpr (fun _ hx => trace_read he hx)) ?_
  have h₀ : P.peek S A B T (R w.1) = P.peek S A B T (R w'.1) := congrArg Prod.fst he
  simp only [peek,ink_prior hb]
  exact congrArg Prod.snd h₀
end World
end
end Erdos1183
