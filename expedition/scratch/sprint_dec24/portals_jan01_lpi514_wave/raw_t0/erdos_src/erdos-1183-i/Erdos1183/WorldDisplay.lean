import Erdos1183.WorldLiteral

/-! Match the literal display at the origin and later, including
the imported zero level already intersected with its supermask. -/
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
variable {p : Bank ι} {read : (ι → Bool) → Record} {a : α} {f : Wire ι P J S L R g n → Bool}

theorem display (hc : c.Realizes read p) (he : agrees R c z a read (Full.seed f))
    (ha : 0 < ν.mass a) :
    ((P.task J S L R).row z).Displays J a (v.lane c w hz) f := by
  refine ⟨v.displayed_word hc he,rfl,?_,?_,?_⟩
  · intro hi u hu j
    change Fin z.val.1.n at j
    have hb := v.batch.birth_eq z.member hi
    have hu' : epoch P.B u = J := v.batch.at_epoch (hb.ge.trans hu.1)
      (hu.2.1.trans_lt v.time.2)
    change j ∈ P.screen (R a) z.val.1.x z.val.1.d z.val.1.n z.val.1.i ↔ _
    simp only [screen,mem_filter,mem_univ,true_and]
    have hd := v.displayed_super (w := w) (hz := hz) hc he (v.reach hz hu.1 hu.2.1) j
    rw [hu'.trans hb.symm] at hd
    exact iff_of_eq (congrArg (· = true) hd)
  · intro u l hb hu j
    change Fin z.val.1.n at j
    have hi : z.val.1.i < J := lt_of_not_ge fun h =>
      hb.not_ge ((v.batch.birth_eq z.member h).ge.trans hu.1)
    have h' : (v.lane c w hz).i ≠ (v.lane c w hz).t :=
      (hi.trans_le v.time.1).ne
    have hd := v.displayed_pin (w := w) (hz := hz) hc he ha hb hu j
    change P.frozen S J z.val.1.i (R a) u l (z.good.path.key u l j) =
      (v.lane c w hz).column f u l (z.good.path.key u l j)
    rw [frozen,hd]
    cases l with
    | zero =>
      rw [ite_eq_left ⟨hi,rfl⟩,v.shown (z := z) ha u j,
        v.displayed_super (w := w) (hz := hz) hc he (v.reach hz hu.1 hu.2.1)]
      simp only [Board.column,h',ite_false]
      exact (ite_eq_left hu).symm
    | succ l =>
      rw [ite_eq_right (by simp : ¬ (z.val.1.i < J ∧ l+1 = 0)),Bool.true_and]
      simp only [Board.column]
      exact (ite_eq_left hu).symm
  intro _ u _ hu j
  change P.lid S (R a) u (z.good.path.key u 0 j) = _
  exact (v.shown (z := z) ha u j).trans (v.displayed_super hc he (v.reach hz hu.1 hu.2.1) j)
end Station
end World
end
end Erdos1183
