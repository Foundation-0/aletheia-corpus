import Erdos1183.WorldLane
import Erdos1183.WorldView

/-! Equal site histories imply equality with the exact bits
displayed by the expanded ordinary comparison. -/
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

def agrees (R : α → Record) (c : Circuit P S L J ι) (z : P.Item S L) (a : α)
    (read : (ι → Bool) → Record) (f : ι → Bool) :=
  ∀ j : Fin z.val.1.n, (R a).site (z.val.1.point j) = (read f).site (z.val.1.point j)

theorem flip_read {τ : Type*} {s : ℕ} (b : Near.Word s) (k : Fin s → τ) (x : τ → Bool)
    (j : Fin s) : (b j ^^ x (k j)) = Near.flip b (draw k x) j := by
  simp only [Near.flip,draw,mem_filter,mem_univ,true_and]
  cases x (k j) <;> simp

theorem displayed_word (hc : c.Realizes read p) (he : agrees R c z a read (Full.seed f)) :
    ((P.task J S L R).row z).word a = ((v.lane c w hz).sample f).word := by
  funext j
  change (R a).incoming P z.val.1.i (z.val.1.point j) = _
  rw [Record.Same.input (he j),hc.start _ _ z.member _ (z.good.covers j)]
  change (_ ^^ _) = Near.flip (fun k : Fin z.val.1.n => c.base (Full.seed f) z.val.1.i
    (z.val.1.point k)) (draw (fun k => Sum.inl (c.gpin z.val.1.i (z.val.1.point k))) f) j
  exact flip_read (fun k : Fin z.val.1.n => c.base (Full.seed f) z.val.1.i (z.val.1.point k))
    (fun k => Sum.inl (c.gpin z.val.1.i (z.val.1.point k))) f j

theorem displayed_super (hc : c.Realizes read p) (he : agrees R c z a read (Full.seed f))
    (hu : P.Spans L J u) (j : Fin z.val.1.n) :
    (R a).super (epoch P.B u) (z.val.1.point j) =
      (v.lane c w hz).opening f u (z.good.path.key u 0 j) := by
  rw [Record.Same.cover (he j),v.open_eq]
  exact hc.cover _ _ hu (z.good.path.site j)

include v in
theorem shown (ha : 0 < ν.mass a) (u : ℕ) (j : Fin z.val.1.n) :
    (R a).super (epoch P.B u) (pickKey (z.good.path.key u 0 j)) =
    (R a).super (epoch P.B u) (z.val.1.point j) :=
  (v.legal a ha).cover (pick_spec _).1 (z.good.covers j)
    (pick_spec (z.good.path.key u 0 j)).2

theorem displayed_pin (hc : c.Realizes read p) (he : agrees R c z a read (Full.seed f))
    (ha : 0 < ν.mass a) (hb : u < J) (hu : (v.plan.form z hz).listed u l)
    (j : Fin z.val.1.n) :
    (R a).trial u l (pickKey (z.good.path.key u l j)) =
      f ((v.lane c w hz).pin u l (z.good.path.key u l j)) := by
  have hm := (v.visible hz hu).not.mpr (not_le_of_gt hb)
  have hr := (v.legal a ha).trials u l _ (pick_spec _).1 _ (z.good.covers j)
    (pick_spec (z.good.path.key u l j)).2
  rw [hr,Record.Same.trial (he j)]
  change _ = f (Full.entry _ _ _ _ (u,l) _)
  rw [Full.outside hm]
  exact hc.sample _ _ _ (v.imported hz hu hm) (z.good.path.site j)

end Station
end World
end
end Erdos1183
