import Erdos1183.CleanExterior

/-!
The main comparison signs can be removed globally from a sample.
Every gate, old admission, target and earlier input bit then has an
observation disjoint from those signs. The signs can be put back
after the chronological flips through the opening gate.
-/
namespace Erdos1183.Near.Schedule.Board
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {ι : Type*} {κ : ℕ → ℕ → Type*}
  {a : Board s ι κ} {x y : ι → Bool} {p : Bank ι} {b : ℕ → ℕ}

def unsigned (a : Board s ι κ) (x : ι → Bool) : Epoch s κ :=
  ⟨a.base x,a.cover x,a.key,a.column x⟩

def bare (a : Board s ι κ) (x : ι → Bool) :=
  (a.unsigned x).output a.J (a.i-a.J)

def edited (a : Board s ι κ) (x : ι → Bool) :=
  flip (a.bare x) ((a.unsigned x).edit a.i)

theorem start_word (a : Board s ι κ) (x : ι → Bool) :
    (a.event.original x).word = flip (a.bare x) (draw a.sign x) := by
  change (a.sample x).applyEdits a.J (flip (a.base x) (draw a.sign x)) (a.i-a.J) = _
  have he := Epoch.edits_same (p := a.sample x) (q := a.unsigned x) (t := a.J)
    (n := a.i-a.J) (fun _ _ _ => rfl) (flip (a.base x) (draw a.sign x))
  rw [he,← (a.unsigned x).acted_eq a.i (a.A a.i),acted_flip,(a.unsigned x).acted_eq]
  rfl

theorem settled_word (a : Board s ι κ) (x : ι → Bool) :
    (a.event.original x).initial.word = flip (a.edited x) (draw a.sign x) := by
  change flip (a.event.original x).word ((a.unsigned x).edit a.i) = _
  rw [a.start_word,flip_comm]
  rfl

theorem moves_unsigned (a : Board s ι κ) (x : ι → Bool) :
    a.event.moves x = (a.unsigned x).span a.i (a.A a.i) (a.i+1) (a.t-a.i) := by
  change (a.sample x).span a.i (a.A a.i) (a.i+1) (a.t-a.i) = _
  generalize a.t-a.i = n
  generalize a.i+1 = t
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [Epoch.span,Epoch.span,ih]; rfl

variable [Fintype ι] [DecidableEq ι]

def nonsign (a : Board s ι κ) : Finset ι :=
  univ.filter fun m => ∀ j, m ≠ a.sign j

theorem away_sign (a : Board s ι κ) (S : Sites s) :
    Disjoint a.nonsign (Fresh.scope ⟨a.sign,S⟩) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨j,_,rfl⟩ := mem_image.mp hj
  exact (mem_filter.mp hi).2 j rfl

namespace Wired
variable (w : a.Wired p b)
include w

theorem pre : a.earlier ⊆ a.nonsign :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _,fun j he => w.unsigned j (he ▸ hi)⟩

theorem plain : Reads (κ := fun _ => Bool) a.nonsign a.unsigned := by
  intro x y h
  have hz : ∀ u, a.J ≤ u → u ≤ a.t → ∀ k, EqualOn x y (a.openBits u k) :=
    fun u hu ht k i hi => h _ (mem_filter.mpr ⟨mem_univ _,fun j he =>
      w.noSign u hu ht k j (he ▸ hi)⟩)
  have he : a.column x = a.column y := by
    funext u l k
    exact table_eq (fun j _ hu => hz _ hu.1 hu.2.1 j) (fun hl =>
      h _ (mem_filter.mpr ⟨mem_univ _,w.distinct u l hl k⟩))
  have hc : a.cover x = a.cover y :=
    cover_eq (fun j => hz _ a.scale.epoch a.lower (a.key a.i 0 j))
  unfold Board.unsigned
  rw [w.reads.mono w.pre _ _ h,hc,he]

theorem plain_target : Reads (κ := fun _ => Bool) a.nonsign a.target :=
  w.target.mono w.pre

end Wired
end
end Erdos1183.Near.Schedule.Board
