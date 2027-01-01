import Erdos1183.CleanOpeningView
import Erdos1183.CleanPins
import Erdos1183.CleanBoardRead

/-!
A real supported history certifies a literal event if the displayed
row data and the named masks match. For an old comparison this
allows a different supermask at every height.
-/
namespace Erdos1183.Near.Schedule.Board
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {ι : Type*} {κ : ℕ → ℕ → Type*}
  {a : Board s ι κ} {x : ι → Bool} {p : Epoch s κ} {z : Word s}

structure Matches (a : Board s ι κ) (p : Epoch s κ) (z : Word s) (x : ι → Bool) : Prop where
  word : p.word = (a.sample x).word
  target : z = a.target x
  cover : a.i = a.t → p.Z = a.cover x
  masks : ∀ u l, a.listed u l → (p.masks u).through l = ((a.sample x).masks u).through l

theorem Matches.transfer (h : a.Matches p z x)
    (hf : p.Failed a.J a.i (a.A a.i) z a.t a.h)
    (hg : a.i < a.t → (p.origin a.J a.i (a.A a.i)).guarded z (group a.i+1)) :
    x ∈ a.bad := by
  rw [h.target] at hf hg
  rcases a.lower.eq_or_lt with he|hi
  · refine ⟨?_,fun ht => False.elim (he.not_lt ht)⟩
    have hw : (p.origin a.J a.i (a.A a.i)).word =
        ((a.sample x).origin a.J a.i (a.A a.i)).word := by
      apply Epoch.word_same a.scale.epoch h.word
      intro u hu hv
      have hu' : group u ≤ group a.i := by
        by_cases hz : u = 0
        · subst u
          exact group_pos _
        exact group_mono (Nat.pos_of_ne_zero hz) hv.le
      exact h.masks _ _ ⟨hu,hv.le.trans a.lower,le_rfl,hu'.trans (le_max_right _ _),
        fun hut => False.elim ((hv.trans_le a.lower).ne hut)⟩
    have hm := fun k hk => h.masks a.i k (a.initial k hk he)
    have hl : a.h ≤ group a.i := by rw [he]; exact a.slot
    rw [← he] at hf ⊢
    exact (Epoch.current_iff hl (h.cover he) hw hm).mp hf
  have hs := a.reached hi
  have hp : p.Prefix (a.sample x) a.J a.t a.h :=
    ⟨h.word,fun u hu hv k hk hl => h.masks _ _
      ⟨hu,hv,hl,hk.trans (le_max_left _ _),fun _ => hk⟩⟩
  refine ⟨(hp.later_iff a.scale hi hs.1 a.slot).mp hf,fun _ => ?_⟩
  have hz : (a.sample x).Z = univ := by simp [sample,Board.cover,hi.ne]
  exact hp.guards a.scale a.lower hs.1 (by rw [hz]; exact a.scale.admitted_all) (hg hi)


variable [Fintype ι] {bank : Bank ι} {b : ℕ → ℕ} {y : ι → Bool}

theorem Wired.matching (w : a.Wired bank b) (he : EqualOn x y a.scope) :
    a.Matches (a.sample x) (a.target x) y := by
  have h₁ : EqualOn x y a.earlier :=
    fun _ hi => he _ (mem_filter.mpr ⟨mem_univ _,Or.inl hi⟩)
  have h₂ : ∀ j, x (a.sign j) = y (a.sign j) :=
    fun j => he _ (mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl ⟨j,rfl⟩)⟩)
  have h₃ : ∀ u, a.J ≤ u → u ≤ a.t → ∀ j, EqualOn x y (a.zbits u j) :=
    fun u hl hr j k hk => he _ (mem_filter.mpr
      ⟨mem_univ _,Or.inr (Or.inr (Or.inl ⟨u,hl,hr,j,hk⟩))⟩)
  have h₄ : ∀ u l, a.listed u l → ∀ j, x (a.tag u l j) = y (a.tag u l j) :=
    fun u l hl j => he _ (mem_filter.mpr
      ⟨mem_univ _,Or.inr (Or.inr (Or.inr ⟨u,l,hl,j,rfl⟩))⟩)
  have hc := cover_eq (h₃ _ a.scale.epoch a.lower)
  exact ⟨initial_eq (w.reads x y h₁) h₂,w.target x y h₁,fun _ => hc,
    fun u l hl => masks_eq hc (fun _ => h₃ u hl.1 hl.2.1) (fun k _ => h₄ u k)⟩

theorem Wired.bad_reads (w : a.Wired bank b) :
    Reads (κ := fun _ => Bool) a.scope (ind a.bad) := by
  apply readInd
  intro x y he
  exact propext ⟨fun h => (w.matching he).transfer h.1 h.2,
    fun h => (w.matching (fun _ hi => (he _ hi).symm)).transfer h.1 h.2⟩

end
end Erdos1183.Near.Schedule.Board
