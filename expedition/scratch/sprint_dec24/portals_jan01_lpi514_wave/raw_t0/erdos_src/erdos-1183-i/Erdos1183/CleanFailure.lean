import Erdos1183.CleanCompiledPass

/-!
Read a failed compiled test back into the exact shortage event or
a failure of the chronological state. In a later test, the tested
level coincides with the outgoing level even at a promotion.
-/
namespace Erdos1183.Near
open Finset
open scoped Classical
noncomputable section

variable {s n m h : ℕ} {q : State s} {g : Step s} {z : Word s}
  {K : Type*} {key : Fin s → K} {y : K → Bool}

theorem Step.refresh_failed (hp : 0 < g.last)
    (ht : g.masks.trial g.last = draw key y)
    (hb : y ∈ (g.refreshTest q z n m key).bad) :
    (g.evolve q).level = g.last ∧ ¬(g.evolve q).Good z m ∧ g.refresh q := by
  have hr : g.refresh q := hb.1.1
  rw [g.evolve_refresh hr,State.Good,State.clear_errors,Step.edit,g.masks.extend_eq hp,ht]
  exact ⟨rfl,not_lt_of_ge hb.2,hr⟩

theorem Step.erase_failed (hp : 0 < q.level)
    (ht : g.masks.trial q.level = draw key y)
    (hb : y ∈ (g.eraseTest q z n m key).bad) :
    (g.evolve q).level = q.level ∧ ¬(g.evolve q).Good z m ∧ ¬g.refresh q := by
  have hl : q.level < g.last := hb.1.1
  have hn : ¬g.refresh q := by
    intro hh
    have hp' := hh.resolve_left hl.ne
    have he := hp'.2.2
    rw [g.masks.extend_eq hp,ht] at he
    exact (not_lt_of_ge he) (hb.2.1 hp'.2.1)
  rw [g.erase_good hn hl.le,g.masks.extend_eq hp,ht]
  exact ⟨by rw [g.evolve_erase hn],not_lt_of_ge hb.2.2,hn⟩

namespace Schedule.Epoch

variable {J i d : ℕ} {R : ℝ} {κ : ℕ → ℕ → Type*} {p : Epoch s κ}

def Failed (p : Epoch s κ) (J i : ℕ) (R : ℝ) (z : Word s) (t h : ℕ) :=
  p.table t h ∈ (p.compiled J i R z t h).bad

namespace Failed

theorem starts {t : ℕ} (hb : p.Failed J i R z t h) : i ≤ t := by
  by_contra! ht
  rw [Failed,compiled,ite_eq_right ht.ne',ite_eq_right (not_lt_of_ge ht.le)] at hb
  exact hb

theorem shortage (hb : p.Failed J i R z i h) (hh : h < group i) :
    quota J i s R 0 ≤ p.Z.card ∧
    ((p.origin J i R).mask (h+1)).card < quota J i s R (h+1) ∧
    (errors (p.output J (i-J)) z \ (p.origin J i R).mask (h+1)).card ≤ excess R i := by
  rw [Failed,compiled,ite_eq_left rfl,opening,ite_eq_right hh.ne] at hb
  rw [p.mask_gate]
  exact ⟨hb.1 0 (Nat.succ_pos _),hb.2⟩

theorem final (hb : p.Failed J i R z i (group i)) :
    ¬(p.incoming J i R 0).Good z (quotaErrors R i) := by
  rw [Failed,compiled,ite_eq_left rfl,opening,ite_eq_left rfl] at hb
  change ¬(p.origin J i R).initial.Good z (quotaErrors R i)
  rw [Origin.initial,State.Good,State.clear_errors,(p.origin J i R).extend]
  exact not_lt_of_ge hb.2

theorem later (hb : p.Failed J i R z (i+(d+1)) h) :
    (p.incoming J i R (d+1)).level = h ∧
      ¬(p.incoming J i R (d+1)).Good z (allowance (quotaErrors R i) (d+1)) := by
  have hi : i < i+(d+1) := by omega
  let u := p.incoming J i R d
  let g := p.later i R d
  rw [Failed,compiled,ite_eq_right hi.ne,ite_eq_left hi,
    show i+(d+1)-(i+1) = d by omega] at hb
  rw [p.incoming_step]
  by_cases he : h = group (i+(d+1))
  · subst h
    simp only [continuation,ite_true] at hb
    have hh := Step.refresh_failed (g := g) (q := u) (y := p.table (i+(d+1)) g.last)
      (key := p.key (i+(d+1)) g.last) (group_pos _) rfl hb
    exact ⟨hh.1,hh.2.1⟩
  change p.table (i+(d+1)) h ∈ (p.continuation i R z (i+(d+1)) h d u).bad at hb
  simp only [continuation,ite_eq_right he] at hb
  by_cases hu : h = u.level ∧ 0 < h
  · obtain ⟨rfl,hp⟩ := hu
    rw [ite_eq_left ⟨rfl,hp⟩] at hb
    have hh := Step.erase_failed (g := g) (q := u) (y := p.table (i+(d+1)) u.level)
      (key := p.key (i+(d+1)) u.level) hp rfl hb
    exact ⟨hh.1,hh.2.1⟩
  rw [ite_eq_right hu] at hb
  exact False.elim hb

end Failed
end Schedule.Epoch
end
end Erdos1183.Near
