import Erdos1183.CleanHeld

/-!
The observation of a row records the masks up to one fast prefix.
The masks through the origin determine the original output, whether
the admission itself has been retained or absorbed into W.
-/
namespace Erdos1183.Near.Schedule.Epoch
open Finset
open scoped Classical
noncomputable section

variable {J i d s n t h H k u : ℕ} {R : ℝ} {κ : ℕ → ℕ → Type*}
  {p q : Epoch s κ} {z : Word s}

structure Prefix (p q : Epoch s κ) (J t H : ℕ) : Prop where
  word : p.word = q.word
  masks : ∀ u, J ≤ u → u ≤ t → ∀ h ≤ H, h ≤ group u →
    (p.masks u).through h = (q.masks u).through h

namespace Prefix

variable (a : p.Prefix q J t H)
include a

theorem edit (lo : J ≤ u) (hi : u ≤ t) (hk : group u ≤ H) :
    p.edit u = q.edit u := a.masks u lo hi _ hk le_rfl

theorem through_early (_v : Scale J i s R) (hi : i ≤ t) (hh : group i ≤ H)
    (lo : J ≤ u) (hu : u ≤ i) (hk : k ≤ group u) :
    (p.masks u).through k = (q.masks u).through k := by
  have hv : group u ≤ group i := by
    by_cases hz : u = 0
    · subst u
      exact group_pos i
    exact group_mono (Nat.pos_of_ne_zero hz) hu
  exact a.masks u lo (hu.trans hi) k (hk.trans (hv.trans hh)) hk

theorem before (v : Scale J i s R) (hi : i ≤ t) (hh : group i ≤ H)
    (lo : J ≤ u) (hu : u+n ≤ i) (w : Word s) :
    p.applyEdits u w n = q.applyEdits u w n := by
  induction n generalizing u w with
  | zero => rfl
  | succ n ih =>
    have he : p.edit u = q.edit u := a.through_early v hi hh lo (by omega) le_rfl
    rw [applyEdits,applyEdits,he,ih (by omega) (by omega)]

theorem entered (v : Scale J i s R) (hi : i ≤ t) (hh : group i ≤ H) :
    (p.origin J i R).word = (q.origin J i R).word := by
  have := v.epoch
  change p.applyEdits J p.word (i-J) = q.applyEdits J q.word (i-J)
  rw [a.word,a.before v hi hh le_rfl (by omega)]

theorem original_mask (v : Scale J i s R) (hi : i ≤ t) (hh : group i ≤ H)
    (hk : k ≤ group i) :
    (p.origin J i R).mask (k+1) = (q.origin J i R).mask (k+1) :=
  a.masks i v.epoch hi k (hk.trans hh) hk

theorem initial (v : Scale J i s R) (hi : i ≤ t) (hh : group i ≤ H) :
    (p.origin J i R).initial = (q.origin J i R).initial := by
  change State.clear (flip (p.origin J i R).word (p.edit i)) (group i) =
    State.clear (flip (q.origin J i R).word (q.edit i)) (group i)
  rw [a.entered v hi hh,a.edit v.epoch hi hh]

theorem guards (v : Scale J i s R) (hi : i ≤ t) (hh : group i ≤ H)
    (hz : quota J i s R 0 ≤ q.Z.card)
    (hg : (p.origin J i R).guarded z (group i+1)) :
    (q.origin J i R).guarded z (group i+1) := by
  exact hg.remask hz rfl rfl (a.entered v hi hh).symm
    (fun j hj => (a.original_mask v hi hh (by omega : j ≤ group i)).symm)


theorem same (lo : J ≤ u) (hi : u ≤ t) (hk : k ≤ H) (hp : k ≤ group u) :
    Same k (p.step i R u) (q.step i R u) :=
  ⟨rfl,rfl,rfl,fun j hj => a.masks u lo hi j (hj.trans hk) (hj.trans hp)⟩

omit a in
theorem diag {b : ℕ} {w : State s} (hb : w.level ≤ b) : Visible H b z w w := by
  refine ⟨hb,hb,fun _ => rfl,?_⟩
  rcases le_or_gt w.level H with h|h
  · exact Or.inr ⟨h,rfl,rfl⟩
  · exact Or.inl ⟨h,h⟩

theorem visible (v : Scale J i s R) (hi : i+d ≤ t) (hh : group i ≤ H) (z : Word s) :
    Visible H (group (i+d)) z (p.incoming J i R d) (q.incoming J i R d) := by
  induction d with
  | zero =>
    change Visible H (group i) z (p.origin J i R).initial (q.origin J i R).initial
    rw [a.initial v (by omega) hh]
    exact diag le_rfl
  | succ d ih =>
    have hq := ih (by omega)
    have hl := group_mono (show 0 < i+d by have := v.large.1; omega)
      (show i+d ≤ i+(d+1) by omega)
    have hj := v.epoch.trans (Nat.le_add_right i (d+1))
    rw [p.incoming_step,q.incoming_step]
    rcases le_total H (group (i+(d+1))) with h|h
    · exact hq.step (a.same hj hi le_rfl h) hl
    · have he : p.incoming J i R d = q.incoming J i R d := hq.2.2.1 (hl.trans h)
      have hs : Same (group (i+(d+1))) (p.later i R d) (q.later i R d) :=
        a.same hj hi h le_rfl
      have hw := hq.1.trans hl
      rw [← he,hs.evolve_eq hw le_rfl]
      exact diag (Step.level_mono hw).2

theorem state (v : Scale J i s R) (hi : i+d ≤ t) (hh : group (i+d) ≤ H) :
    p.incoming J i R d = q.incoming J i R d :=
  (a.visible v hi ((group_mono v.large.1 (Nat.le_add_right i d)).trans hh) p.word).2.2.1 hh

theorem held (v : Scale J i s R) (hi : i ≤ t) (hh : group t ≤ H)
    (hz : quota J i s R 0 ≤ q.Z.card)
    (hp : p.Held J i R z (t+1)) : q.Held J i R z (t+1) := by
  refine ⟨hp.later,a.guards v hi ((group_mono v.large.1 hi).trans hh) hz hp.guards,?_⟩
  have hd : i+(t+1-(i+1)) = t := by omega
  rw [← a.state v hd.le (hd.symm ▸ hh)]
  exact hp.good

end Prefix
end
end Erdos1183.Near.Schedule.Epoch
