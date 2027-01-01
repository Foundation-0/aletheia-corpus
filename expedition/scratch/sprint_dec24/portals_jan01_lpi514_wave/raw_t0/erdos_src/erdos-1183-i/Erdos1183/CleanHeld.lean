import Erdos1183.CleanRemask

/-!
What a row carries between consecutive epochs. The guard is available
to future repeated terms and the discrepancy threshold can still be
spent at the next chronological step.
-/
namespace Erdos1183.Near.Schedule.Epoch
open Finset
open scoped Classical
noncomputable section

variable {J i d s n t : ℕ} {R : ℝ} {κ : ℕ → ℕ → Type*} {p : Epoch s κ} {z : Word s}

structure Held (p : Epoch s κ) (J i : ℕ) (R : ℝ) (z : Word s) (t : ℕ) : Prop where
  later : i < t
  guards : (p.origin J i R).guarded z (group i+1)
  good : (p.incoming J i R (t-(i+1))).Good z (allowance (quotaErrors R i) (t-(i+1)))

def PassedAt (p : Epoch s κ) (J i : ℕ) (R : ℝ) (z : Word s) (t : ℕ) :=
  ∀ h ≤ group t, ¬p.Failed J i R z t h

theorem PassedAt.initial (h : p.PassedAt J i R z i)
    (v : Scale J i s R) (hz : p.admitted J i R z) : p.Held J i R z (i+1) := by
  have hs : ∀ a < group i, p.table i a ∉ (p.short J i R z a).bad := by
    intro a ha
    simpa only [Failed,compiled,ite_true,opening,ite_eq_right ha.ne] using h a ha.le
  have hf : p.table i (group i) ∉ (p.finish J i R z).bad := by
    simpa only [Failed,compiled,ite_true,opening,finish] using h (group i) le_rfl
  have hg := p.guards hz hs
  refine ⟨Nat.lt_succ_self _,hg,?_⟩
  rw [Nat.sub_self,allowance_zero]
  exact (p.origin J i R).finish (key := p.key i (group i)) (x := p.table i (group i))
    v.error_short hg rfl hf

theorem PassedAt.preserves (h : p.PassedAt J i R z (i+(d+1))) (v : Scale J i s R)
    (hg : (p.incoming J i R d).Good z (allowance (quotaErrors R i) d)) :
    (p.incoming J i R (d+1)).Good z (allowance (quotaErrors R i) (d+1)) := by
  let u := p.incoming J i R d
  let t := i+(d+1)
  have hi : i < t := by unfold t; omega
  have he : t-(i+1) = d := by unfold t; omega
  have hq := p.incoming_levels v.large.1 J d R
  have hu : 0 < u.level := (group_pos i).trans_le hq.1
  have hl : u.level ≤ group t := hq.2.trans (group_mono
    (by have := v.large.1; omega : 0 < i+d) (by unfold t; omega))
  have ho : p.oldPass J i R z d := by
    change p.table t u.level ∉ (p.oldTest i R z d u).bad
    by_cases hl' : u.level = group t
    · intro hb
      have hb' : u.level < group t := hb.1.1
      exact (lt_irrefl _) (hl' ▸ hb')
    have ht : p.table t u.level ∉ (p.compiled J i R z t u.level).bad := h _ hl
    rw [compiled,ite_eq_right hi.ne,ite_eq_left hi,he] at ht
    change p.table t u.level ∉ (p.continuation i R z t u.level d u).bad at ht
    simp only [continuation,ite_eq_right hl',hu,and_self,ite_true] at ht
    exact ht
  have hn : p.newPass J i R z d := by
    have ht : p.table t (group t) ∉ (p.compiled J i R z t (group t)).bad := h _ le_rfl
    rw [compiled,ite_eq_right hi.ne,ite_eq_left hi,he] at ht
    simp only [continuation,ite_true] at ht
    exact ht
  rw [p.incoming_step]
  exact Step.preserves (key := p.key t) (x := p.table t) ⟨fun _ _ _ => rfl,ho,hn⟩ hu hl hg

theorem Held.advance (hp : p.Held J i R z t) (v : Scale J i s R)
    (h : p.PassedAt J i R z t) : p.Held J i R z (t+1) := by
  have ht := hp.later
  let d := t-(i+1)
  have he : t = i+(d+1) := by unfold d; omega
  have hh : p.PassedAt J i R z (i+(d+1)) := he ▸ h
  refine ⟨by omega,hp.guards,?_⟩
  rw [show t+1-(i+1) = d+1 by unfold d; omega]
  exact hh.preserves v hp.good

theorem Held.extend (hp : p.Held J i R z t) (v : Scale J i s R) {b : ℕ} (ht : t ≤ b)
    (h : ∀ u, t ≤ u → u < b → p.PassedAt J i R z u) : p.Held J i R z b := by
  induction b, ht using Nat.le_induction with
  | base => exact hp
  | succ u hu ih =>
    exact (ih (fun a ha hb => h a ha (by omega))).advance v (h u hu (Nat.lt_succ_self _))

theorem Held.margin (hp : p.Held J i R z t) (v : Scale J i s R) :
    R/(4096*i) < ((errors (p.output J (t-J)) z).card:ℝ) := by
  let d := t-(i+1)
  let u := p.incoming J i R d
  have he : u.word = p.output J (t-J) := by
    have hj := v.epoch
    have ht := hp.later
    rw [show t-J = i-J+1+d by unfold d; omega]
    exact p.actual hj d
  rw [← he]
  exact v.retained_margin.trans_lt (((allowance_lower v.error_min d).trans
    (Nat.cast_lt.mpr hp.good)).trans_le (Nat.cast_le.mpr (card_le_card sdiff_subset)))

end
end Erdos1183.Near.Schedule.Epoch
