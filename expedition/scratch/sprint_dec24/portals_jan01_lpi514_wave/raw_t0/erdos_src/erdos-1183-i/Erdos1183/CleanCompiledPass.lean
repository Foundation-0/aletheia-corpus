import Erdos1183.CleanCompile
import Erdos1183.CleanChronology

/-!
At each slot, the compiled event is exactly the required active test.
The conclusion is for a single common terminal word, after the whole
program, regardless of the activating height of the row.
-/
namespace Erdos1183.Near.Schedule.Epoch
open Finset
open scoped Classical
noncomputable section

variable {J i s h d n : ℕ} {R : ℝ} {κ : ℕ → ℕ → Type*}
  {p : Epoch s κ} {z : Word s}

def Checks (p : Epoch s κ) (J i : ℕ) (R : ℝ) (z : Word s) (n : ℕ) :=
  ∀ g ∈ program J n, p.table g.1 g.2 ∉ (p.compiled J i R z g.1 g.2).bad

namespace Checks
variable (c : p.Checks J i R z n) (v : Scale J i s R)
include c v

theorem first_short (hn : i < J+n) (hh : h < group i) :
    p.table i h ∉ (p.short J i R z h).bad := by
  have ht := c (i,h) (mem_program.mpr ⟨v.epoch,hn,hh.le⟩)
  simpa only [compiled,ite_true,opening,ite_eq_right hh.ne] using ht

theorem first_final (hn : i < J+n) :
    p.table i (group i) ∉ (p.finish J i R z).bad := by
  have ht := c (i,group i) (mem_program.mpr ⟨v.epoch,hn,le_rfl⟩)
  simpa only [compiled,ite_true,opening,finish] using ht

theorem old (hd : i+(d+1) < J+n) : p.oldPass J i R z d := by
  let u := p.incoming J i R d
  let t := i+(d+1)
  have hi : i < t := by unfold t; omega
  have he : t-(i+1) = d := by unfold t; omega
  have hq := p.incoming_levels v.large.1 J d R
  have hu : 0 < u.level := (group_pos i).trans_le hq.1
  have hl : u.level ≤ group t := hq.2.trans (group_mono
    (by have := v.large.1; omega : 0 < i+d) (by unfold t; omega))
  change p.table t u.level ∉ (p.oldTest i R z d u).bad
  by_cases hl' : u.level = group t
  · intro hb
    have hb' : u.level < group t := hb.1.1
    exact (lt_irrefl _) (hl' ▸ hb')
  have ht := c (t,u.level) (mem_program.mpr ⟨v.epoch.trans hi.le,hd,hl⟩)
  change p.table t u.level ∉ (p.compiled J i R z t u.level).bad at ht
  rw [compiled,ite_eq_right hi.ne,ite_eq_left hi,he] at ht
  change p.table t u.level ∉ (p.continuation i R z t u.level d u).bad at ht
  simp only [continuation,ite_eq_right hl',hu,and_self,ite_true] at ht
  exact ht

theorem new (hd : i+(d+1) < J+n) : p.newPass J i R z d := by
  let t := i+(d+1)
  have hi : i < t := by unfold t; omega
  have he : t-(i+1) = d := by unfold t; omega
  have ht := c (t,group t) (mem_program.mpr ⟨v.epoch.trans hi.le,hd,le_rfl⟩)
  change p.table t (group t) ∉ (p.compiled J i R z t (group t)).bad at ht
  rw [compiled,ite_eq_right hi.ne,ite_eq_left hi,he] at ht
  simp only [continuation,ite_true] at ht
  exact ht

theorem terminal (hn : i < J+n) (hz : p.admitted J i R z) :
    R/(4096*i) < ((errors (p.output J n) z).card:ℝ) := by
  have hj := v.epoch
  have he := p.local_margin (n := J+n-(i+1)) v hz
    (fun _ hh => c.first_short v hn hh) (c.first_final v hn)
    (fun _ hd => c.old v (by omega)) (fun _ hd => c.new v (by omega))
  rwa [show i-J+1+(J+n-(i+1)) = n by omega] at he

end Checks
end
end Erdos1183.Near.Schedule.Epoch
