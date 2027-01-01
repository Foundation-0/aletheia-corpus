import Erdos1183.CleanEpochLater

/-!
Replace the recursive replay hypothesis by separate tests indexed
by their actual height and table. Each incoming state uses the
same chronological prefix as its own row.
-/
namespace Erdos1183.Near
open Finset
open scoped Classical
noncomputable section

variable {s J i t d n : ℕ} {R : ℝ} {κ : ℕ → ℕ → Type*}
  {q : State s} {z : Word s}

theorem Replay.append {r : Replay s κ} {A B : List (Step s)}
    (ha : r.checked z t q A) (hb : r.checked z (t+A.length) (run q A) B) :
    r.checked z t q (A ++ B) := by
  induction A generalizing q t with
  | nil => simpa [run] using hb
  | cons g gs ih =>
    refine ⟨ha.1,ih ha.2 ?_⟩
    rw [List.length_cons,show t+(gs.length+1) = t+1+gs.length by omega] at hb
    exact hb

namespace Schedule.Epoch
variable (p : Epoch s κ)

theorem span_add (i t m n : ℕ) (R : ℝ) :
    p.span i R t (m+n) = p.span i R t m ++ p.span i R (t+m) n := by
  induction m generalizing t with
  | zero => simp [span]
  | succ m ih =>
    rw [Nat.succ_add,span,span,ih,List.cons_append]
    rw [show t+1+m = t+(m+1) by omega]

def incoming (J i : ℕ) (R : ℝ) (d : ℕ) :=
  run (p.origin J i R).initial (p.span i R (i+1) d)

theorem span_last (i d : ℕ) (R : ℝ) :
    p.span i R (i+1) (d+1) = p.span i R (i+1) d ++ [p.later i R d] := by
  rw [p.span_add,show i+1+d = i+(d+1) by omega]
  rfl

theorem incoming_step (J i d : ℕ) (R : ℝ) :
    p.incoming J i R (d+1) = (p.later i R d).evolve (p.incoming J i R d) := by
  rw [incoming,p.span_last,run_append]
  rfl

theorem incoming_levels (hi : 0 < i) (J d : ℕ) (R : ℝ) :
    group i ≤ (p.incoming J i R d).level ∧
    (p.incoming J i R d).level ≤ group (i+d) := by
  induction d with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ d ih =>
    have hh : (p.incoming J i R d).level ≤ (p.later i R d).last :=
      ih.2.trans (group_mono (by omega : 0 < i+d) (by omega : i+d ≤ i+(d+1)))
    rw [p.incoming_step]
    exact ⟨ih.1.trans (Step.level_mono hh).1,(Step.level_mono hh).2⟩

theorem incoming_bound (J i d : ℕ) (R : ℝ) :
    (p.incoming J i R d).level ≤ group i+1 :=
  run_level (p.span_live i (i+1) d R) (Nat.le_succ _)

def oldPass (J i : ℕ) (R : ℝ) (z : Word s) (d : ℕ) :=
  let q := p.incoming J i R d
  p.table (i+(d+1)) q.level ∉ (p.oldTest i R z d q).bad

def newPass (J i : ℕ) (R : ℝ) (z : Word s) (d : ℕ) :=
  let q := p.incoming J i R d
  p.table (i+(d+1)) (group (i+(d+1))) ∉ (p.newTest i R z d q).bad

theorem local_checked
    (ho : ∀ d < n, p.oldPass J i R z d)
    (hn : ∀ d < n, p.newPass J i R z d) :
    (p.replay i R).checked z 0 (p.origin J i R).initial (p.span i R (i+1) n) := by
  induction n with
  | zero => trivial
  | succ d ih =>
    rw [p.span_last]
    refine Replay.append
      (ih (fun j h => ho j (by omega)) (fun j h => hn j (by omega))) ?_
    rw [p.span_size,zero_add]
    exact ⟨⟨fun _ _ _ => rfl,ho d (Nat.lt_succ_self _),hn d (Nat.lt_succ_self _)⟩,trivial⟩

theorem local_margin (v : Scale J i s R)
    (hz : p.admitted J i R z)
    (hs : ∀ h < group i, p.table i h ∉ (p.short J i R z h).bad)
    (hf : p.table i (group i) ∉ (p.finish J i R z).bad)
    (ho : ∀ d < n, p.oldPass J i R z d)
    (hn : ∀ d < n, p.newPass J i R z d) :
    R/(4096*i) < ((errors (p.output J (i-J+1+n)) z).card:ℝ) :=
  v.retained_margin.trans_lt (p.retained v ⟨hz,hs,hf,p.local_checked ho hn⟩)

end Schedule.Epoch
end
end Erdos1183.Near
