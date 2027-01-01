import Erdos1183.CleanWindow

/-!
Fast groups are consecutive intervals. Starting at height t, the next
group covers exactly 1024 times its binary digit length in heights.
The live window uses sixteen times the starting row's digit length.
-/
namespace Erdos1183.Near.Schedule
open Finset
noncomputable section

def digits (i : ℕ) := Nat.log 2 i + 1
def live (i : ℕ) := 16 * digits i
def early (i : ℕ) := 8192 * digits i

def start : ℕ → ℕ
  | 0 => 1
  | g+1 => start g + 1024 * digits (start g)

def index (i : ℕ) := Nat.findGreatest (fun k => start k ≤ i) i

def group (i : ℕ) := index i + 1

variable {i t g h k d : ℕ}

theorem digits_pos (i : ℕ) : 0 < digits i := Nat.succ_pos _

theorem digits_mono (hi : i ≤ t) : digits i ≤ digits t :=
  Nat.succ_le_succ (Nat.log_mono_right hi)

theorem next_digits (hi : 0 < i) (ht : t ≤ 2*i) : digits t ≤ digits i + 1 := by
  refine (digits_mono ht).trans ?_
  have h : 2*i < 2^(digits i + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) i) (by decide)
  exact Nat.log_lt_of_lt_pow (by omega) h

theorem start_lb (g : ℕ) : g+1 ≤ start g := by
  induction g with
  | zero => exact le_rfl
  | succ g ih =>
    have he := digits_pos (start g)
    rw [start]
    omega

theorem start_mono : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro n
  have he := digits_pos (start n)
  rw [start]
  omega

theorem index_hits (hi : 0 < i) : start (index i) ≤ i :=
  Nat.findGreatest_spec (P := fun n => start n ≤ i) (m := 0) (Nat.zero_le _) hi

theorem past (h : start k ≤ i) : k < group i :=
  Nat.lt_succ_of_le (Nat.le_findGreatest (P := fun n => start n ≤ i)
    ((Nat.le_succ k).trans ((start_lb k).trans h)) h)

theorem next_strict (i : ℕ) : i < start (group i) :=
  lt_of_not_ge (fun he => lt_irrefl _ (past he))

theorem group_pos (i : ℕ) : 0 < group i := Nat.succ_pos _

theorem group_le (hi : 0 < i) : group i ≤ i :=
  (start_lb (index i)).trans (index_hits hi)

theorem group_mono (hi : 0 < i) (ht : i ≤ t) : group i ≤ group t :=
  past ((index_hits hi).trans ht)

theorem next_upper (hi : 0 < i) :
    start (group i) ≤ i + 1024 * digits i := by
  unfold group
  rw [start]
  exact Nat.add_le_add (index_hits hi) (Nat.mul_le_mul_left _ (digits_mono (index_hits hi)))

theorem live_width (hl : t ≤ i + live i) : group t ≤ group i + 1 := by
  by_contra! hn
  have hp : 0 < t := by
    by_contra! hz
    have h₀ := group_pos i
    rw [show t = 0 by omega,show group 0 = 1 from rfl] at hn
    omega
  have hh : start (group i + 1) ≤ t :=
    (start_mono.monotone (show group i + 1 ≤ index t by unfold group at hn ⊢; omega)).trans
      (index_hits hp)
  rw [start] at hh
  have h₀ := next_strict i
  have h₁ := digits_mono h₀.le
  unfold live at hl
  omega

theorem early_bound (hi : 0 < i) (hb : early i ≤ i) :
    start (group i + 2) ≤ i + early i := by
  have h₀ := next_upper hi
  have h₁ := digits_pos i
  unfold early at hb ⊢
  have h₂ := next_digits hi (t := start (group i)) (by omega)
  have h₃ : start (group i+1) ≤ 2*i := by rw [start]; omega
  have h₄ := next_digits hi h₃
  rw [start,start]
  rw [start] at h₄
  omega

theorem early_width (hi : 0 < i) (hb : early i ≤ i) (hh : h ≤ group i+1)
    (hl : group t ≤ h+1) : t-i ≤ early i := by
  have hn := next_strict t
  have h₀ := start_mono.monotone (show group t ≤ group i+2 by omega)
  have h₁ := early_bound hi hb
  omega

theorem growth_bound (hi : 0 < i) (ht : i ≤ t) :
    (group t - group i - 1)*(1024*digits i) ≤ t-i := by
  have hs (k : ℕ) : i + k*(1024*digits i) ≤ start (group i + k) := by
    induction k with
    | zero => simpa using (next_strict i).le
    | succ k ih =>
      have hu := digits_mono (show i ≤ start (group i + k) by omega)
      rw [show group i + (k+1) = group i + k + 1 by omega,start,Nat.succ_mul]
      omega
  have hm := group_mono hi ht
  by_cases he : group i = group t
  · simp [he]
  let k := group t - group i - 1
  have heq : group i + k = index t := by unfold k; unfold group at *; omega
  have hh := hs k
  rw [heq] at hh
  have hf := index_hits (hi.trans_le ht)
  exact Nat.le_sub_of_add_le' (hh.trans hf)

end
end Erdos1183.Near.Schedule
