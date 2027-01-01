import Erdos1183.WorldCover
import Erdos1183.CleanThrough

/-! A prefix mask is a single block of required true bits after
conditioning on the retained supermask decisions. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {α : Type} [Fintype α] {R : α → Record} {μ ν : Law α} {c d : ℝ}
variable {e p : ℕ}
namespace Scan
variable {ι Y Ξ : Type*} {H I : Finset ℕ} {g u x y : ℕ}
    {v : ι} {a : Y} {p : Pins ι Y} {r : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {w : ℕ → Bool}

variable [DecidableEq ι]

def gates (p : Pins ι Y) (u l x : ℕ) : Finset ι :=
  (range (l+1)).image fun k => p.trial u k x

def path (p : Pins ι Y) (u l x : ℕ) := p.bits u x ∪ gates p u l x

theorem in_gates (h : v ∈ gates p u l x) :
    ∃ k ≤ l, p.trial u k x = v := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  exact ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),rfl⟩

variable (hd : p.Decoded P S A B D U U r a b read)
    (hv : p.Valid P S A B D U U) (hx : x ∈ S)
    (hi : B ≤ u) (ht : u < U) (hl : l ≤ group u)
include hx hi ht hl

include hd in
theorem ticket (hm : (read f).mask P u x l = true) :
    a ∈ p.hit x u ∧ f ∈ passes (path p u l x) := by
  have hs := Record.mask_super _ hm
  rw [hd.cover _ _ hi ht _ hx,Pins.admits,decide_eq_true_eq] at hs
  refine ⟨hs.1,?_⟩
  intro v hv
  rcases mem_union.mp hv with he|he
  · exact hs.2 v he
  obtain ⟨k,hk,rfl⟩ := in_gates he
  rw [← hd.trial f _ hi ht _ (hk.trans hl) _ hx]
  exact Record.mask_trial _ hm hk

include hv in
theorem home (i : ℕ) (he : v ∈ path p u l x) :
    P.refined i (p.home v) = P.refined i x := by
  rcases mem_union.mp he with h|h
  · exact P.phase.plus i (u := epoch P.B u) (l := 0) (hv.masks.tag u hi ht x hx v h).2
  obtain ⟨k,hk,rfl⟩ := in_gates h
  exact P.phase.plus i (u := u) (l := k) (hv.trials.tag u hi ht _ (hk.trans hl) x hx).2

include hv in
theorem apart : Disjoint (p.bits u x) (gates p u l x) := by
  apply disjoint_left.mpr
  intro v he hm
  obtain ⟨k,hk,rfl⟩ := in_gates hm
  have hg := (hv.masks.tag u hi ht x hx _ he).1.symm.trans
    (hv.trials.tag u hi ht k (hk.trans hl) x hx).1
  contradiction

include hv hd in
theorem price (hu : 16 ≤ u) :
    (∏ v ∈ path p u l x, (b v).1) * p.cost x u ≤ density (budget u) u l := by
  have hin : Set.InjOn (fun k => p.trial u k x) ↑(range (l+1)) := by
    intro k hk j hj he
    have ha := (hv.trials.tag u hi ht k ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hl) x hx).1
    change p.trial u k x = p.trial u j x at he
    rw [he,(hv.trials.tag u hi ht j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hl) x hx).1] at ha
    exact (Field.trial.inj ha).2.symm
  have hh : (∏ v ∈ gates p u l x, (b v).1) = density (budget u) u l / Zrate (epoch P.B u) := by
    rw [gates,prod_image hin,← gate_product hu hl]
    exact prod_congr rfl fun k hk => hd.rate _ hi ht _ ((Nat.le_of_lt_succ
      (mem_range.mp hk)).trans hl) _ hx
  rw [path,prod_union (apart hv hx hi ht hl),hh,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (hd.price u hi ht x hx).le
    (div_nonneg (all_density_nn (Nat.cast_nonneg _) _ _) (Zrate_pos _).le)).trans_eq ?_
  exact mul_div_cancel₀ _ (Zrate_pos _).ne'

end Scan
end World
end
end Erdos1183
