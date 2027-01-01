import Erdos1183.CleanJointBackground

/-! For each site read the last trial of its own band, and the
trial at that same level for every subsequent height. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
namespace Barrier
variable {A B D U V g x y : ℕ} {S' L H I : Finset ℕ}
    {ι Y Ξ : Type*} {v : ι} {a : Y} {p : Pins ι Y} {r s : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {α : Type} [Fintype α] {R : α → Record} {μ : Law α}
    {c d' : ℝ} {w o q : Bool} {z : Cut}

structure Zone (P : World) (S H : Finset ℕ) (A B D U i g : ℕ) : Prop
    extends Scan.Span P i g A B D where
  young : i < U
  site : H ⊆ S
  apart : Set.InjOn (P.phase.name i (group i)) ↑H
  large : Large i

def gateFee (i : ℕ) := rate i (group i) (group i)

theorem fee_bounds (h : Large i) : gateFee i ∈ Set.Icc (0:ℝ) (1/2) :=
  ⟨(rate_bounds h.sixteen _ _).1.le,(rate_bounds h.sixteen _ _).2⟩

theorem fee_eq (i J : ℕ) (R : ℝ) : gate J i R (group i) = gateFee i := by
  unfold gateFee
  cases hh : group i with
  | zero => exact False.elim ((group_pos _).ne' hh)
  | succ k => simp [gate,hh]

variable [DecidableEq ι]

def firstCoin (p : Pins ι Y) (i x : ℕ) := p.trial i (group i) x

def later (p : Pins ι Y) (i U x : ℕ) :=
  (range (U-(i+1))).image fun j => p.trial (i+(j+1)) (group i) x

def coins (p : Pins ι Y) (i U x : ℕ) :=
  {firstCoin p i x} ∪ later p i U x

theorem later_iff : v ∈ later p i U x ↔
    ∃ t, i < t ∧ t < U ∧ p.trial t (group i) x = v := by
  rw [later,mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have := mem_range.mp hj
    exact ⟨i+(j+1),by omega,by omega,rfl⟩
  rintro ⟨t,hh,ht,rfl⟩
  exact ⟨t-(i+1),mem_range.mpr (by omega),by rw [show i+(t-(i+1)+1)=t by omega]⟩

namespace Zone
variable (h : Zone P S H A B D U i g) (hv : p.Valid P S A B D U U)
    (hx : x ∈ H)
include h hv hx

theorem tag (hv' : v ∈ coins p i U x) :
    ∃ t, i ≤ t ∧ t < U ∧ p.field v = .trial t (group i) ∧
      P.phase.name i (group i) (p.home v) = P.phase.name i (group i) x := by
  obtain ⟨t,hi,ht,rfl⟩ : ∃ t, i ≤ t ∧ t < U ∧ p.trial t (group i) x = v := by
    rcases mem_union.mp hv' with hz|hz
    · exact ⟨i,le_rfl,h.young,(mem_singleton.mp hz).symm⟩
    obtain ⟨t,h₁,h₂,h₃⟩ := later_iff.mp hz
    exact ⟨t,h₁.le,h₂,h₃⟩
  obtain ⟨hf,hh⟩ := hv.trials.tag _ (h.early.trans hi) ht _
    (group_mono h.large.1 hi) _ (h.site hx)
  exact ⟨t,hi,ht,hf,P.phase.lower hi le_rfl hh⟩

omit hx in
theorem separate : Separate H (coins p i U) := by
  intro x hx y hy hn
  apply disjoint_left.mpr
  intro v hvx hvy
  obtain ⟨_,_,_,_,hx'⟩ := h.tag hv hx hvx
  obtain ⟨_,_,_,_,hy'⟩ := h.tag hv hy hvy
  exact hn (h.apart hx hy (hx'.symm.trans hy'))

theorem first_only : firstCoin p i x ∉ later p i U x := by
  intro hn
  obtain ⟨t,hi,ht,hf⟩ := later_iff.mp hn
  have he := (hv.trials.tag _ (h.early.trans hi.le) ht _
    (group_mono h.large.1 hi.le) _ (h.site hx)).1
  rw [hf,firstCoin,(hv.trials.tag _ h.early h.young _ le_rfl _ (h.site hx)).1] at he
  exact hi.ne (Field.trial.inj he).1

variable (hd : p.Decoded P S A B D U U r a b read)
include hd
omit hv in
theorem start_value : gateFee i = (b (firstCoin p i x)).1 :=
  ((hd.rate _ h.early h.young _ le_rfl _ (h.site hx)).trans (fee_eq ..)).symm

omit hv in
theorem later_value : ∑ v ∈ later p i U x, (b v).1 ≤ 1/2 := by
  unfold later
  refine (sum_image_le_of_nonneg (fun v _ => (b v).2.1)).trans ?_
  refine le_trans ?_ ((h.large.total_hits (Nat.le_succ (group i)) (U-(i+1))).trans (by norm_num :
    (1:ℝ)/256 ≤ 1/2))
  apply sum_le_sum
  intro j hj
  have hi : i ≤ i+(j+1) := by omega
  have ht : i+(j+1) < U := by have := mem_range.mp hj; omega
  rw [hd.rate _ (h.early.trans hi) ht _ (group_mono h.large.1 hi) _ (h.site hx)]
  generalize hh : group i = k
  cases k with
  | zero => exact False.elim ((group_pos _).ne' hh)
  | succ k => exact le_rfl
end Zone
end Barrier
end World
end
end Erdos1183
