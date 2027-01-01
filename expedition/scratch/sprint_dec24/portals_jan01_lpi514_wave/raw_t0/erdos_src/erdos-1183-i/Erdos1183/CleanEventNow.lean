import Erdos1183.CleanEvent
import Erdos1183.CleanCurrent
import Erdos1183.CleanReplica

/-!
A current copy pays a repeated opening row outright. At later
heights it pays the fine count once all observed prefixes have
enough old hits. No conditioning on success at this gate is used.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {J i t h s : ℕ} {A : ℕ → ℝ} {κ : ℕ → ℕ → Type*}
  {p : Epoch s κ} {z : Word s} {ι : Type*}

def presentLoss (R : ℝ) (i t : ℕ) := if i = t then coarseLoss R i else fineLoss R i

theorem Epoch.now_price [∀ t h, Fintype (κ t h)]
    (v : Scale J i s (A i)) (ht : t ≤ i^2) (hh : h ≤ group t)
    (hk : Double (p.key t h)) (hb : p.Failed J i (A i) z t h) :
    (p.compiled J i (A i) z t h).demand (drawRate J A (t,h)).2 ≤
      Real.exp (-presentLoss (A i) i t) := by
  rcases hb.starts.eq_or_lt with he|he
  · subst t
    rw [presentLoss,ite_eq_left rfl]
    exact start_price v hh hk
  rw [presentLoss,ite_eq_right he.ne]
  generalize hd : t-(i+1) = d
  have he' : t = i+(d+1) := by omega
  subst t
  exact later_price v (by omega) hk hb

namespace Event
variable {r : Event s ι κ}

def test (r : Event s ι κ) (x : ι → Bool) :=
  (r.sample x).compiled r.J r.i r.R (r.target x) r.t r.h

variable [DecidableEq ι]

structure Copy (r : Event s ι κ) (p : Bank ι) (old : Finset ι) where
  tag : κ r.t r.h → ι
  injective : Function.Injective tag
  rate : ∀ k, (p (tag k)).1 = (drawRate r.J r.A (r.t,r.h)).1
  exterior : Finset ι
  reads : Reads (κ := fun _ => Bool) exterior r.test
  fresh : ∀ k, tag k ∉ old
  privateTrial : ∀ k, tag k ∉ exterior
  double : ∀ x ∈ r.bad, Double ((r.sample x).key r.t r.h)
  current : ∀ x ∈ r.bad, (r.sample x).table r.t r.h = x ∘ tag

variable [Fintype ι] [∀ t h, Fintype (κ t h)]
  {bank : Bank ι} {old : Finset ι} {f : (ι → Bool) → ℝ}

theorem Copy.price (a : r.Copy bank old) (hf : Reads (κ := fun _ => Bool) old f)
    (hn : ∀ x, 0 ≤ f x) :
    bank.law.E (fun x => f x * ind r.bad x) ≤
      Real.exp (-presentLoss r.R r.i r.t) * bank.law.E f := by
  have h (S : Finset ι) (hs : ∀ k, a.tag k ∉ S) : Disjoint S (univ.image a.tag) := by
    rw [disjoint_left]
    intro u hu he
    obtain ⟨k,_,rfl⟩ := mem_image.mp he
    exact hs k hu
  refine Bank.current_test (drawRate r.J r.A (r.t,r.h)).2 a.injective a.rate hf hn
    (h _ a.fresh) a.reads (h _ a.privateTrial) (Real.exp_pos _).le ?_
  intro x hx
  refine ⟨Epoch.now_price r.scale r.upper r.slot (a.double x hx) (r.failed x hx),?_⟩
  rw [← a.current x hx]
  exact r.failed x hx

end Event
end
end Erdos1183.Near.Schedule
