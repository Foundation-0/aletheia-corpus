import Erdos1183.CleanChronology
import Erdos1183.CleanTransport

/-!
A finite correction schedule with varying table alphabets and a single
stored history. The next budget is required only on laws reachable by
earlier corrected draws. The update retains both the positive-support
trace and a posterior query inequality.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

structure Machine (α τ : Type*) (κ : ℕ → ℕ → Type*) (U : Finset Slot) where
  test : ∀ g : Slot, τ → Store α κ U → Test (κ g.1 g.2)
  rate : Slot → Set.Icc (0:ℝ) 1
  cost : Slot → ℝ
  fee : ∀ g : Slot, κ g.1 g.2 → ℝ
  stable : ∀ a b : Slot, (a = b ∨ Before a b) → ∀ j x v, test a j (record b x v) = test a j x

namespace Machine

variable {α τ : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  [Fintype α] [Fintype τ] [∀ t h, Fintype (κ t h)]
  (M : Machine α τ κ U) {g : Slot}

def ok (g : Slot) :=
  0 < M.cost g ∧ M.cost g ≤ 1/2 ∧
  (∀ x j, 0 < (M.test g j x).length ∧ M.cost g * (M.test g j x).length ≤ 1/2) ∧
  ∑ k, M.fee g k < 1

def cap (μ : Law (Store α κ U)) (g : Slot) :=
  ∀ k, Budget μ (M.rate g).2 (fun j x => (M.test g j x).atKey k)
    (M.cost g/4) (M.fee g k)

def safe (g : Slot) (x : Store α κ U) :=
  ∀ j, unwrap x.2 g.1 g.2 ∉ (M.test g j x).bad

def passes (g : Slot) := passing (M.rate g).2 (M.test g) (M.cost g)

def query (g : Slot) (μ ν : Law (Store α κ U)) :=
  ∀ (v : ℕ) (f : Store α κ U → ℝ), (∀ x, 0 ≤ f x) →
    (∀ x ∈ M.passes g, ∃ q : Finset (κ g.1 g.2), q.card ≤ v ∧
      Reads (κ := fun _ => Bool) q (fun y => f (record g x y))) →
    (1-∑ k, M.fee g k) * ν.E f ≤
      Real.exp (M.cost g*v) * μ.E (fun x =>
        (toss _ (M.rate g).2).E (fun y => f (record g x y)))

def draws (g : Slot) (μ ν : Law (Store α κ U)) :=
  (∀ z, 0 < ν.mass z → ∃ x y,
    0 < μ.mass x ∧ x ∈ M.passes g ∧ (∀ j, y ∉ (M.test g j x).bad) ∧
    record g x y = z) ∧ M.query g μ ν

theorem draw {μ : Law (Store α κ U)} (hok : M.ok g) (hc : M.cap μ g) :
    ∃ ν, M.draws g μ ν := by
  obtain ⟨ρ,hs,hq⟩ := correct (test := M.test g) hok.1 hok.2.1
    (fun x _ j => hok.2.2.1 x j) hc hok.2.2.2
  let put : Store α κ U × Column κ g → Store α κ U := fun z => record g z.1 z.2
  refine ⟨transport ρ put,?_,?_⟩
  · intro z hz
    obtain ⟨⟨x,y⟩,hp,he⟩ := transport_preimage hz
    obtain ⟨hm,hx,hy⟩ := hs x y hp
    exact ⟨x,y,hm,hx,hy,he⟩
  · intro v f hn hr
    rw [transport_E]
    exact hq v (fun z => f (put z)) (fun _ => hn _) hr

end Machine
end
end Erdos1183.Near.Schedule
