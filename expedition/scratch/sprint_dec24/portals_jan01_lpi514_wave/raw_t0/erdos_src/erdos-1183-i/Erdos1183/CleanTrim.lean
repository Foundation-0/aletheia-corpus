import Erdos1183.CleanBankPrice

/-!
At each gate one can charge a single representative for all rows
with equal rejection predicates on the permitted seed support.
Which representatives are used can change at every column.
-/
namespace Erdos1183.Near.Schedule.Machine
open Finset Law
open scoped Classical
noncomputable section

variable {α τ : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  {m : Machine α τ κ U} {W : Set α} {g : Slot} {x : Store α κ U}

def inspect (m : Machine α τ κ U) (W : Set α) (g : Slot) (j : τ)
    (x : {x : Store α κ U // x.1 ∈ W}) := (m.test g j x.val).bad

def representative (m : Machine α τ κ U) (W : Set α) (g : Slot)
    (v : Set.range (m.inspect W g)) : τ := v.property.choose

def name (m : Machine α τ κ U) (W : Set α) (g : Slot) (j : τ) : τ :=
  m.representative W g ⟨m.inspect W g j,j,rfl⟩

def keep (m : Machine α τ κ U) (W : Set α) (g : Slot) (j : τ) :=
  m.name W g j = j

theorem name_eq {j k : τ} (h : m.inspect W g j = m.inspect W g k) :
    m.name W g j = m.name W g k :=
  congrArg (m.representative W g) (Subtype.ext h)

theorem inspect_name (j : τ) : m.inspect W g (m.name W g j) = m.inspect W g j := by
  let v : Set.range (m.inspect W g) := ⟨m.inspect W g j,j,rfl⟩
  exact v.property.choose_spec

theorem kept (j : τ) : m.keep W g (m.name W g j) := name_eq (inspect_name j)

theorem unique {j k : τ} (hj : m.keep W g j) (hk : m.keep W g k)
    (he : ∀ x : Store α κ U, x.1 ∈ W → (m.test g j x).bad = (m.test g k x).bad) :
    j = k := by
  have hi : m.inspect W g j = m.inspect W g k := funext fun x => he x.val x.property
  exact Eq.trans (Eq.symm hj) ((name_eq hi).trans hk)

def trim (m : Machine α τ κ U) (W : Set α) : Machine α τ κ U where
  test g j x := (m.test g j x).active (m.keep W g j)
  rate := m.rate
  cost := m.cost
  fee := m.fee
  stable a b ha j x v := by rw [m.stable a b ha]

theorem trim_safe (hx : x.1 ∈ W) (hs : (m.trim W).safe g x) : m.safe g x := by
  intro j hj
  have he : (m.test g (m.name W g j) x).bad = (m.test g j x).bad :=
    congrFun (inspect_name j) ⟨x,hx⟩
  rw [← he] at hj
  exact hs (m.name W g j) ⟨kept _,hj⟩

variable [∀ t h, Fintype (κ t h)]

theorem trim_ok (h : m.ok g) (W : Set α) : (m.trim W).ok g := h

end
end Erdos1183.Near.Schedule.Machine
