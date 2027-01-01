import Erdos1183.CleanEpochLocal

/-!
The list of all gate slots in one finite epoch. Slots at the same height
are drawn in order, including level zero. Only the entries in the plan
need to be stored. Exterior data are a separate, immutable seed.
-/
namespace Erdos1183.Near.Schedule
open Finset
open scoped Classical
noncomputable section

abbrev Slot := ℕ × ℕ

def Before (a b : Slot) := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

theorem Before.refl_false (a : Slot) : ¬ Before a a := by simp [Before]

theorem Before.ne {a b : Slot} (h : Before a b) : a ≠ b :=
  fun he => Before.refl_false _ (show Before b b from he ▸ h)

theorem Before.trans {a b c : Slot} (h : Before a b) (k : Before b c) :
    Before a c := by unfold Before at *; omega

def strip (t : ℕ) : List Slot := (List.range (group t+1)).map (fun h => (t,h))

def program (J : ℕ) : ℕ → List Slot
  | 0 => []
  | n+1 => strip J ++ program (J+1) n

variable {J n t h : ℕ} {a b : Slot}

theorem mem_strip : (t,h) ∈ strip J ↔ t = J ∧ h ≤ group t := by
  simp only [strip,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨k,hk,rfl,rfl⟩
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,hh⟩
    exact ⟨h,by omega,rfl,rfl⟩

theorem mem_program : (t,h) ∈ program J n ↔ J ≤ t ∧ t < J+n ∧ h ≤ group t := by
  induction n generalizing J with
  | zero => simp [program]; omega
  | succ n ih =>
    rw [program,List.mem_append,mem_strip,ih]
    omega

theorem strip_order (t : ℕ) : (strip t).Pairwise Before := by
  rw [strip,List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => Or.inr ⟨rfl,h⟩

theorem program_order (J n : ℕ) : (program J n).Pairwise Before := by
  induction n generalizing J with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [program,List.pairwise_append]
    refine ⟨strip_order _,ih _,?_⟩
    rintro ⟨u,v⟩ ha ⟨t,h⟩ hb
    have h₁ := (mem_strip.mp ha).1
    have h₂ := (mem_program.mp hb).1
    exact Or.inl (by dsimp; omega)

abbrev Deck (κ : ℕ → ℕ → Type*) := ∀ t h, κ t h → Bool

abbrev Packed (κ : ℕ → ℕ → Type*) (U : Finset Slot) :=
  ∀ g : U, κ g.val.1 g.val.2 → Bool

abbrev Store (α : Type*) (κ : ℕ → ℕ → Type*) (U : Finset Slot) :=
  α × Packed κ U

abbrev Column (κ : ℕ → ℕ → Type*) (g : Slot) := κ g.1 g.2 → Bool

variable {κ : ℕ → ℕ → Type*} {U : Finset Slot} {α : Type*}

def unwrap (x : Packed κ U) : Deck κ :=
  fun t h => if hg : (t,h) ∈ U then x ⟨(t,h),hg⟩ else fun _ => false

def record (a : Slot) (x : Store α κ U) (v : Column κ a) : Store α κ U :=
  (x.1,fun g => if he : a = g.val then he ▸ v else x.2 g)

theorem recorded {x : Store α κ U} (ha : a ∈ U) (v : Column κ a) :
    unwrap (record a x v).2 a.1 a.2 = v := by
  cases a
  simp [unwrap,record,ha]

theorem preserved {x : Store α κ U} (he : a ≠ b) (v : Column κ a) :
    unwrap (record a x v).2 b.1 b.2 = unwrap x.2 b.1 b.2 := by
  cases b
  simp [unwrap,record,he]

end
end Erdos1183.Near.Schedule
