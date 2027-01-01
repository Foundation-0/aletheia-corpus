import HarnessLisp.Relay
import HarnessLisp.UniversalHarness
import HarnessLisp.DataFlow
import HarnessLisp.Isomorphism

/-! The cost counts possible values of the external tag. A machine
    with no finite solution has no finite minimum. The comparison
    class asks only for effective evaluation and effective composition
    with each fixed suffix, in some lossless numbering. -/
namespace HarnessLisp.Relay
open Unmarked DataFlow Recovery RichTree

/-- The transformation for a fixed suffix need not be supplied
    uniformly in that suffix. No native code is distinguished. -/
def Post (R : Run) : Prop :=
  ∀ q, ∃ f, Total f ∧ ∀ p s x z v, R s (f p) x z v ↔
    ∃ y t, R s p x y t ∧ R t q y z v

def Software (M : System) : Prop :=
  ∃ a : DataModel.Format M, DataInternal.Computed a.run ∧ Post a.run

def Feasible (M : System) (k : Nat) : Prop :=
  ∃ d, Reads M d ∧ Routes M d k

def Minimum (M : System) (k : Nat) : Prop :=
  Feasible M k ∧ ∀ j, Feasible M j → k ≤ j

/-- Global optimality compares every competing machine, reading
    and choice of routes. It includes no reference to an optimal cost. -/
def Optimal (M : System) : Prop :=
  Software M ∧ ∃ k, Feasible M k ∧ ∀ N : System, Software N → ∀ j, Feasible N j → k ≤ j

variable {M N : System} {k : Nat}

theorem bound (h : Feasible M k) : 1 ≤ k := by
  obtain ⟨_, read, routes⟩ := h
  exact positive read routes

theorem universal (h : Feasible M k) : Width.Universal M := h.imp fun _ a => a.1

private theorem pull (f : Iso M N) (h : Feasible N k) : Feasible M k := by
  obtain ⟨d, ⟨onto, laws⟩, send, recv, hit⟩ := h
  refine ⟨fun x => d (f.toHom.code x), ⟨?_, ?_⟩, fun i => f.invHom.code (send i),
    fun i => f.invHom.code (recv i), ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := onto z
    exact ⟨f.invHom.code x, congrArg d (f.rightX x)⟩
  · intro b
    obtain ⟨p, law⟩ := laws b
    refine ⟨f.invHom.code p, fun s x z => ?_⟩
    rw [law (f.toHom.state s)]
    constructor
    · rintro ⟨y, t, call, rfl⟩
      exact ⟨_, _, by simpa only [f.leftS, f.leftX] using f.invHom.run call,
        congrArg d (f.rightX y)⟩
    · rintro ⟨_, _, call, rfl⟩
      exact ⟨_, _, by simpa only [f.rightX] using f.toHom.run call, rfl⟩
  · intro s x
    obtain ⟨i, y, t, run, restore⟩ := hit (f.toHom.state s) (f.toHom.code x)
    refine ⟨i, f.invHom.code y, f.invHom.state t,
      by simpa only [f.leftS, f.leftX] using f.invHom.run run, ?_⟩
    intro u z eq
    simp only [f.rightX] at eq
    simpa only [f.leftS, f.leftX] using
      f.invHom.run (restore (f.toHom.state u) (f.toHom.code z) eq)

theorem invariant (f : Iso M N) : Feasible M k ↔ Feasible N k :=
  ⟨pull ⟨f.invHom, f.toHom, f.rightX, f.leftX, f.rightS, f.leftS⟩, pull f⟩

theorem minimum_iff (f : Iso M N) : Minimum M k ↔ Minimum N k :=
  ⟨fun h => ⟨(invariant f).mp h.1, fun _ q => h.2 _ ((invariant f).mpr q)⟩,
   fun h => ⟨(invariant f).mpr h.1, fun _ q => h.2 _ ((invariant f).mp q)⟩⟩

end HarnessLisp.Relay
