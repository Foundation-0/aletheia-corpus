import HarnessLisp.RelayMinimum
import HarnessLisp.RelayBudget

namespace HarnessLisp.Relay
open Unmarked Recovery RichTree

variable {M : System} {n w k : Nat}

theorem bounds (b : Budget M n w k) : 1 ≤ n ∧ 3 ≤ w ∧ 1 ≤ k := by
  obtain ⟨_, ⟨seed, gen⟩, work, route⟩ := b
  exact ⟨(Width.rank_one work).2 n seed gen, Width.bound (universal route) work, bound route⟩

theorem budget_iff : Budget M 1 3 1 ↔ Optimal M := by
  constructor
  · exact fun b => optimum.mpr ⟨b.1, b.2.2.2⟩
  · intro h
    obtain ⟨sw, route⟩ := optimum.mp h
    obtain ⟨_, _, work, a, gen⟩ := internal h
    exact ⟨sw, ⟨_, gen⟩, work.1, route⟩

theorem joint : Budget T 1 3 1 ∧
    ∀ (N : System) i j l, Budget N i j l → 1 ≤ i ∧ 3 ≤ j ∧ 1 ≤ l :=
  ⟨budget_iff.mpr least.1, fun _ _ _ _ b => bounds b⟩

/-- An extremal machine is unique up to an isomorphism of the entire
    stateful call relation. There is no claim of a unique isomorphism. -/
theorem joint_iff : JointMinimum M ↔ Nonempty (Iso M T) := by
  rw [← characterization]
  constructor
  · rintro ⟨n, w, k, b, best⟩
    have hi := (best T 1 3 1 joint.1).2.2
    have eq := Nat.le_antisymm hi (bounds b).2.2
    exact optimum.mpr ⟨b.1, eq ▸ b.2.2.2⟩
  · exact fun h => ⟨1, 3, 1, budget_iff.mpr h, joint.2⟩

end HarnessLisp.Relay
