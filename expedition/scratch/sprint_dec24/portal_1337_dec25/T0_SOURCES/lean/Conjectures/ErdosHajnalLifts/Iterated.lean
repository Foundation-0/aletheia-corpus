import Conjectures.ErdosHajnalLifts.RealGoal
import Conjectures.ErdosHajnalLifts.Compact
import Conjectures.ErdosHajnalLifts.Restrict

/-!
# The iterated ordinary lift theorem
-/

namespace EHLifts

/-- **Iterated lift theorem.** For every finite graph `H` there is `N` such that after `N`
successive ordinary two-labeled lifts of any nonempty graph, the final graph contains an induced
copy of `H`, whatever optional edges are chosen at each stage. -/
theorem iterated_lift_theorem {W : Type} [Fintype W] (H : SimpleGraph W) :
    ∃ N : ℕ, ∀ (V0 : Type) (G : ∀ n, SimpleGraph (Vt V0 n)), Nonempty V0 →
      (∀ n, n < N → IsLift (G n) (G (n + 1))) → ContainsInduced (G N) H := by
  obtain ⟨N, hN⟩ := uniform_bound (V0 := Unit) (W := W) (fun {_} => IsLift)
    (fun G G' h => ⟨zEmb h.1⟩) H (⊥ : SimpleGraph Unit)
    (fun G _ hG => infinite_contains hG H)
  refine ⟨N, fun V0 G hne hG => ?_⟩
  obtain ⟨v0⟩ := hne
  let e : (⊥ : SimpleGraph Unit) ↪g G 0 :=
    { toFun := fun _ => v0
      inj' := fun _ _ _ => rfl
      map_rel_iff' := by
        intro a b
        exact ⟨fun h => absurd h ((G 0).loopless.irrefl _), fun h => absurd h (by simp)⟩ }
  exact transfer (fun {_} => IsLift) (fun G G' f hf h => h.comap f hf) (⊥ : SimpleGraph Unit)
    H N hN G e hG

end EHLifts
