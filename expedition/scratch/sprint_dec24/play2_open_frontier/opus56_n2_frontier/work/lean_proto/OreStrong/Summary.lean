import OreStrong.Extremal

/-!
# Summary

* `χ'_s(K_{p,q}) = pq` for all `p, q` (sharpness of Adnan–Wang Conjecture 1.1).
* For Ore-degree `θ = 7`, three graphs attain `χ'_s = 12 = ⌊7²/4⌋`: `K_{3,4}` and the two
  14-vertex blow-ups of the 8-cycle with weights `(1,2,3,1,1,2,3,1)` and `(2,2,2,1,2,2,2,1)`.
  The blow-ups have two non-conflicting edges, so they are not complete bipartite.
* For every `θ` from 4 to 10 an 8-cycle blow-up attains `⌊θ²/4⌋`.
-/

namespace OreStrong

theorem summary :
    (∀ p q k, StrongColorable (complete p q) k ↔ p * q ≤ k) ∧
    Extremal (complete 3 4) (completeSide 3) 7 ∧
    Extremal (lift 1 2 3 1) (liftSide 1 2 3 1) 7 ∧
    Extremal (lift 2 2 2 1) (liftSide 2 2 2 1) 7 ∧
    (lift 1 2 3 1).length = 24 ∧ HasFreePair (lift 1 2 3 1) ∧
    Extremal (lift 1 1 1 1) (liftSide 1 1 1 1) 4 ∧
    Extremal (lift 1 1 2 1) (liftSide 1 1 2 1) 5 ∧
    Extremal (lift 1 2 2 1) (liftSide 1 2 2 1) 6 ∧
    Extremal (lift 2 2 2 2) (liftSide 2 2 2 2) 8 ∧
    Extremal (lift 1 3 3 2) (liftSide 1 3 3 2) 9 ∧
    Extremal (lift 2 3 3 2) (liftSide 2 3 3 2) 10 :=
  ⟨complete_exact, K34_extremal, lift7_extremal, lift7b_extremal, lift7_size, lift7_free,
   lift4_extremal, lift5_extremal, lift6_extremal, lift8_extremal, lift9_extremal,
   lift10_extremal⟩

end OreStrong
