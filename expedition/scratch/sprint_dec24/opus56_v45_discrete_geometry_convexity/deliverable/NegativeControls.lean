import DiscreteGeometryConvexity

/-!
# Negative controls

Each block states something false. `#guard_msgs` compares the error with the recorded one, so this file
elaborates without output exactly when Lean refuses all twelve claims. After each refused claim, a theorem
proves that the claim is false.
-/

open DiscreteGeometryConvexity

-- 1. Three points in the plane have a Radon partition.
/--
error: Tactic `decide` proved that the proposition
  2 + 2 ≤ 3
is false
-/
#guard_msgs in
theorem false1 (p : Fin 3 → Vec 2) : ∃ S : Fin 3 → Prop, (∃ j, S j) ∧ (∃ j, ¬ S j) ∧
    ∃ x, InHullOn p S x ∧ InHullOn p (fun j => ¬ S j) x := radon p (by decide)

theorem not1 : ¬ ∀ p : Fin 3 → Vec 2, ∃ S : Fin 3 → Prop, (∃ j, S j) ∧ (∃ j, ¬ S j) ∧
    ∃ x, InHullOn p S x ∧ InHullOn p (fun j => ¬ S j) x := fun h => by
  obtain ⟨S, _, _, hx⟩ := h (simplex 2)
  exact radon_sharp (S := S) (T := fun j => ¬ S j) (fun _ g => g.2 g.1) hx

-- 2. Three points in the plane are affinely dependent.
/--
error: Tactic `decide` proved that the proposition
  2 + 1 < 3
is false
-/
#guard_msgs in
theorem false2 (p : Fin 3 → Vec 2) : ∃ c, AffDep p c := exists_affDep p (by decide)

theorem not2 : ¬ ∀ p : Fin 3 → Vec 2, ∃ c, AffDep p c := fun h => affDep_sharp 2 (h _)

-- 3. The barycentre of a triangle is not in the hull of its three corners.
/--
error: Tactic `decide` proved that the proposition
  3 ≤ 2
is false
-/
#guard_msgs in
theorem false3 : ¬ InHull (fun i => simplex 2 (id i)) (barycentre 2) :=
  caratheodory_sharp (n := 3) (by decide) id

theorem not3 : InHull (fun i => simplex 2 (id i)) (barycentre 2) := ⟨_, barycentre_comb 2⟩

-- 4. Three convex sets in the plane that meet in pairs have a common point.
/--
error: Tactic `decide` proved that the proposition
  2 + 2 ≤ 3
is false
-/
#guard_msgs in
theorem false4 {C : Fin 3 → Vec 2 → Prop} (hC : ∀ i, Convex (C i)) (x : Fin 3 → Vec 2)
    (hx : ∀ j i, i ≠ j → C i (x j)) : ∃ z, ∀ i, C i z := helly_step (by decide) hC x hx

theorem not4 : ¬ ∀ (C : Fin 3 → Vec 2 → Prop), (∀ i, Convex (C i)) →
    (∀ j, ∃ x, ∀ i, i ≠ j → C i x) → ∃ z, ∀ i, C i z := fun h =>
  (helly_sharp 2).2.2 (h _ (helly_sharp 2).1 (helly_sharp 2).2.1)

-- 5. `x ≥ 0`, `x = -1` has the solution `x = 1`.
/--
error: Tactic `decide` proved that the proposition
  checkFarkasPrimal 1 1 1 [-1] [1] [[1]] = CheckResult.ok
is false
-/
#guard_msgs in
theorem false5 : Solvable 1 1 [-1] [[1]] :=
  farkasPrimal_sound (q := 1) (x := [1]) (by decide +kernel)

theorem not5 : ¬ Solvable 1 1 [-1] [[1]] := farkasDual_sound (y := [1]) (by decide +kernel)

-- 6. The point `(3, 3)` is a convex combination of the corners of a square with side two.
/--
error: Tactic `decide` proved that the proposition
  check { kind := 3, fields := [[2, 4, 1, 1], [3, 3], [2], [1], [0, 0], [2, 0], [2, 2], [0, 2]] } = CheckResult.ok
is false
-/
#guard_msgs in
theorem false6 : ValidCaratheodory 2 4 1 [3, 3] [[0, 0], [2, 0], [2, 2], [0, 2]] :=
  check_sound ⟨3, [[2, 4, 1, 1], [3, 3], [2], [1], [0, 0], [2, 0], [2, 2], [0, 2]]⟩ (by decide +kernel)

theorem not6 : ¬ ValidCaratheodory 2 4 1 [3, 3] [[0, 0], [2, 0], [2, 2], [0, 2]] := by
  rintro ⟨n, _, f, _, r, hr⟩
  exact check_sound ⟨8, [[2, 4, 1, 4], [1, 1], [3, 3], [0, 0], [2, 0], [2, 2], [0, 2]]⟩ (by decide +kernel)
    ⟨_, push_convComb f hr⟩

-- 7. The largest `x` with `0 ≤ x ≤ 1` is `0`.
/--
error: Tactic `decide` proved that the proposition
  check { kind := 9, fields := [[1, 1, 1, 1], [1], [1], [0], [1], [1]] } = CheckResult.ok
is false
-/
#guard_msgs in
theorem false7 : ValidLP 1 1 1 1 [1] [1] [0] [1] [[1]] :=
  check_sound ⟨9, [[1, 1, 1, 1], [1], [1], [0], [1], [1]]⟩ (by decide +kernel)

theorem not7 : ¬ ValidLP 1 1 1 1 [1] [1] [0] [1] [[1]] := by
  rintro ⟨⟨_, h⟩, _⟩
  obtain ⟨⟨h1, _⟩, _⟩ : ValidLP 1 1 1 1 [1] [1] [1] [1] [[1]] :=
    check_sound ⟨9, [[1, 1, 1, 1], [1], [1], [1], [1], [1]]⟩ (by decide +kernel)
  exact absurd (h _ h1) (by decide +kernel)

-- 8. The triangle `(0,0)`, `(2,0)`, `(0,1)` has only its corners as lattice points.
/--
error: Tactic `decide` proved that the proposition
  (orient { x := 0, y := 0 } { x := 2, y := 0 } { x := 0, y := 1 }).natAbs = 1
is false
-/
#guard_msgs in
theorem false8 : Elementary ⟨0, 0⟩ ⟨2, 0⟩ ⟨0, 1⟩ := (elementary_iff (by decide)).2 (by decide)

theorem not8 : ¬ Elementary ⟨0, 0⟩ ⟨2, 0⟩ ⟨0, 1⟩ := fun h =>
  absurd ((elementary_iff (by decide)).1 h) (by decide)

-- 9. Pick's formula without the correction term `-2`.
/--
error: Tactic `decide` proved that the proposition
  shoelace [{ x := 0, y := 0 }, { x := 1, y := 0 }, { x := 1, y := 1 }, { x := 0, y := 1 }] = 2 * 0 + 4
is false
-/
#guard_msgs in
theorem false9 : shoelace [⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩] = 2 * 0 + 4 := by decide

theorem not9 {bd int : List Pt} {ts : List Tri} (h : Region bd int ts) :
    shoelace bd ≠ 2 * int.length + bd.length := by rw [h.pick]; omega

-- 10. Reeve's tetrahedra for `r = 1` and `r = 2` have the same volume.
/--
error: Tactic `decide` proved that the proposition
  vol6 (reeve 2) = vol6 (reeve 1)
is false
-/
#guard_msgs in
theorem false10 : vol6 (reeve 2) = vol6 (reeve 1) := by decide +kernel

theorem not10 : HasCounts (reeve 1) 0 4 ∧ HasCounts (reeve 2) 0 4 ∧ vol6 (reeve 2) ≠ vol6 (reeve 1) :=
  ⟨reeve_counts (by decide), reeve_counts (by decide), by rw [vol6_reeve, vol6_reeve]; decide⟩

-- 11. The map `(x, y) ↦ (2 x, y)` keeps areas.
/--
error: Tactic `decide` proved that the proposition
  2 * 1 - 0 * 0 = 1
is false
-/
#guard_msgs in
theorem false11 (a b c : Pt) : orient (affineMap 2 0 0 1 0 0 a) (affineMap 2 0 0 1 0 0 b) (affineMap 2 0 0 1 0 0 c)
    = orient a b c := orient_unimodular (by decide) 0 0 a b c

theorem not11 : ¬ ∀ a b c : Pt, orient (affineMap 2 0 0 1 0 0 a) (affineMap 2 0 0 1 0 0 b)
    (affineMap 2 0 0 1 0 0 c) = orient a b c := fun h =>
  absurd (h ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩) (by decide)

-- 12. The triangle `(0,0)`, `(2,0)`, `(0,2)` contains all corners of the square with side two.
/--
error: Tactic `decide` proved that the proposition
  check { kind := 14, fields := [[4, 3, 4], [0, 1, 2], [0, 0], [2, 0], [0, 2], [2, 2]] } = CheckResult.ok
is false
-/
#guard_msgs in
theorem false12 : ValidHull 4 3 4 [0, 1, 2] [[0, 0], [2, 0], [0, 2], [2, 2]] :=
  check_sound ⟨14, [[4, 3, 4], [0, 1, 2], [0, 0], [2, 0], [0, 2], [2, 2]]⟩ (by decide +kernel)

theorem not12 : ¬ ValidHull 4 3 4 [0, 1, 2] [[0, 0], [2, 0], [0, 2], [2, 2]] := by
  rintro ⟨h, _⟩
  have h1 : InHull (fun j : Fin 4 => (ptAt [[0, 0], [2, 0], [0, 2], [2, 2]] j.1).toVec) (Pt.toVec ⟨2, 2⟩) :=
    ⟨fun j => delta j 3, fun j => by
        show 0 ≤ delta j 3
        unfold delta; split <;> decide,
      by rw [sum_single 3 _ fun i hi => delta_ne hi, delta_self], fun k => by
        rw [sum_congr fun j => Rat.mul_comm _ _, sum_delta]; rfl⟩
  have h2 := (h _).2.1 h1 1
  exact absurd h2 (by decide +kernel)
