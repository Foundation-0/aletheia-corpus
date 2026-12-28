import OrderLatticeCombinatorics

/-!
# Negative controls

Each block states something false or uses a theorem outside its hypotheses. `#guard_msgs` compares
the error with the recorded one, so this file elaborates without output exactly when Lean refuses
all of them. The last block is a true statement of the same form as the first one.
-/

open OrderLatticeCombinatorics

-- 1. Negation on the two-element lattice has a fixed point.
/--
error: Tactic `decide` proved that the proposition
  ∃ b, (!b) = b
is false
-/
#guard_msgs in
theorem false1 : ∃ b : Bool, (!b) = b := by decide

-- 2. The diamond satisfies the distributive law at its three middle elements.
/--
error: Tactic `decide` proved that the proposition
  M3.a.meet (M3.b.join M3.c) = (M3.a.meet M3.b).join (M3.a.meet M3.c)
is false
-/
#guard_msgs in
theorem false2 : M3.meet .a (M3.join .b .c) = M3.join (M3.meet .a .b) (M3.meet .a .c) := by decide

-- 3. The pentagon satisfies the modular law.
/--
error: Tactic `decide` proved that the proposition
  N5.a.join (N5.c.meet N5.b) = (N5.a.join N5.c).meet N5.b
is false
-/
#guard_msgs in
theorem false3 : N5.join .a (N5.meet .c .b) = N5.meet (N5.join .a .c) .b := by decide

-- 4. The diamond is small enough for the four-element theorem.
/--
error: Tactic `decide` proved that the proposition
  size M3 ≤ 4
is false
-/
#guard_msgs in
theorem false4 : IsDistributive M3 := distributive_of_size_le_four (by decide)

-- 5. The sets `{0}`, `{1}`, `{0, 1}` form an antichain.
/--
error: Tactic `decide` proved that the proposition
  check { kind := 8, fields := [[2, 4], [1, 2, 3]] } = CheckResult.ok
is false
-/
#guard_msgs in
theorem false5 : check ⟨8, [[2, 4], [1, 2, 3]]⟩ = .ok := by decide +kernel

-- 6. The four-element cycle passes as an odd cycle.
/--
error: Tactic `decide` proved that the proposition
  check { kind := 11, fields := [[4, 2], [0, 2], [1, 3], [0, 2]] } = CheckResult.ok
is false
-/
#guard_msgs in
theorem false6 : check ⟨11, [[4, 2], [0, 2], [1, 3], [0, 2]]⟩ = .ok := by decide +kernel

-- 7. The five-cycle has a cover with two vertices.
/--
error: Tactic `decide` proved that the proposition
  check { kind := 11, fields := [[5, 2], [0, 2], [1, 3], [0, 2]] } = CheckResult.ok
is false
-/
#guard_msgs in
theorem false7 : check ⟨11, [[5, 2], [0, 2], [1, 3], [0, 2]]⟩ = .ok := by decide +kernel

-- 8. An antichain of subsets of a four-element set can have seven members.
/--
error: Tactic `decide` proved that the proposition
  7 ≤ choose 4 2
is false
-/
#guard_msgs in
theorem false8 : 7 ≤ choose 4 2 := by decide

-- 9. Soundness gives nothing for a refused certificate.
/--
error: Tactic `decide` proved that the proposition
  check { kind := 3, fields := [[2, 0, 1], [1, 1, 0, 1], [0, 1]] } = CheckResult.ok
is false
-/
#guard_msgs in
theorem false9 : Valid ⟨3, [[2, 0, 1], [1, 1, 0, 1], [0, 1]]⟩ := check_sound _ (by decide +kernel)

-- The five-cycle certificate with a cover of three vertices is accepted.
#guard_msgs in
theorem true1 : check ⟨11, [[5, 2], [0, 2], [1, 3], [0, 2, 4]]⟩ = .ok := by decide +kernel
