import ExtremalRamsey

/-!
# Negative controls

Each block states something false or uses a theorem outside its hypotheses. `#guard_msgs` compares
the error with the recorded one, so this file elaborates without output exactly when Lean refuses
all of them. The last two blocks are true statements of the same form.
-/

open ExtremalRamsey

-- 1. The Turán graph `T(5, 2)` has seven edges.
/--
error: Tactic `decide` proved that the proposition
  (degSum 5 fun i j => i % 2 != j % 2) = 2 * 7
is false
-/
#guard_msgs in
theorem false1 : degSum 5 (fun i j => i % 2 != j % 2) = 2 * 7 := by decide +kernel

-- 2. The differences of the graph on 13 vertices are non-squares.
/--
error: Tactic `decide` proved that the proposition
  ∀ (d : Fin 13), ↑d ∈ [1, 5, 8, 12] → ¬∃ z, ↑z * ↑z % 13 = ↑d
is false
-/
#guard_msgs in
theorem false2 : ∀ d : Fin 13, d.1 ∈ [1, 5, 8, 12] → ¬ ∃ z : Fin 13, z.1 * z.1 % 13 = d.1 := by
  decide +kernel

-- 3. The six-cycle shows `R(3, 3) > 6`.
/--
error: Tactic `decide` proved that the proposition
  avoids 6 (circ 6 [1]) 3 3 = true
is false
-/
#guard_msgs in
theorem false3 : avoids 6 (circ 6 [1]) 3 3 = true := by decide +kernel

-- 4. The Paley graph has no triangle.
/--
error: Tactic `decide` proved that the proposition
  avoids 17 (circ 17 [1, 2, 4, 8]) 3 4 = true
is false
-/
#guard_msgs in
theorem false4 : avoids 17 (circ 17 [1, 2, 4, 8]) 3 4 = true := by decide +kernel

-- 5. The two-colouring of `1, …, 4` extends to `5`.
/--
error: Tactic `decide` proved that the proposition
  sumFreeB 5 2 (colourOf [0, 1, 1, 0, 1]) = true
is false
-/
#guard_msgs in
theorem false5 : sumFreeB 5 2 (colourOf [0, 1, 1, 0, 1]) = true := by decide +kernel

-- 6. The four-cycle passes as a graph without `C_4`.
/--
error: Tactic `decide` proved that the proposition
  check { kind := 3, fields := [[4, 4], [10, 5, 10, 5]] } = CheckResult.ok
is false
-/
#guard_msgs in
theorem false6 : check ⟨3, [[4, 4], [10, 5, 10, 5]]⟩ = .ok := by decide +kernel

-- 7. Seven lines of the Fano plane leave one pair of points uncovered.
/--
error: Tactic `decide` proved that the proposition
  check { kind := 4, fields := [[7, 7, 1], [11, 22, 44, 88, 49, 98, 69]] } = CheckResult.ok
is false
-/
#guard_msgs in
theorem false7 : check ⟨4, [[7, 7, 1], [11, 22, 44, 88, 49, 98, 69]]⟩ = .ok := by decide +kernel

-- 8. The Erdős-Ko-Rado bound holds for `n = 5` and `k = 3`.
/--
error: Tactic `decide` proved that the proposition
  2 * 3 ≤ 5
is false
-/
#guard_msgs in
theorem false8 {F : (Fin 5 → Prop) → Prop} (hF : Intersecting 3 F) : card F ≤ choose 4 2 :=
  erdos_ko_rado (by decide) (by decide) hF

-- 9. The recursion for Ramsey numbers holds for `s = t = 1`.
/--
error: Tactic `decide` proved that the proposition
  3 ≤ 1 + 1
is false
-/
#guard_msgs in
theorem false9 : ramsey 1 1 ≤ ramsey 0 1 + ramsey 1 0 := ramsey_step (by decide) (by decide) (by decide)

-- 10. Soundness gives nothing for a refused certificate.
/--
error: Tactic `decide` proved that the proposition
  check { kind := 6, fields := [[5, 3, 2], [18, 5, 10, 20, 9]] } = CheckResult.ok
is false
-/
#guard_msgs in
theorem false10 : Valid ⟨6, [[5, 3, 2], [18, 5, 10, 20, 9]]⟩ := check_sound _ (by decide +kernel)

-- The five-cycle certificate for `R(3, 3) > 5` is accepted.
#guard_msgs in
theorem true1 : check ⟨6, [[5, 3, 3], [18, 5, 10, 20, 9]]⟩ = .ok := by decide +kernel

-- The Fano plane covers every pair of points.
#guard_msgs in
theorem true2 : check ⟨4, [[7, 7, 0], [11, 22, 44, 88, 49, 98, 69]]⟩ = .ok := by decide +kernel
