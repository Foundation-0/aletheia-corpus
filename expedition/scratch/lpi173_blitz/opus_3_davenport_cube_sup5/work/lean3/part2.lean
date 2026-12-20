
/-! ## Part 2: Kernel calculus for five vectors in `ℤ³` -/

theorem zs_lin4 {v : Fin 5 → Int × Int × Int} {x0 x1 x2 x3 : Fin 5 → Int} (α0 α1 α2 α3 : Int)
    (h0 : ZeroSum5_3D v x0) (h1 : ZeroSum5_3D v x1) (h2 : ZeroSum5_3D v x2) (h3 : ZeroSum5_3D v x3) :
    ZeroSum5_3D v (fun i => α0 * x0 i + α1 * x1 i + α2 * x2 i + α3 * x3 i) := by
  refine ⟨?_, ?_, ?_⟩
  · have e : sum5 (fun i => (α0 * x0 i + α1 * x1 i + α2 * x2 i + α3 * x3 i) * (v i).1) =
        α0 * sum5 (fun i => x0 i * (v i).1) + α1 * sum5 (fun i => x1 i * (v i).1) +
        α2 * sum5 (fun i => x2 i * (v i).1) + α3 * sum5 (fun i => x3 i * (v i).1) := by
      dsimp [sum5]; grind
    rw [e, h0.1, h1.1, h2.1, h3.1]; simp
  · have e : sum5 (fun i => (α0 * x0 i + α1 * x1 i + α2 * x2 i + α3 * x3 i) * (v i).2.1) =
        α0 * sum5 (fun i => x0 i * (v i).2.1) + α1 * sum5 (fun i => x1 i * (v i).2.1) +
        α2 * sum5 (fun i => x2 i * (v i).2.1) + α3 * sum5 (fun i => x3 i * (v i).2.1) := by
      dsimp [sum5]; grind
    rw [e, h0.2.1, h1.2.1, h2.2.1, h3.2.1]; simp
  · have e : sum5 (fun i => (α0 * x0 i + α1 * x1 i + α2 * x2 i + α3 * x3 i) * (v i).2.2) =
        α0 * sum5 (fun i => x0 i * (v i).2.2) + α1 * sum5 (fun i => x1 i * (v i).2.2) +
        α2 * sum5 (fun i => x2 i * (v i).2.2) + α3 * sum5 (fun i => x3 i * (v i).2.2) := by
      dsimp [sum5]; grind
    rw [e, h0.2.2, h1.2.2, h2.2.2, h3.2.2]; simp

theorem zs_lin {v : Fin 5 → Int × Int × Int} {x z : Fin 5 → Int} (α β : Int)
    (hx : ZeroSum5_3D v x) (hz : ZeroSum5_3D v z) :
    ZeroSum5_3D v (fun i => α * x i + β * z i) := by
  have h := zs_lin4 α β 0 0 hx hz hz hz
  simp only [Int.zero_mul, Int.add_zero] at h
  exact h

/-- Two kernel vectors vanishing at index `4` are proportional when `det(v₀,v₁,v₂) ≠ 0`. -/
theorem ker_prop {v : Fin 5 → Int × Int × Int} (hdet : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0)
    {x z : Fin 5 → Int} (hx : ZeroSum5_3D v x) (hz : ZeroSum5_3D v z)
    (hx4 : x 4 = 0) (hz4 : z 4 = 0) :
    ∀ i, z 3 * x i = x 3 * z i := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hz1, hz2, hz3⟩ := hz
  dsimp [sum5] at hx1 hx2 hx3 hz1 hz2 hz3
  rw [hx4] at hx1 hx2 hx3
  rw [hz4] at hz1 hz2 hz3
  obtain ⟨e0, e1, e2⟩ := det3_kill_zero (c0 := z 3 * x 0 - x 3 * z 0) (c1 := z 3 * x 1 - x 3 * z 1)
    (c2 := z 3 * x 2 - x 3 * z 2) hdet (by grind) (by grind) (by grind)
  intro i
  rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · exact Int.mul_comm _ _
  · rw [hx4, hz4]; simp

/-- Level-one generation: if the cofactors of `v₀,…,v₃` are `±r` and `r` has Bézout coefficients,
    then some kernel vector has last coordinate `1`. -/
theorem gen_level_one {v : Fin 5 → Int × Int × Int} {r ur : Fin 5 → Int} {ε : Int}
    (hε : ε = 1 ∨ ε = -1)
    (hc0 : det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = ε * r 0) (hc1 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = ε * r 1)
    (hc2 : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = ε * r 2) (hc3 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 = ε * r 3)
    (hr4 : r 4 = 0) (hbez : sum5 (fun i => ur i * r i) = 1) :
    ∃ y : Fin 5 → Int, ZeroSum5_3D v y ∧ y 4 = 1 := by
  obtain ⟨a1, a2, a3, _⟩ := cramer4_3d (v 4).1 (v 4).2.1 (v 4).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
  obtain ⟨b1, b2, b3, _⟩ := cramer4_3d (v 0).1 (v 0).2.1 (v 0).2.2 (v 4).1 (v 4).2.1 (v 4).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
  obtain ⟨c1, c2, c3, _⟩ := cramer4_3d (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 4).1 (v 4).2.1 (v 4).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
  obtain ⟨d1, d2, d3, _⟩ := cramer4_3d (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 4).1 (v 4).2.1 (v 4).2.2
  let z0 : Fin 5 → Int
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => -det3 (v 4).1 (v 4).2.1 (v 4).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨2, _⟩ => det3 (v 4).1 (v 4).2.1 (v 4).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨3, _⟩ => -det3 (v 4).1 (v 4).2.1 (v 4).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2
    | ⟨4, _⟩ => det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
  let z1 : Fin 5 → Int
    | ⟨0, _⟩ => det3 (v 4).1 (v 4).2.1 (v 4).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 4).1 (v 4).2.1 (v 4).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨3, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 4).1 (v 4).2.1 (v 4).2.2 (v 2).1 (v 2).2.1 (v 2).2.2
    | ⟨4, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
  let z2 : Fin 5 → Int
    | ⟨0, _⟩ => det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 4).1 (v 4).2.1 (v 4).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨1, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 4).1 (v 4).2.1 (v 4).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 4).1 (v 4).2.1 (v 4).2.2
    | ⟨4, _⟩ => det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
  let z3 : Fin 5 → Int
    | ⟨0, _⟩ => det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 4).1 (v 4).2.1 (v 4).2.2
    | ⟨1, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 4).1 (v 4).2.1 (v 4).2.2
    | ⟨2, _⟩ => det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 4).1 (v 4).2.1 (v 4).2.2
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2
  have hz0 : ZeroSum5_3D v z0 :=
    ⟨by dsimp [sum5, z0]; omega, by dsimp [sum5, z0]; omega, by dsimp [sum5, z0]; omega⟩
  have hz1 : ZeroSum5_3D v z1 :=
    ⟨by dsimp [sum5, z1]; omega, by dsimp [sum5, z1]; omega, by dsimp [sum5, z1]; omega⟩
  have hz2 : ZeroSum5_3D v z2 :=
    ⟨by dsimp [sum5, z2]; omega, by dsimp [sum5, z2]; omega, by dsimp [sum5, z2]; omega⟩
  have hz3 : ZeroSum5_3D v z3 :=
    ⟨by dsimp [sum5, z3]; omega, by dsimp [sum5, z3]; omega, by dsimp [sum5, z3]; omega⟩
  refine ⟨_, zs_lin4 (ε * ur 0) (ε * ur 1) (ε * ur 2) (ε * ur 3) hz0 hz1 hz2 hz3, ?_⟩
  have e0 : z0 4 = ε * r 0 := hc0
  have e1 : z1 4 = ε * r 1 := hc1
  have e2 : z2 4 = ε * r 2 := hc2
  have e3 : z3 4 = ε * r 3 := hc3
  dsimp only
  rw [e0, e1, e2, e3]
  dsimp [sum5] at hbez
  rw [hr4] at hbez
  rcases hε with rfl | rfl <;> grind

/-- Minimal ratio among the first four coordinates. -/
theorem argmin4 {y r : Fin 5 → Int} (h0 : 0 < r 0) (h1 : 0 < r 1) (h2 : 0 < r 2) (h3 : 0 < r 3) :
    ∃ j : Fin 5, j ≠ 4 ∧ 0 < r j ∧ ∀ i : Fin 5, i ≠ 4 → y j * r i ≤ y i * r j := by
  have h01 : ∃ p : Fin 5, p ≠ 4 ∧ 0 < r p ∧ y p * r 0 ≤ y 0 * r p ∧ y p * r 1 ≤ y 1 * r p := by
    by_cases h : y 0 * r 1 ≤ y 1 * r 0
    · exact ⟨0, by decide, h0, by omega, h⟩
    · exact ⟨1, by decide, h1, by omega, by omega⟩
  have h23 : ∃ p : Fin 5, p ≠ 4 ∧ 0 < r p ∧ y p * r 2 ≤ y 2 * r p ∧ y p * r 3 ≤ y 3 * r p := by
    by_cases h : y 2 * r 3 ≤ y 3 * r 2
    · exact ⟨2, by decide, h2, by omega, h⟩
    · exact ⟨3, by decide, h3, by omega, by omega⟩
  rcases h01 with ⟨p1, hp1, hr1, hp10, hp11⟩
  rcases h23 with ⟨p2, hp2, hr2, hp22, hp23⟩
  by_cases h : y p1 * r p2 ≤ y p2 * r p1
  · refine ⟨p1, hp1, hr1, fun i hi => ?_⟩
    rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
    · exact hp10
    · exact hp11
    · exact ratio_trans hr1 hr2 h2 h hp22
    · exact ratio_trans hr1 hr2 h3 h hp23
    · exact absurd rfl hi
  · have h' : y p2 * r p1 ≤ y p1 * r p2 := by omega
    refine ⟨p2, hp2, hr2, fun i hi => ?_⟩
    rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
    · exact ratio_trans hr2 hr1 h0 h' hp10
    · exact ratio_trans hr2 hr1 h1 h' hp11
    · exact hp22
    · exact hp23
    · exact absurd rfl hi
