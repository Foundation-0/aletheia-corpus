import DiscreteHodgeExpanders.GraphTools

/-!
# The three-dimensional cube

A bipartite graph, so the eigenvalue `-3` is present.
-/

namespace DiscreteHodgeExpanders

open Graph

/-- The cube: binary words of length three that differ in one place. -/
def cube : Graph 8 where
  adj u v := u.val ^^^ v.val == 1 || u.val ^^^ v.val == 2 || u.val ^^^ v.val == 4
  symm := by decide +kernel
  irrefl := by decide +kernel

theorem cube_regular : cube.Regular 3 := by decide +kernel

/-! ## Generated certificates: cube -/

theorem cube_gap : FormLower cube.L 2 :=
  SosCert.lower (k := 4) (c := 1 / 4) (D := vec [1 / 20, 1 / 20, 1 / 12, 2 / 3])
    (N := (mat 1 [[5, -3, -3, 1, -3, 1, 1, 1], [0, 4, -1, -3, -1, -3, 2, 2], [0, 0, 3, -3, -1, 1, -2, 2], [0, 0, 0, 0, 1, -1, -1, 1]])) (by decide +kernel)

theorem cube_lap_upper : FormUpper cube.L 6 :=
  SosCert.upper (k := 7) (c := 0) (D := vec [1 / 3, 1 / 24, 1 / 168, 1 / 105, 2 / 285, 4 / 399, 12 / 7])
    (N := (mat 1 [[3, 1, 1, 0, 1, 0, 0, 0], [0, 8, -1, 3, -1, 3, 0, 0], [0, 0, 21, 9, -3, 1, 8, 0], [0, 0, 0, 15, 2, -3, -3, 7], [0, 0, 0, 0, 19, 9, 9, -1], [0, 0, 0, 0, 0, 14, -5, 9], [0, 0, 0, 0, 0, 0, 1, 1]])) (by decide +kernel)

/-- Eigenvalue 3 has multiplicity 1. -/
theorem cube_mult_three : HasDim (fun x => mv cube.A x = (3 : Rat) * x) 1 :=
  eigenspace_dim (KernelCert.hasDim (M := shift cube.A (3)) (k := 1) (B := (mat 1 [[1], [1], [1], [1], [1], [1], [1], [1]]))
    (C := (mat 8 [[1, 1, 1, 1, 1, 1, 1, 1]]))
    (K := (mat 96 [[-17, 11, 11, 19, 11, 19, 19, 23], [11, -17, 19, 11, 19, 11, 23, 19], [11, 19, -17, 11, 19, 23, 11, 19], [19, 11, 11, -17, 23, 19, 19, 11], [11, 19, 19, 23, -17, 11, 11, 19], [19, 11, 23, 19, 11, -17, 19, 11], [19, 23, 11, 19, 11, 19, -17, 11], [23, 19, 19, 11, 19, 11, 11, -17]])) (by decide +kernel))

/-- Eigenvalue 1 has multiplicity 3. -/
theorem cube_mult_one : HasDim (fun x => mv cube.A x = (1 : Rat) * x) 3 :=
  eigenspace_dim (KernelCert.hasDim (M := shift cube.A (1)) (k := 3) (B := (mat 1 [[0, 0, -1], [0, -1, 0], [-1, 0, 0], [-1, -1, 1], [1, 1, -1], [1, 0, 0], [0, 1, 0], [0, 0, 1]]))
    (C := (mat 8 [[-1, 1, -3, -1, 1, 3, -1, 1], [-1, -3, 1, -1, 1, -1, 3, 1], [-3, -1, -1, 1, -1, 1, 1, 3]]))
    (K := (mat 32 [[7, 9, 9, -1, 9, -1, -1, -15], [9, 7, -1, 9, -1, 9, -15, -1], [9, -1, 7, 9, -1, -15, 9, -1], [-1, 9, 9, 7, -15, -1, -1, 9], [9, -1, -1, -15, 7, 9, 9, -1], [-1, 9, -15, -1, 9, 7, -1, 9], [-1, -15, 9, -1, 9, -1, 7, 9], [-15, -1, -1, 9, -1, 9, 9, 7]])) (by decide +kernel))

/-- Eigenvalue -1 has multiplicity 3. -/
theorem cube_mult_neg_one : HasDim (fun x => mv cube.A x = (-1 : Rat) * x) 3 :=
  eigenspace_dim (KernelCert.hasDim (M := shift cube.A (-1)) (k := 3) (B := (mat 1 [[0, 0, 1], [0, 1, 0], [1, 0, 0], [-1, -1, -1], [-1, -1, -1], [1, 0, 0], [0, 1, 0], [0, 0, 1]]))
    (C := (mat 8 [[-1, -1, 3, -1, -1, 3, -1, -1], [-1, 3, -1, -1, -1, -1, 3, -1], [3, -1, -1, -1, -1, -1, -1, 3]]))
    (K := (mat 32 [[17, 1, 1, -7, 1, -7, -7, 9], [1, 17, -7, 1, -7, 1, 9, -7], [1, -7, 17, 1, -7, 9, 1, -7], [-7, 1, 1, 17, 9, -7, -7, 1], [1, -7, -7, 9, 17, 1, 1, -7], [-7, 1, 9, -7, 1, 17, -7, 1], [-7, 9, 1, -7, 1, -7, 17, 1], [9, -7, -7, 1, -7, 1, 1, 17]])) (by decide +kernel))

/-- Eigenvalue -3 has multiplicity 1. -/
theorem cube_mult_neg_three : HasDim (fun x => mv cube.A x = (-3 : Rat) * x) 1 :=
  eigenspace_dim (KernelCert.hasDim (M := shift cube.A (-3)) (k := 1) (B := (mat 1 [[-1], [1], [1], [-1], [1], [-1], [-1], [1]]))
    (C := (mat 8 [[-1, 1, 1, -1, 1, -1, -1, 1]]))
    (K := (mat 96 [[41, -13, -13, 5, -13, 5, 5, -1], [-13, 41, 5, -13, 5, -13, -1, 5], [-13, 5, 41, -13, 5, -1, -13, 5], [5, -13, -13, 41, -1, 5, 5, -13], [-13, 5, 5, -1, 41, -13, -13, 5], [5, -13, -1, 5, -13, 41, 5, -13], [5, -1, -13, 5, -13, 5, 41, -13], [-1, 5, 5, -13, 5, -13, -13, 41]])) (by decide +kernel))

/-! ## Cube -/

/-- Parity of the binary word. -/
def cubeSign : Vec 8 := vec [1, -1, -1, 1, -1, 1, 1, -1]

/-- Every eigenvalue of the cube is `3`, `1`, `-1` or `-3`. -/
theorem cube_spectrum {μ : Rat} {x : Vec 8} (hx : x ≠ 0) (h : mv cube.A x = μ * x) :
    μ = 3 ∨ μ = 1 ∨ μ = -1 ∨ μ = -3 := by
  have h1 := eigenvalue_in_roots (l := [3, 1, -1, -3]) (by decide +kernel) hx h
  simp only [rootProd] at h1
  rcases Rat.mul_eq_zero.mp h1 with h2 | h2
  · rcases Rat.mul_eq_zero.mp h2 with h3 | h3
    · rcases Rat.mul_eq_zero.mp h3 with h4 | h4
      · right; right; right; grind
      · right; right; left; grind
    · right; left; grind
  · left; grind

/-- The Laplacian gap of the cube is exactly `2`. -/
theorem cube_gap_iff (a : Rat) : FormLower cube.L a ↔ a ≤ 2 := by
  constructor
  · intro h
    exact lower_le_eigen (μ := 2) (v := vec [1, 1, 1, 1, -1, -1, -1, -1]) h
      (fun e => absurd (congrFun e 0) (by decide +kernel)) (by unfold Mean0; decide +kernel)
      (funext (by decide +kernel))
  · intro h x hx
    have h1 := cube_gap x hx
    have h2 := Rat.mul_nonneg (a := 2 - a) (by grind) (ip_self_nonneg x)
    grind

theorem cube_lower : FormLower cube.A (-3) := by
  have := cube.lower_of_lap_upper cube_regular cube_lap_upper
  have e : ((3 : Nat) : Rat) - 6 = -3 := by decide +kernel
  rwa [e] at this

/-- The parity vector has eigenvalue `-3`, so the strict norm parameter is at least `9`. -/
theorem cube_norm_ge {q : Rat} (h : NormBound cube.A q) : 9 ≤ q := by
  have := eigen_le_normBound (μ := -3) (v := cubeSign) h
    (fun e => absurd (congrFun e 0) (by decide +kernel)) (by unfold Mean0; decide +kernel)
    (funext (by decide +kernel))
  grind

/-- The cube fails the strict Ramanujan property because it is bipartite. -/
theorem cube_not_ramanujan : ¬ cube.Ramanujan 3 := fun h => by
  have h1 := cube_norm_ge h.2
  have e : (4 : Rat) * (((3 : Nat) : Rat) - 1) = 8 := by decide +kernel
  rw [e] at h1
  exact absurd h1 (by decide +kernel)

/-- Away from the constants and the parity vector the cube acts as an isometry, so its
nontrivial eigenvalues satisfy `λ² = 1 ≤ 8`. This is the bipartite Ramanujan property. -/
theorem cube_bipartite_isometry {x : Vec 8} (h1 : Mean0 x) (h2 : ip cubeSign x = 0) :
    ip (mv cube.A x) (mv cube.A x) = ip x x := by
  have e : ∀ i j, mm cube.A cube.A i j = delta i j + (1 + cubeSign i * cubeSign j) := by
    decide +kernel
  rw [ip_mv_symm cube.symm_A, ← mv_mm]
  refine congrArg (ip x) (funext (fun i => ?_))
  show fsum (fun j => mm cube.A cube.A i j * x j) = x i
  have h3 : fsum (fun j => mm cube.A cube.A i j * x j)
      = fsum (fun j => delta i j * x j + (1 * x j + cubeSign i * (cubeSign j * x j))) :=
    fsum_congr (fun j => by rw [e i j]; grind)
  have h4 : fsum x = 0 := by rw [← ip_one]; exact h1
  unfold ip at h2
  rw [h3, fsum_add, fsum_add, fsum_delta, fsum_mul_left, fsum_mul_left, h2]
  show x i + (1 * fsum x + _) = _
  rw [h4]; grind

/-- Independent sets of the cube have at most four vertices, and four is attained. -/
theorem cube_independence :
    (∀ S : VSet 8, cube.Independent S → card S ≤ 4) ∧
      ∃ S : VSet 8, cube.Independent S ∧ card S = 4 := by
  constructor
  · intro S hS
    have h := cube.hoffman_mul (by decide) cube_regular (μ := 3) (by decide +kernel)
      cube_lower hS
    apply Rat.natCast_le_natCast.mp
    have e3 : ((3 : Nat) : Rat) = 3 := rfl
    have e8 : ((8 : Nat) : Rat) = 8 := rfl
    have e4 : ((4 : Nat) : Rat) = 4 := rfl
    rw [e3, e8] at h; rw [e4]; grind
  · exact ⟨fun v => [0, 3, 5, 6].contains v.val, by unfold Graph.Independent; decide +kernel,
      by decide +kernel⟩

/-- A face of the cube attains the easy Cheeger bound `1/3`. -/
theorem cube_cheeger :
    (∀ S : VSet 8, 0 < card S → 2 * card S ≤ 8 →
      1 / 3 ≤ (cube.boundary S : Rat) / (((3 : Nat) : Rat) * (card S : Rat))) ∧
    ∃ S : VSet 8, card S = 4 ∧ cube.boundary S = 4 ∧
      (cube.boundary S : Rat) / (((3 : Nat) : Rat) * (card S : Rat)) = 1 / 3 := by
  constructor
  · intro S h1 h2
    have := cube.cheeger_easy (d := 3) (a := 2) (by decide) (by decide) (by decide +kernel) cube_gap h1 h2
    have e : (2 : Rat) / (2 * ((3 : Nat) : Rat)) = 1 / 3 := by decide +kernel
    rwa [e] at this
  · exact ⟨fun v => decide (v.val < 4), by decide +kernel, by decide +kernel, by decide +kernel⟩

end DiscreteHodgeExpanders
