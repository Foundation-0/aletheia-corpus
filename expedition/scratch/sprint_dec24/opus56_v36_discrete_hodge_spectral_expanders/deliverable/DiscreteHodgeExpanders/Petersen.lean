import DiscreteHodgeExpanders.GraphTools

/-!
# The Petersen graph

Spectrum with multiplicities, girth, Hoffman bound and Cheeger constant. Finite tables
are evaluated by the Lean kernel; the matrices below are generated certificates.
-/

namespace DiscreteHodgeExpanders

open Graph

/-- Petersen graph: outer 5-cycle `0..4`, inner pentagram `5..9`, five spokes. -/
def petersen : Graph 10 where
  adj u v :=
    if u.val < 5 ∧ v.val < 5 then (u.val + 1) % 5 == v.val || (v.val + 1) % 5 == u.val
    else if 5 ≤ u.val ∧ 5 ≤ v.val then
      (u.val - 5 + 2) % 5 == v.val - 5 || (v.val - 5 + 2) % 5 == u.val - 5
    else u.val + 5 == v.val || v.val + 5 == u.val
  symm := by decide +kernel
  irrefl := by decide +kernel

theorem petersen_regular : petersen.Regular 3 := by decide +kernel

/-! ## Generated certificates: Petersen graph -/

theorem petersen_lower : FormLower petersen.A (-2) :=
  SosCert.lower (k := 6) (c := 0) (D := vec [1 / 2, 1 / 6, 1 / 12, 1 / 20, 1 / 20, 3 / 4])
    (N := (mat 1 [[2, 1, 0, 0, 1, 1, 0, 0, 0, 0], [0, 3, 2, 0, -1, -1, 2, 0, 0, 0], [0, 0, 4, 3, 1, 1, -2, 3, 0, 0], [0, 0, 0, 5, 3, -1, 2, -3, 4, 0], [0, 0, 0, 0, 4, -3, 1, 1, -3, 5], [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]])) (by decide +kernel)

theorem petersen_upper : FormUpper petersen.A 1 :=
  SosCert.upper (k := 4) (c := 1 / 5) (D := vec [1 / 30, 1 / 6, 1 / 2, 1 / 2])
    (N := (mat 1 [[6, -4, 1, 1, -4, -4, 1, 1, 1, 1], [0, 2, -2, 1, -1, -1, -2, 1, 1, 1], [0, 0, 1, -1, 0, 0, -1, -1, 1, 1], [0, 0, 0, 1, -1, 1, 0, -1, -1, 1]])) (by decide +kernel)

/-- Eigenvalue 3 has multiplicity 1. -/
theorem petersen_mult_three : HasDim (fun x => mv petersen.A x = (3 : Rat) * x) 1 :=
  eigenspace_dim (KernelCert.hasDim (M := shift petersen.A (3)) (k := 1) (B := (mat 1 [[1], [1], [1], [1], [1], [1], [1], [1], [1], [1]]))
    (C := (mat 10 [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]))
    (K := (mat 100 [[-23, 7, 17, 17, 7, 7, 17, 17, 17, 17], [7, -23, 7, 17, 17, 17, 7, 17, 17, 17], [17, 7, -23, 7, 17, 17, 17, 7, 17, 17], [17, 17, 7, -23, 7, 17, 17, 17, 7, 17], [7, 17, 17, 7, -23, 17, 17, 17, 17, 7], [7, 17, 17, 17, 17, -23, 17, 7, 7, 17], [17, 7, 17, 17, 17, 17, -23, 17, 7, 7], [17, 17, 7, 17, 17, 7, 17, -23, 17, 7], [17, 17, 17, 7, 17, 7, 7, 17, -23, 17], [17, 17, 17, 17, 7, 17, 7, 7, 17, -23]])) (by decide +kernel))

/-- Eigenvalue 1 has multiplicity 5. -/
theorem petersen_mult_one : HasDim (fun x => mv petersen.A x = (1 : Rat) * x) 5 :=
  eigenspace_dim (KernelCert.hasDim (M := shift petersen.A (1)) (k := 5) (B := (mat 1 [[1, 0, -1, -1, 0], [0, 1, 0, -1, -1], [-1, 0, 1, 0, -1], [-1, -1, 0, 1, 0], [0, -1, -1, 0, 1], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]))
    (C := (mat 6 [[1, -1, -1, -1, -1, 3, -1, 1, 1, -1], [-1, 1, -1, -1, -1, -1, 3, -1, 1, 1], [-1, -1, 1, -1, -1, 1, -1, 3, -1, 1], [-1, -1, -1, 1, -1, 1, 1, -1, 3, -1], [-1, -1, -1, -1, 1, -1, 1, 1, -1, 3]]))
    (K := (mat 36 [[15, 11, -5, -5, 11, 11, -5, -5, -5, -5], [11, 15, 11, -5, -5, -5, 11, -5, -5, -5], [-5, 11, 15, 11, -5, -5, -5, 11, -5, -5], [-5, -5, 11, 15, 11, -5, -5, -5, 11, -5], [11, -5, -5, 11, 15, -5, -5, -5, -5, 11], [11, -5, -5, -5, -5, 15, -5, 11, 11, -5], [-5, 11, -5, -5, -5, -5, 15, -5, 11, 11], [-5, -5, 11, -5, -5, 11, -5, 15, -5, 11], [-5, -5, -5, 11, -5, 11, 11, -5, 15, -5], [-5, -5, -5, -5, 11, -5, 11, 11, -5, 15]])) (by decide +kernel))

/-- Eigenvalue -2 has multiplicity 4. -/
theorem petersen_mult_neg_two : HasDim (fun x => mv petersen.A x = (-2 : Rat) * x) 4 :=
  eigenspace_dim (KernelCert.hasDim (M := shift petersen.A (-2)) (k := 4) (B := (mat 1 [[2, 1, 1, 2], [-2, 0, -1, -1], [1, -1, 1, 0], [0, 1, -1, 1], [-1, -1, 0, -2], [-1, -1, -1, -1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]))
    (C := (mat 15 [[1, -4, 1, 1, 1, 1, 6, 1, -4, -4], [1, 1, -4, 1, 1, -4, 1, 6, 1, -4], [1, 1, 1, -4, 1, -4, -4, 1, 6, 1], [1, 1, 1, 1, -4, 1, -4, -4, 1, 6]]))
    (K := (mat 225 [[132, -43, 7, 7, -43, -43, 7, 7, 7, 7], [-43, 132, -43, 7, 7, 7, -43, 7, 7, 7], [7, -43, 132, -43, 7, 7, 7, -43, 7, 7], [7, 7, -43, 132, -43, 7, 7, 7, -43, 7], [-43, 7, 7, -43, 132, 7, 7, 7, 7, -43], [-43, 7, 7, 7, 7, 132, 7, -43, -43, 7], [7, -43, 7, 7, 7, 7, 132, 7, -43, -43], [7, 7, -43, 7, 7, -43, 7, 132, 7, -43], [7, 7, 7, -43, 7, -43, -43, 7, 132, 7], [7, 7, 7, 7, -43, 7, -43, -43, 7, 132]])) (by decide +kernel))

/-! ## Petersen graph -/

/-- Every eigenvalue of the Petersen graph is `3`, `1` or `-2`. -/
theorem petersen_spectrum {μ : Rat} {x : Vec 10} (hx : x ≠ 0) (h : mv petersen.A x = μ * x) :
    μ = 3 ∨ μ = 1 ∨ μ = -2 := by
  have h1 := eigenvalue_in_roots (l := [3, 1, -2]) (by decide +kernel) hx h
  simp only [rootProd] at h1
  rcases Rat.mul_eq_zero.mp h1 with h2 | h2
  · rcases Rat.mul_eq_zero.mp h2 with h3 | h3
    · right; right; grind
    · right; left; grind
  · left; grind

theorem petersen_normBound : NormBound petersen.A 4 := by
  have h : FormUpper petersen.A 2 := fun x hx => by
    have h1 := petersen_upper x hx
    have h2 := ip_self_nonneg x
    grind
  have := normBound_of_forms petersen.symm_A (petersen.preserves_A petersen_regular)
    petersen_lower h
  have e : (2 : Rat) * 2 = 4 := by decide +kernel
  rwa [e] at this

/-- The squared bound `4` is optimal: a parameter is valid exactly when it is at least `4`. -/
theorem petersen_normBound_iff (q : Rat) : NormBound petersen.A q ↔ 4 ≤ q := by
  constructor
  · intro h
    have := eigen_le_normBound (μ := -2) (v := vec [1, 0, -1, 1, -1, -1, 0, 1, 0, 0]) h
      (fun e => absurd (congrFun e 0) (by decide +kernel)) (by unfold Mean0; decide +kernel)
      (funext (by decide +kernel))
    grind
  · intro h x hx
    have h1 := petersen_normBound x hx
    have h2 := Rat.mul_nonneg (a := q - 4) (by grind) (ip_self_nonneg x)
    grind

theorem petersen_ramanujan : petersen.Ramanujan 3 := by
  refine ⟨petersen_regular, (petersen_normBound_iff _).mpr ?_⟩
  decide +kernel

theorem petersen_gap : FormLower petersen.L 2 := by
  have := petersen.gap_of_upper petersen_regular petersen_upper
  have e : ((3 : Nat) : Rat) - 1 = 2 := by decide +kernel
  rwa [e] at this

/-- The Laplacian gap of the Petersen graph is exactly `2`. -/
theorem petersen_gap_iff (a : Rat) : FormLower petersen.L a ↔ a ≤ 2 := by
  constructor
  · intro h
    exact lower_le_eigen (μ := 2) (v := vec [1, 1, 1, 1, 1, -1, -1, -1, -1, -1]) h
      (fun e => absurd (congrFun e 0) (by decide +kernel)) (by unfold Mean0; decide +kernel)
      (funext (by decide +kernel))
  · intro h x hx
    have h1 := petersen_gap x hx
    have h2 := Rat.mul_nonneg (a := 2 - a) (by grind) (ip_self_nonneg x)
    grind

theorem petersen_lap_upper : FormUpper petersen.L 5 := by
  have := petersen.lap_upper_of_lower petersen_regular petersen_lower
  have e : ((3 : Nat) : Rat) - -2 = 5 := by decide +kernel
  rwa [e] at this

theorem petersen_girth : petersen.HasGirth 5 :=
  ⟨⟨[0, 1, 2, 3, 4], ⟨by decide, by decide, by decide +kernel⟩, rfl⟩,
    girth_ge_five _ (by decide +kernel) (by decide +kernel)⟩

/-- Independent sets of the Petersen graph have at most four vertices. -/
theorem petersen_independent_le {S : VSet 10} (hS : petersen.Independent S) : card S ≤ 4 := by
  have h := petersen.hoffman_mul (by decide) petersen_regular (μ := 2) (by decide +kernel)
    petersen_lower hS
  apply Rat.natCast_le_natCast.mp
  have e3 : ((3 : Nat) : Rat) = 3 := rfl
  have e10 : ((10 : Nat) : Rat) = 10 := rfl
  have e4 : ((4 : Nat) : Rat) = 4 := rfl
  rw [e3, e10] at h; rw [e4]; grind

/-- The Hoffman bound is attained. -/
theorem petersen_independent_attained :
    ∃ S : VSet 10, petersen.Independent S ∧ card S = 4 :=
  ⟨fun v => [0, 2, 8, 9].contains v.val, by unfold Graph.Independent; decide +kernel,
    by decide +kernel⟩

/-- The outer cycle attains the easy Cheeger bound `1/3`. -/
theorem petersen_cheeger :
    (∀ S : VSet 10, 0 < card S → 2 * card S ≤ 10 →
      1 / 3 ≤ (petersen.boundary S : Rat) / (((3 : Nat) : Rat) * (card S : Rat))) ∧
    ∃ S : VSet 10, card S = 5 ∧ petersen.boundary S = 5 ∧
      (petersen.boundary S : Rat) / (((3 : Nat) : Rat) * (card S : Rat)) = 1 / 3 := by
  constructor
  · intro S h1 h2
    have := petersen.cheeger_easy (d := 3) (a := 2) (by decide) (by decide) (by decide +kernel) petersen_gap h1 h2
    have e : (2 : Rat) / (2 * ((3 : Nat) : Rat)) = 1 / 3 := by decide +kernel
    rwa [e] at this
  · exact ⟨fun v => decide (v.val < 5), by decide +kernel, by decide +kernel, by decide +kernel⟩

end DiscreteHodgeExpanders
