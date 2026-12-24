/- Reading edition
For a finite isometric action on a complete CAT(0) space, proves fixedPoints is
closed convex and derives an orbit variance bound at the fixed-point projection p of
y. Bounds the uniform mean of dist(randomWalkMean y g, p)^2 by dist(y, p)^2/(n+1).
-/

module

public import P.Auxiliary.C.CATZeroProjectionsAndBarycentersPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
namespace CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

theorem inv_add_two_mem_Icc (n : ℕ) : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩

theorem iterMean_succ (x : ℕ → X) (n : ℕ) :
    runningMean x (n + 1) = interp (runningMean x n) (x (n + 1)) (1 / (n + 2)) := rfl

theorem iterMean_congr {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) : runningMean x n = runningMean y n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => rw [iterMean_succ, iterMean_succ, ih fun i hi => h i (hi.trans n.le_succ), h _ le_rfl]

theorem recursive_bound_step (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) : D' ≤ R / ((n + 1 : ℕ) + 1) := by
  refine h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) _).trans_eq ?_)
  push_cast
  field_simp
  ring

theorem dist_geodesic_sq_le {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (interp s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have cn := dist_sq_interp_le s u p hα
  have drop := mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [dist_comm p, dist_comm p s, dist_comm p u] at cn
  rw [dist_comm p u] at drop
  linarith

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem fixedPoints_projectable (y : X) : NonemptyClosedConvexSet (MulAction.fixedPoints G X) := by
  obtain ⟨p, hp, -⟩ := exists_fixedPoint_of_bounded_orbit (G := G) y (∑ g : G, dist (g • y) y) fun g =>
    Finset.single_le_sum (f := fun g : G => dist (g • y) y) (fun _ _ => dist_nonneg) (Finset.mem_univ g)
  exact closedConvex_fixedPoints ⟨p, hp⟩

theorem dist_smul_proj_eq (y : X) (g : G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) = dist y (proj (MulAction.fixedPoints G X) y) := by
  conv_lhs => rw [← proj_mem (fixedPoints_projectable (G := G) y) y g, dist_smul]

theorem card_mul_sum_sq_le (y s : X) :
    Fintype.card G * (dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
      dist y (proj (MulAction.fixedPoints G X) y) ^ 2) ≤ ∑ g : G, dist s (g • y) ^ 2 := by
  have : Nonempty X := ⟨y⟩
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have var := barycenter_variance_le Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
    (fun _ _ => by positivity) (by simp [card.ne']) s
  simp only [orbit_barycenter_eq_proj_fixedPoints, dist_comm (proj _ y), dist_smul_proj_eq, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at var
  rw [← mul_assoc, one_div_mul_cancel card.ne', one_mul, one_div, ← div_eq_inv_mul, le_div_iff₀ card] at var
  linarith

theorem sum_dist_geodesic_proj_le (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (interp s (g • y) α) (proj (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (proj (MulAction.fixedPoints G X) y) ^ 2) := by
  set p := proj (MulAction.fixedPoints G X) y with hp
  have cn (g : G) : dist (interp s (g • y) α) p ^ 2 ≤
      (1 - α) * dist s p ^ 2 + α * dist y p ^ 2 - α * (1 - α) * dist s (g • y) ^ 2 := by
    have := dist_sq_interp_le s (g • y) p hα
    rwa [dist_comm p, dist_comm p s, dist_comm p (g • y), dist_smul_proj_eq] at this
  have total := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => cn g
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at total
  have drop := mul_le_mul_of_nonneg_left (card_mul_sum_sq_le (G := G) y s) (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [← hp] at drop
  linarith

def randomWalkMean (y : X) {n : ℕ} (g : Fin (n + 1) → G) : X :=
  runningMean (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n

omit [Fintype G] [IsIsometricSMul G X] in
theorem randomWalkMean_snoc (y : X) {n : ℕ} (g : Fin (n + 1) → G) (a : G) :
    randomWalkMean y (Fin.snoc g a : Fin (n + 2) → G) = interp (randomWalkMean y g) (a • y) (1 / (n + 2)) := by
  rw [randomWalkMean, iterMean_succ, dite_eq_left (Nat.lt_succ_self _)]
  congr 1
  · refine iterMean_congr n fun i hi => ?_
    have lt : i < n + 1 := Nat.lt_succ_of_le hi
    rw [dite_eq_left lt, dite_eq_left (lt.trans (Nat.lt_succ_self _))]
    exact congrArg (· • y) (Fin.snoc_castSucc (α := fun _ => G) a g ⟨i, lt⟩)
  · exact congrArg (· • y) (Fin.snoc_last (α := fun _ => G) a g)

theorem avg_dist_sq_randomWalkMean_le (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (randomWalkMean y g) (proj (MulAction.fixedPoints G X) y) ^ 2) /
      (Fintype.card G : ℝ) ^ (n + 1) ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  induction n with
  | zero =>
    have first (g : Fin 1 → G) : randomWalkMean y g = g 0 • y := rfl
    simp [first, dist_smul_proj_eq, card.ne']
  | succ n ih =>
    refine recursive_bound_step n ih ?_
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right, div_le_iff₀ (by positivity)]
    have step (g : Fin (n + 1) → G) :=
      sum_dist_geodesic_proj_le (G := G) y (randomWalkMean y g) (inv_add_two_mem_Icc n)
    simp only [← randomWalkMean_snoc] at step
    refine (Finset.sum_le_sum fun g _ => step g).trans_eq ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    field_simp
    ring

end Orbit
end CompleteCATZeroSpace
end AuxiliaryTheory
