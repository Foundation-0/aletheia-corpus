module

public import AbcConjecture.Foundations.HadamardValuedLattices.ProjectionLemmas

@[expose] public section

noncomputable section
namespace AbcFoundations
namespace Hadamard
variable {X : Type*} [MetricSpace X] [Hadamard X]

theorem meanStep_mem (n : ℕ) : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩

theorem indMean_succ (x : ℕ → X) (n : ℕ) :
    indMean x (n + 1) = geo (indMean x n) (x (n + 1)) (1 / (n + 2)) := rfl

theorem indMean_congr {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) : indMean x n = indMean y n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => rw [indMean_succ, indMean_succ, ih fun i hi => h i (hi.trans n.le_succ), h _ le_rfl]

theorem meanStep_bound (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) : D' ≤ R / ((n + 1 : ℕ) + 1) := by
  refine h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) _).trans_eq ?_)
  push_cast
  field_simp
  ring

theorem dist_geo_sq_le_of_obtuse {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (geo s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have cn := dist_geodesic_sq_le s u p hα
  have drop := mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [dist_comm p, dist_comm p s, dist_comm p u] at cn
  rw [dist_comm p u] at drop
  linarith

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem cconv_fixed_of_finite (y : X) : IsClosedConvexNonempty (MulAction.fixedPoints G X) := by
  obtain ⟨p, hp, -⟩ := exists_fixed (G := G) y (∑ g : G, dist (g • y) y) fun g =>
    Finset.single_le_sum (f := fun g : G => dist (g • y) y) (fun _ _ => dist_nonneg) (Finset.mem_univ g)
  exact cconv_fixed ⟨p, hp⟩

theorem dist_smul_proj_fixed (y : X) (g : G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) = dist y (proj (MulAction.fixedPoints G X) y) := by
  conv_lhs => rw [← proj_mem (cconv_fixed_of_finite (G := G) y) y g, dist_smul]

theorem orbit_variance (y s : X) :
    Fintype.card G * (dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
      dist y (proj (MulAction.fixedPoints G X) y) ^ 2) ≤ ∑ g : G, dist s (g • y) ^ 2 := by
  have : Nonempty X := ⟨y⟩
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have var := bary_spec Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
    (fun _ _ => by positivity) (by simp [card.ne']) s
  simp only [bary_orbit, dist_comm (proj _ y), dist_smul_proj_fixed, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at var
  rw [← mul_assoc, one_div_mul_cancel card.ne', one_mul, one_div, ← div_eq_inv_mul, le_div_iff₀ card] at var
  linarith

theorem sum_dist_geo_orbit_sq_le (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (geo s (g • y) α) (proj (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (proj (MulAction.fixedPoints G X) y) ^ 2) := by
  set p := proj (MulAction.fixedPoints G X) y with hp
  have cn (g : G) : dist (geo s (g • y) α) p ^ 2 ≤
      (1 - α) * dist s p ^ 2 + α * dist y p ^ 2 - α * (1 - α) * dist s (g • y) ^ 2 := by
    have := dist_geodesic_sq_le s (g • y) p hα
    rwa [dist_comm p, dist_comm p s, dist_comm p (g • y), dist_smul_proj_fixed] at this
  have total := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => cn g
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at total
  have drop := mul_le_mul_of_nonneg_left (orbit_variance (G := G) y s) (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [← hp] at drop
  linarith

def orbitMean (y : X) {n : ℕ} (g : Fin (n + 1) → G) : X :=
  indMean (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n

omit [Fintype G] [IsIsometricSMul G X] in
theorem orbitMean_snoc (y : X) {n : ℕ} (g : Fin (n + 1) → G) (a : G) :
    orbitMean y (Fin.snoc g a : Fin (n + 2) → G) = geo (orbitMean y g) (a • y) (1 / (n + 2)) := by
  rw [orbitMean, indMean_succ, dite_eq_left (Nat.lt_succ_self _)]
  congr 1
  · refine indMean_congr n fun i hi => ?_
    have lt : i < n + 1 := Nat.lt_succ_of_le hi
    rw [dite_eq_left lt, dite_eq_left (lt.trans (Nat.lt_succ_self _))]
    exact congrArg (· • y) (Fin.snoc_castSucc (α := fun _ => G) a g ⟨i, lt⟩)
  · exact congrArg (· • y) (Fin.snoc_last (α := fun _ => G) a g)

theorem sum_dist_orbitMean_sq_le (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (orbitMean y g) (proj (MulAction.fixedPoints G X) y) ^ 2) /
      (Fintype.card G : ℝ) ^ (n + 1) ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  induction n with
  | zero =>
    have first (g : Fin 1 → G) : orbitMean y g = g 0 • y := rfl
    simp [first, dist_smul_proj_fixed, card.ne']
  | succ n ih =>
    refine meanStep_bound n ih ?_
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right, div_le_iff₀ (by positivity)]
    have step (g : Fin (n + 1) → G) :=
      sum_dist_geo_orbit_sq_le (G := G) y (orbitMean y g) (meanStep_mem n)
    simp only [← orbitMean_snoc] at step
    refine (Finset.sum_le_sum fun g _ => step g).trans_eq ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    field_simp
    ring

end Orbit
end Hadamard
end AbcFoundations
