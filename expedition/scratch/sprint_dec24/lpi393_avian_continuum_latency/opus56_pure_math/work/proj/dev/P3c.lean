section Flutter
/-- Squared distances of the planar points (1,1), (3,3), (4,3), (3,0), (0,2). -/
def flock5 (i j : Fin 5) : ℤ :=
  ((![1, 3, 4, 3, 0] : Fin 5 → ℤ) i - (![1, 3, 4, 3, 0] : Fin 5 → ℤ) j) ^ 2
    + ((![1, 3, 3, 0, 2] : Fin 5 → ℤ) i - (![1, 3, 3, 0, 2] : Fin 5 → ℤ) j) ^ 2

/-- Complex Laplacian matrix of the directed relation with `k = 2`. -/
noncomputable def flock5Lap : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => ((lap (adj (knn flock5 2)) i j : ℝ) : ℂ)

/-- Adjacency table of the relation. -/
def flock5Table : Fin 5 → Fin 5 → ℕ :=
  ![![0, 0, 0, 1, 1], ![1, 0, 1, 0, 0], ![0, 1, 0, 1, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]]

/-- The table is computed from the distances by evaluation. -/
theorem flock5_table (i j : Fin 5) :
    flock5Table i j = if knn flock5 2 i j then 1 else 0 := by
  revert i j; decide

/-- The matrix written out. -/
theorem flock5Lap_eq : flock5Lap = !![2, 0, 0, -1, -1; -1, 2, -1, 0, 0; 0, -1, 2, -1, 0;
    -1, -1, 0, 2, 0; -1, -1, 0, 0, 2] := by
  have h : ∀ i j, adj (knn flock5 2) i j = (flock5Table i j : ℝ) := by
    intro i j; rw [flock5_table, adj]; split_ifs <;> simp
  ext i j
  simp only [flock5Lap, lap, h]
  fin_cases i <;> fin_cases j <;> simp [flock5Table, Fin.sum_univ_five] <;> norm_num

/-- A nearest-neighbour relation of five planar points has a non-real Laplacian eigenvalue. -/
theorem directed_knn_complex_eigenvalue :
    ∃ (mu : ℂ) (u : Fin 5 → ℂ), u ≠ 0 ∧ mu.im ≠ 0 ∧ flock5Lap *ᵥ u = mu • u := by
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Set.Icc (0 : ℝ) 1, r ^ 3 + 2 * r ^ 2 + r - 1 = 0 := by
    have hc : ContinuousOn (fun r : ℝ => r ^ 3 + 2 * r ^ 2 + r - 1) (Set.Icc 0 1) := by fun_prop
    exact intermediate_value_Icc zero_le_one hc ⟨by norm_num, by norm_num⟩
  have hrpos : 0 < r := lt_of_le_of_ne hr.1 fun h => by rw [← h] at hr0; norm_num at hr0
  set s := √(3 * r ^ 2 + 4 * r) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 3 * r ^ 2 + 4 * r := Real.sq_sqrt (by positivity)
  set m : ℂ := -(r + 2) / 2 + s / 2 * Complex.I with hm
  have hs2' : (s : ℂ) ^ 2 = 3 * r ^ 2 + 4 * r := by exact_mod_cast hs2
  have hr0' : (r : ℂ) ^ 3 + 2 * r ^ 2 + r - 1 = 0 := by exact_mod_cast hr0
  have hq : m ^ 2 + (r + 2) * m + (r + 1) ^ 2 = 0 := by
    rw [hm]; linear_combination (s : ℂ) ^ 2 / 4 * Complex.I_sq - hs2' / 4
  have hcub : m ^ 3 + 2 * m ^ 2 + m - 1 = 0 := by linear_combination (m - r) * hq + hr0'
  have him : m.im = s / 2 := by
    have : m = ((-(r + 2) / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hm]; push_cast; ring
    rw [this]; simp
  refine ⟨2 - m, ![2, m ^ 2 - 2, m ^ 3 - 2 * m - 2, m, m], ?_, ?_, ?_⟩
  · intro h; simpa using congrFun h 0
  · rw [Complex.sub_im, him]; simp; exact hs0.ne'
  · rw [flock5Lap_eq]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
      first | ring1 | linear_combination (m - 2) * hcub

/-- Without friction this directed flock has a growing mode, for every stiffness and inertia. -/
theorem directed_flock_flutter {χ J : ℝ} (hχ : 0 < χ) (hJ : 0 < J) :
    ∃ (z : ℂ) (u : Fin 5 → ℂ), u ≠ 0 ∧ 0 < z.re ∧
      (χ : ℂ) • (z ^ 2 • u) + (J : ℂ) • flock5Lap *ᵥ u = 0 := by
  obtain ⟨mu, u, hu, him, hL⟩ := directed_knn_complex_eigenvalue
  have hc : (χ : ℂ) ≠ 0 := by exact_mod_cast hχ.ne'
  have hq : J / χ * mu.im ≠ 0 := mul_ne_zero (div_pos hJ hχ).ne' him
  obtain ⟨z, hz, hp⟩ := complex_mode_undamped_unstable (p := J / χ * mu.re) hq
  have e : (⟨J / χ * mu.re, J / χ * mu.im⟩ : ℂ) = J / χ * mu := by
    rw [show (J / χ * mu : ℂ) = ((J / χ : ℝ) : ℂ) * mu by push_cast; ring]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
    · rw [Complex.im_ofReal_mul]
  rw [e] at hz
  refine ⟨z, u, hu, hp, ?_⟩
  rw [hL]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have : (χ : ℂ) * z ^ 2 + J * mu = 0 := by
    have h1 : (χ : ℂ) * (z ^ 2 + J / χ * mu) = 0 := by rw [hz, mul_zero]
    field_simp at h1; linear_combination h1
  linear_combination u i * this
end Flutter
