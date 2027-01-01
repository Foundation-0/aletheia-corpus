import Ising.Shared.Pressure.Selection.Definitions

/-!
# The finite structural selector, stage F0: geometry of the collared cube and single spin flips

* Membership: the interior `Λ_R = cube (R - 1)` lies in `Ω_R` (`fss_cube_subset_omega`), and so
  do the six neighbours of an interior site (`fss_add_mem_omega`, `fss_sub_mem_omega`); a bond
  belongs to `E_R` iff one of its ends is interior (`fss_mem_bonds_iff`), so the six bonds at an
  interior site belong to `E_R` (`fss_star_mem_bonds`) and so do the reference bonds
  (`fss_zero_bond_mem`).
* Nesting: `Ω_R ⊆ Λ_{R+1} ⊆ Ω_{R+1}` (`fss_omega_subset_cube`, `fss_omega_subset_succ`) and
  `E_R ⊆ E_{R+1}` (`fss_bonds_subset_succ`).
* Single spin flips: `fss_spin_flip`, and the change of a bond sum under the flip of a site all
  of whose six bonds belong to the bond set (`fss_sum_bondSpin_flip`).
* Locality of bond variables: `fss_bondSpin_congr`, `fss_abs_bondSpin`.
-/

namespace Ising3D

/-- Membership in a centred cube, coordinate by coordinate. -/
theorem fss_mem_cube {n : ℕ} {x : Site} : x ∈ cube n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp [cube, Fintype.mem_piFinset]

/-- The coordinates of `x + e_d`. -/
theorem fss_add_unitVec_apply (x : Site) (d i : Fin 3) :
    (x + unitVec d) i = x i + if i = d then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

/-- The coordinates of `x - e_d`. -/
theorem fss_sub_unitVec_apply (x : Site) (d i : Fin 3) :
    (x - unitVec d) i = x i - if i = d then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

/-- The origin lies in every centred cube. -/
theorem fss_zero_mem_cube (n : ℕ) : (0 : Site) ∈ cube n := by
  rw [fss_mem_cube]
  intro i
  simp

/-- The interior `Λ_R` lies in the collared region `Ω_R`. -/
theorem fss_cube_subset_omega (R : ℕ) : cube (R - 1) ⊆ fss_omega R :=
  Finset.subset_union_left

/-- The forward neighbours of an interior site lie in `Ω_R`. -/
theorem fss_add_mem_omega {R : ℕ} {x : Site} (hx : x ∈ cube (R - 1)) (d : Fin 3) :
    x + unitVec d ∈ fss_omega R :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)⟩)

/-- The backward neighbours of an interior site lie in `Ω_R`. -/
theorem fss_sub_mem_omega {R : ℕ} {x : Site} (hx : x ∈ cube (R - 1)) (d : Fin 3) :
    x - unitVec d ∈ fss_omega R :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, Finset.mem_univ _,
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩)

/-- A site lies in `Ω_R` iff it is interior or a neighbour of an interior site. -/
theorem fss_mem_omega_iff {R : ℕ} {y : Site} :
    y ∈ fss_omega R ↔ y ∈ cube (R - 1) ∨
      ∃ d : Fin 3, y - unitVec d ∈ cube (R - 1) ∨ y + unitVec d ∈ cube (R - 1) := by
  constructor
  · intro hy
    rcases Finset.mem_union.1 hy with h | h
    · exact Or.inl h
    · obtain ⟨d, -, hd⟩ := Finset.mem_biUnion.1 h
      rcases Finset.mem_union.1 hd with h' | h'
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h'
        exact Or.inr ⟨d, Or.inl (by simpa using hx)⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h'
        exact Or.inr ⟨d, Or.inr (by simpa using hx)⟩
  · rintro (h | ⟨d, h | h⟩)
    · exact fss_cube_subset_omega R h
    · simpa using fss_add_mem_omega h d
    · simpa using fss_sub_mem_omega h d

/-- A bond belongs to `E_R` iff at least one of its ends is interior. -/
theorem fss_mem_bonds_iff {R : ℕ} {b : Bond} :
    b ∈ fss_bonds R ↔ b.1 ∈ cube (R - 1) ∨ b.1 + unitVec b.2 ∈ cube (R - 1) := by
  unfold fss_bonds
  rw [Finset.mem_filter, mem_bonds_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with h | h
  · exact ⟨fss_cube_subset_omega R h, fss_add_mem_omega h b.2⟩
  · exact ⟨by simpa using fss_sub_mem_omega h b.2, fss_cube_subset_omega R h⟩

/-- Both ends of a bond of `E_R` lie in `Ω_R`. -/
theorem fss_bonds_ends {R : ℕ} {b : Bond} (hb : b ∈ fss_bonds R) :
    b.1 ∈ fss_omega R ∧ b.1 + unitVec b.2 ∈ fss_omega R := by
  unfold fss_bonds at hb
  exact mem_bonds_iff.1 (Finset.mem_filter.1 hb).1

/-- The six bonds at an interior site belong to `E_R`. -/
theorem fss_star_mem_bonds {R : ℕ} {x : Site} (hx : x ∈ cube (R - 1)) (d : Fin 3) :
    (x, d) ∈ fss_bonds R ∧ (x - unitVec d, d) ∈ fss_bonds R := by
  constructor
  · exact fss_mem_bonds_iff.2 (Or.inl hx)
  · exact fss_mem_bonds_iff.2 (Or.inr (by simpa using hx))

/-- The reference bonds `(0, d)` belong to `E_R`. -/
theorem fss_zero_bond_mem (R : ℕ) (d : Fin 3) : ((0 : Site), d) ∈ fss_bonds R :=
  (fss_star_mem_bonds (fss_zero_mem_cube (R - 1)) d).1

/-- `Ω_R ⊆ Λ_{R+1} = cube R` for `R ≥ 1`. -/
theorem fss_omega_subset_cube {R : ℕ} (hR : 1 ≤ R) : fss_omega R ⊆ cube R := by
  intro y hy
  have hc : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := by omega
  rw [fss_mem_omega_iff] at hy
  rw [fss_mem_cube]
  rcases hy with h | ⟨d, h | h⟩
  · rw [fss_mem_cube] at h
    intro i
    have := h i
    omega
  · rw [fss_mem_cube] at h
    intro i
    have := h i
    rw [fss_sub_unitVec_apply] at this
    split_ifs at this <;> omega
  · rw [fss_mem_cube] at h
    intro i
    have := h i
    rw [fss_add_unitVec_apply] at this
    split_ifs at this <;> omega

/-- The collared regions are nested: `Ω_R ⊆ Ω_{R+1}` for `R ≥ 1`. -/
theorem fss_omega_subset_succ {R : ℕ} (hR : 1 ≤ R) : fss_omega R ⊆ fss_omega (R + 1) :=
  (fss_omega_subset_cube hR).trans (fss_cube_subset_omega (R + 1))

/-- The bond sets are nested: `E_R ⊆ E_{R+1}`. -/
theorem fss_bonds_subset_succ (R : ℕ) : fss_bonds R ⊆ fss_bonds (R + 1) := by
  intro b hb
  rw [fss_mem_bonds_iff] at hb ⊢
  have hsub : cube (R - 1) ⊆ cube (R + 1 - 1) := cube_subset_cube (by omega)
  exact hb.imp (fun h ↦ hsub h) (fun h ↦ hsub h)

/-- The spin at `y` after flipping the site `x`. -/
theorem fss_spin_flip (S : Finset Site) (x y : Site) :
    spin (symmDiff S {x}) y = if y = x then -spin S y else spin S y := by
  rw [spin_symmDiff]
  by_cases h : y = x <;> simp [spin, h]

/-- A bond variable depends only on the configuration at the two ends of the bond. -/
theorem fss_bondSpin_congr {b : Bond} {S S' : Finset Site} (h1 : b.1 ∈ S ↔ b.1 ∈ S')
    (h2 : b.1 + unitVec b.2 ∈ S ↔ b.1 + unitVec b.2 ∈ S') : bondSpin b S = bondSpin b S' := by
  simp only [bondSpin, spin, h1, h2]

/-- Bond variables are `±1`. -/
theorem fss_abs_bondSpin (b : Bond) (S : Finset Site) : |bondSpin b S| = 1 := by
  rw [bondSpin, abs_mul, abs_spin, abs_spin, mul_one]

/-- A site is not its own forward neighbour. -/
theorem fss_add_unitVec_ne (x : Site) (d : Fin 3) : x + unitVec d ≠ x := by
  intro h
  have := congrFun h d
  rw [fss_add_unitVec_apply] at this
  simp at this

/-- **Single spin flip.** If all six bonds at `x` belong to the bond set `E`, flipping `x`
changes the bond sum by `-2 σ_x Σ_d (σ_{x + e_d} + σ_{x - e_d})`. -/
theorem fss_sum_bondSpin_flip (E : Finset Bond) (x : Site)
    (hE : ∀ d : Fin 3, (x, d) ∈ E ∧ (x - unitVec d, d) ∈ E) (S : Finset Site) :
    ∑ b ∈ E, bondSpin b (symmDiff S {x}) = ∑ b ∈ E, bondSpin b S -
      2 * spin S x * ∑ d : Fin 3, (spin S (x + unitVec d) + spin S (x - unitVec d)) := by
  have hpt : ∀ b : Bond, bondSpin b (symmDiff S {x}) = bondSpin b S -
      2 * ((if b.1 = x then bondSpin b S else 0) +
        (if b.1 + unitVec b.2 = x then bondSpin b S else 0)) := by
    rintro ⟨y, d⟩
    simp only [bondSpin, fss_spin_flip]
    by_cases h1 : y = x
    · subst h1
      have h2 : y + unitVec d ≠ y := fss_add_unitVec_ne y d
      simp only [h2, ↓reduceIte]
      ring
    · by_cases h2 : y + unitVec d = x
      · simp only [h1, h2, ↓reduceIte]
        ring
      · simp only [h1, h2, ↓reduceIte]
        ring
  have hA : ∑ b ∈ E, (if b.1 = x then bondSpin b S else 0) =
      ∑ d : Fin 3, spin S x * spin S (x + unitVec d) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun b ↦ b.2) (fun d ↦ (x, d)) (fun _ _ ↦ Finset.mem_univ _)
      (fun d _ ↦ Finset.mem_filter.2 ⟨(hE d).1, rfl⟩) ?_ (fun _ _ ↦ rfl) ?_
    · rintro ⟨y, d⟩ hb
      have : y = x := (Finset.mem_filter.1 hb).2
      rw [this]
    · rintro ⟨y, d⟩ hb
      have : y = x := (Finset.mem_filter.1 hb).2
      rw [this]
      rfl
  have hB : ∑ b ∈ E, (if b.1 + unitVec b.2 = x then bondSpin b S else 0) =
      ∑ d : Fin 3, spin S x * spin S (x - unitVec d) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun b ↦ b.2) (fun d ↦ (x - unitVec d, d))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun d _ ↦ Finset.mem_filter.2 ⟨(hE d).2, by simp⟩) ?_ (fun _ _ ↦ rfl) ?_
    · rintro ⟨y, d⟩ hb
      have : y + unitVec d = x := (Finset.mem_filter.1 hb).2
      rw [← this]
      simp
    · rintro ⟨y, d⟩ hb
      have : y + unitVec d = x := (Finset.mem_filter.1 hb).2
      simp only [bondSpin, this]
      rw [← this]
      simp [mul_comm]
  rw [Finset.sum_congr rfl fun b _ ↦ hpt b, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, hA, hB, ← Finset.sum_add_distrib]
  simp only [← mul_add, ← Finset.mul_sum]
  ring

/-- The flip of an interior site changes the collar Hamiltonian by
`-2 σ_x Σ_d (σ_{x + e_d} + σ_{x - e_d})`. -/
theorem fss_ham_flip {R : ℕ} {x : Site} (hx : x ∈ cube (R - 1)) (S : Finset Site) :
    fss_ham R (symmDiff S {x}) = fss_ham R S -
      2 * spin S x * ∑ d : Fin 3, (spin S (x + unitVec d) + spin S (x - unitVec d)) :=
  fss_sum_bondSpin_flip (fss_bonds R) x (fun d ↦ fss_star_mem_bonds hx d) S

/-! ### Elementary bounds on feasible witnesses -/

/-- The bond means of a feasible witness lie in `[-1, 1]`. -/
theorem fss_abs_mean_le_one {R : ℕ} {K : ℝ} {P : Finset Site → ℝ} (hP : P ∈ fss_feasible R K)
    (b : Bond) : |fss_mean R P b| ≤ 1 := by
  obtain ⟨-, hnn, hsum, -, -⟩ := hP
  unfold fss_mean
  calc |∑ S ∈ (fss_omega R).powerset, P S * bondSpin b S|
      ≤ ∑ S ∈ (fss_omega R).powerset, |P S * bondSpin b S| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ (fss_omega R).powerset, P S := Finset.sum_congr rfl fun S hS ↦ by
        rw [abs_mul, fss_abs_bondSpin, mul_one, abs_of_nonneg (hnn S hS)]
    _ = 1 := hsum

/-- The energy of a feasible witness lies in `[-3, 3]`. -/
theorem fss_abs_obj_le {R : ℕ} {K : ℝ} {P : Finset Site → ℝ} (hP : P ∈ fss_feasible R K) :
    |fss_obj R P| ≤ 3 := by
  unfold fss_obj
  calc |∑ d : Fin 3, fss_mean R P (0, d)| ≤ ∑ d : Fin 3, |fss_mean R P (0, d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ fss_abs_mean_le_one hP _
    _ = 3 := by simp

/-- The feasible energies are bounded below (by `-3`). -/
theorem fss_bddBelow_obj (R : ℕ) (K : ℝ) : BddBelow (fss_obj R '' fss_feasible R K) :=
  ⟨-3, by
    rintro _ ⟨P, hP, rfl⟩
    exact (abs_le.1 (fss_abs_obj_le hP)).1⟩

/-- The feasible energies are bounded above (by `3`). -/
theorem fss_bddAbove_obj (R : ℕ) (K : ℝ) : BddAbove (fss_obj R '' fss_feasible R K) :=
  ⟨3, by
    rintro _ ⟨P, hP, rfl⟩
    exact (abs_le.1 (fss_abs_obj_le hP)).2⟩

/-- Every feasible energy is at least `L_R`. -/
theorem fss_L_le_obj {R : ℕ} {K : ℝ} {P : Finset Site → ℝ} (hP : P ∈ fss_feasible R K) :
    fss_L R K ≤ fss_obj R P :=
  csInf_le (fss_bddBelow_obj R K) ⟨P, hP, rfl⟩

/-- Every feasible energy is at most `U_R`. -/
theorem fss_obj_le_U {R : ℕ} {K : ℝ} {P : Finset Site → ℝ} (hP : P ∈ fss_feasible R K) :
    fss_obj R P ≤ fss_U R K :=
  le_csSup (fss_bddAbove_obj R K) ⟨P, hP, rfl⟩

end Ising3D
