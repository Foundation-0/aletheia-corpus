import Ising.Shared.Pressure.Selection.Geometry

/-!
# The finite structural selector, stage F0: bond counts of the collared cube

With `n = R - 1` and `ℓ = 2n + 1` (the side of the interior `Λ_R = cube n`):

* `fss_count_card_cube`: `|Λ_R| = ℓ³`.
* `fss_count_card_dir`: the bond set `E_R` has exactly `ℓ² (ℓ + 1)` bonds in each coordinate
  direction (the direction-`d` bonds are the pairs `(x, d)` with `x` in a slab,
  `fss_count_dir_eq`).
* `fss_count_bonds_cube_subset`, `fss_count_card_crossing_le`: the bonds of `Λ_R` belong to
  `E_R`, and at most `6 ℓ²` bonds of `E_R` are not bonds of `Λ_R` (the crossing bonds).

The counts go through the slabs `fss_count_slab`, products of integer intervals.
-/

namespace Ising3D

/-- The slab `{x : a ≤ x_d ≤ b, |x_i| ≤ n for i ≠ d}`. -/
def fss_count_slab (d : Fin 3) (a b : ℤ) (n : ℕ) : Finset Site :=
  Fintype.piFinset fun i ↦ if i = d then Finset.Icc a b else Finset.Icc (-(n : ℤ)) n

/-- Membership in a slab, coordinate by coordinate. -/
theorem fss_count_mem_slab {d : Fin 3} {a b : ℤ} {n : ℕ} {x : Site} :
    x ∈ fss_count_slab d a b n ↔
      (a ≤ x d ∧ x d ≤ b) ∧ ∀ i, i ≠ d → -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  unfold fss_count_slab
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨by simpa using h d, fun i hi ↦ by simpa [hi] using h i⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i = d
    · subst hi
      simpa using h1
    · simpa [hi] using h2 i hi

/-- A slab has `(b + 1 - a) (2n + 1)²` sites. -/
theorem fss_count_card_slab (d : Fin 3) (a b : ℤ) (n : ℕ) :
    (fss_count_slab d a b n).card = (b + 1 - a).toNat * (2 * n + 1) ^ 2 := by
  have h : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  unfold fss_count_slab
  rw [Fintype.card_piFinset, Fin.prod_univ_three]
  fin_cases d <;> simp [h, Int.card_Icc] <;> ring

/-- The centred cube `[-n, n]³` has `(2n + 1)³` sites. -/
theorem fss_count_card_cube (n : ℕ) : (cube n).card = (2 * n + 1) ^ 3 := by
  have h : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  unfold cube
  rw [Fintype.card_piFinset, Fin.prod_univ_three, h]
  ring

/-- The direction-`d` bonds of `E_R` are the pairs `(x, d)` with `x` in the slab
`-(R - 1) - 1 ≤ x_d ≤ R - 1`. -/
theorem fss_count_dir_eq (R : ℕ) (d : Fin 3) :
    (fss_bonds R).filter (fun b ↦ b.2 = d) =
      (fss_count_slab d (-((R - 1 : ℕ) : ℤ) - 1) ((R - 1 : ℕ) : ℤ) (R - 1)).image
        fun x ↦ (x, d) := by
  ext ⟨x, e⟩
  simp only [Finset.mem_filter, fss_mem_bonds_iff, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨x, ?_, rfl, rfl⟩
    rw [fss_count_mem_slab]
    rcases h with h | h
    · rw [fss_mem_cube] at h
      exact ⟨⟨by linarith [(h e).1], (h e).2⟩, fun i _ ↦ h i⟩
    · rw [fss_mem_cube] at h
      refine ⟨?_, fun i hi ↦ ?_⟩
      · have := h e
        rw [fss_add_unitVec_apply] at this
        simp only [↓reduceIte] at this
        omega
      · have := h i
        rw [fss_add_unitVec_apply] at this
        simpa [hi] using this
  · rintro ⟨y, hy, rfl, rfl⟩
    refine ⟨?_, rfl⟩
    rw [fss_count_mem_slab] at hy
    by_cases h0 : -((R - 1 : ℕ) : ℤ) ≤ y d
    · left
      rw [fss_mem_cube]
      intro i
      by_cases hi : i = d
      · subst hi
        exact ⟨h0, hy.1.2⟩
      · exact hy.2 i hi
    · right
      rw [fss_mem_cube]
      intro i
      rw [fss_add_unitVec_apply]
      by_cases hi : i = d
      · subst hi
        simp only [↓reduceIte]
        omega
      · simpa [hi] using hy.2 i hi

/-- **Directional bond count.** `E_R` has `ℓ² (ℓ + 1)` bonds in each direction, `ℓ = 2(R-1) + 1`. -/
theorem fss_count_card_dir (R : ℕ) (d : Fin 3) :
    ((fss_bonds R).filter fun b ↦ b.2 = d).card =
      (2 * (R - 1) + 1) ^ 2 * (2 * (R - 1) + 2) := by
  rw [fss_count_dir_eq, Finset.card_image_of_injective _ fun x y h ↦ (Prod.mk.inj h).1,
    fss_count_card_slab]
  have : (((R - 1 : ℕ) : ℤ) + 1 - (-((R - 1 : ℕ) : ℤ) - 1)).toNat = 2 * (R - 1) + 2 := by omega
  rw [this, mul_comm]

/-- The bonds of the interior `Λ_R` belong to `E_R`. -/
theorem fss_count_bonds_cube_subset (R : ℕ) : bonds (cube (R - 1)) ⊆ fss_bonds R := fun _ hb ↦
  fss_mem_bonds_iff.2 (Or.inl (mem_bonds_iff.1 hb).1)

/-- **Crossing bonds.** At most `6 ℓ²` bonds of `E_R` are not bonds of the interior `Λ_R`. -/
theorem fss_count_card_crossing_le (R : ℕ) :
    (fss_bonds R \ bonds (cube (R - 1))).card ≤ 6 * (2 * (R - 1) + 1) ^ 2 := by
  set n : ℕ := R - 1 with hn
  have hsub : fss_bonds R \ bonds (cube n) ⊆ Finset.univ.biUnion fun d : Fin 3 ↦
      (fss_count_slab d n n n).image (fun x ↦ (x, d)) ∪
        (fss_count_slab d (-(n : ℤ) - 1) (-(n : ℤ) - 1) n).image (fun x ↦ (x, d)) := by
    rintro ⟨x, d⟩ hb
    rw [Finset.mem_sdiff, fss_mem_bonds_iff, mem_bonds_iff] at hb
    obtain ⟨h1, h2⟩ := hb
    simp only [fss_mem_cube, fss_add_unitVec_apply] at h1 h2
    refine Finset.mem_biUnion.2 ⟨d, Finset.mem_univ _, Finset.mem_union.2 ?_⟩
    have hd : ∀ i, i ≠ d → (-(n : ℤ) ≤ x i ∧ x i ≤ n) := by
      intro i hi
      rcases h1 with h | h
      · exact h i
      · simpa [hi] using h i
    by_cases hx : ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n
    · left
      refine Finset.mem_image.2 ⟨x, fss_count_mem_slab.2 ⟨⟨?_, (hx d).2⟩, hd⟩, rfl⟩
      by_contra hlt
      refine h2 ⟨hx, fun i ↦ ?_⟩
      by_cases hi : i = d
      · subst hi
        have := hx i
        simp only [↓reduceIte]
        omega
      · simpa [hi] using hx i
    · right
      have hx' : ∀ i, -(n : ℤ) ≤ x i + (if i = d then 1 else 0) ∧
          x i + (if i = d then 1 else 0) ≤ n := h1.resolve_left hx
      refine Finset.mem_image.2 ⟨x, fss_count_mem_slab.2 ⟨?_, hd⟩, rfl⟩
      have h3 := hx' d
      simp only [↓reduceIte] at h3
      have h4 : ¬ (-(n : ℤ) ≤ x d ∧ x d ≤ n) := by
        intro h4
        refine hx fun i ↦ ?_
        by_cases hi : i = d
        · subst hi
          exact h4
        · exact hd i hi
      omega
  have hc1 : ∀ d : Fin 3, (fss_count_slab d n n n).card = (2 * n + 1) ^ 2 := by
    intro d
    rw [fss_count_card_slab]
    have : ((n : ℤ) + 1 - n).toNat = 1 := by omega
    rw [this, one_mul]
  have hc2 : ∀ d : Fin 3,
      (fss_count_slab d (-(n : ℤ) - 1) (-(n : ℤ) - 1) n).card = (2 * n + 1) ^ 2 := by
    intro d
    rw [fss_count_card_slab]
    have : (-(n : ℤ) - 1 + 1 - (-(n : ℤ) - 1)).toNat = 1 := by omega
    rw [this, one_mul]
  calc (fss_bonds R \ bonds (cube n)).card
      ≤ ∑ d : Fin 3, ((fss_count_slab d n n n).image (fun x ↦ (x, d)) ∪
          (fss_count_slab d (-(n : ℤ) - 1) (-(n : ℤ) - 1) n).image (fun x ↦ (x, d))).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _d : Fin 3, ((2 * n + 1) ^ 2 + (2 * n + 1) ^ 2) := by
        refine Finset.sum_le_sum fun d _ ↦ (Finset.card_union_le _ _).trans ?_
        exact add_le_add (Finset.card_image_le.trans (hc1 d).le)
          (Finset.card_image_le.trans (hc2 d).le)
    _ = 6 * (2 * n + 1) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

end Ising3D
