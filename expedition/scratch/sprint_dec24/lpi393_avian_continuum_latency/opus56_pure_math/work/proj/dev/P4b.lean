/-! Angular projection -/
section Projection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radially weighted projection of a density seen from `x` along direction `u`. -/
noncomputable def proj (w : ℝ → ℝ) (ρ : E → ℝ) (x u : E) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), ρ (x + r • u) * w r

/-- Dilating the density about the observer rescales the projection by `α ^ (m + 1)`. -/
theorem proj_dilation (m : ℕ) (ρ : E → ℝ) (x u : E) {α : ℝ} (hα : 0 < α) :
    proj (fun r => r ^ m) (fun y => ρ (x + α⁻¹ • (y - x))) x u
      = α ^ (m + 1) * proj (fun r => r ^ m) ρ x u := by
  have hα' := hα.ne'
  have h := MeasureTheory.integral_comp_mul_left_Ioi
    (fun r : ℝ => ρ (x + r • u) * r ^ m) 0 (inv_pos.2 hα)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  have e : ∀ r : ℝ, ρ (x + α⁻¹ • (x + r • u - x)) * r ^ m
      = α ^ m * (ρ (x + (α⁻¹ * r) • u) * (α⁻¹ * r) ^ m) := by
    intro r
    rw [add_sub_cancel_left, smul_smul, mul_pow, inv_pow]; field_simp
  simp only [proj, e]
  rw [MeasureTheory.integral_const_mul, h]; ring

/-- Silhouette of a set seen from `x`: directions that meet it. -/
def shadow (x : E) (A : Set E) : Set E := {u | ∃ r : ℝ, 0 < r ∧ x + r • u ∈ A}

theorem shadow_union (x : E) (A B : Set E) : shadow x (A ∪ B) = shadow x A ∪ shadow x B := by
  ext u
  simp only [shadow, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨r, hr, h | h⟩
    · exact Or.inl ⟨r, hr, h⟩
    · exact Or.inr ⟨r, hr, h⟩
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    · exact ⟨r, hr, Or.inl h⟩
    · exact ⟨r, hr, Or.inr h⟩

/-- The silhouette is unchanged by any dilation about the observer. -/
theorem shadow_dilation (x : E) (A : Set E) {α : ℝ} (hα : 0 < α) :
    shadow x ((fun y => x + α • (y - x)) '' A) = shadow x A := by
  ext u
  simp only [shadow, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨r, hr, y, hy, h⟩
    refine ⟨α⁻¹ * r, by positivity, ?_⟩
    have h1 : r • u = α • (y - x) := by simpa using h.symm
    have : x + (α⁻¹ * r) • u = y := by
      rw [← smul_smul, h1, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]; abel
    rwa [this]
  · rintro ⟨r, hr, h⟩
    refine ⟨α * r, by positivity, _, h, ?_⟩
    rw [add_sub_cancel_left, smul_smul]

/-- Occlusion: a second body on the same ray adds nothing to the silhouette. -/
theorem shadow_occluded (x : E) {A B : Set E} {α : ℝ} (hα : 0 < α)
    (hB : B ⊆ (fun y => x + α • (y - x)) '' A) : shadow x (A ∪ B) = shadow x A := by
  rw [shadow_union, Set.union_eq_left, ← shadow_dilation x A hα]
  rintro u ⟨r, hr, h⟩
  exact ⟨r, hr, hB h⟩
end Projection
