module

public import AbelianVarieties.ThetaHeight.MinkowskiLemmas

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ThetaHeightTheory.Fresh

open Matrix

theorem exists_min {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U0 : Matrix (Fin g) (Fin g) ℤ, IsUnit U0.det ∧
      ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → diagProd U0 Y ≤ diagProd U Y := by
  obtain ⟨l, hl, hlow⟩ := exists_quad_lower hY
  set m0 := min l 1 with hm0
  have hyp445 : 0 < m0 := lt_min hl one_pos
  have hm0le : m0 ≤ 1 := min_le_right _ _
  have factor_ge : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ i, m0 ≤ congr U Y i i := by
    intro U hU i
    rw [congr_apply]
    have h1 := one_le_col_sq hU i
    have h2 := hlow (col U i)
    have h3 : m0 ≤ l := min_le_left _ _
    nlinarith
  set L := m0 ^ g with hL
  have hLpos : 0 < L := pow_pos hyp445 g
  have key : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ j, congr U Y j j * L ≤ diagProd U Y := by
    intro U hU j
    rw [diagProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply mul_le_mul_of_nonneg_left _ (diag_pos hY hU j).le
    calc L = m0 ^ g := rfl
      _ ≤ m0 ^ (Finset.univ.erase j).card := by
        apply pow_le_pow_of_le_one hyp445.le hm0le
        calc (Finset.univ.erase j).card ≤ Finset.univ.card := Finset.card_erase_le
          _ = g := by simp
      _ = ∏ _i ∈ Finset.univ.erase j, m0 := (Finset.prod_const _).symm
      _ ≤ ∏ i ∈ Finset.univ.erase j, congr U Y i i :=
        Finset.prod_le_prod₀ (fun _ _ => hyp445.le) (fun i _ => factor_ge U hU i)
  set K : ℤ := ⌈diagProd 1 Y / L / l⌉ with hK
  have bound : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → diagProd U Y ≤ diagProd 1 Y →
      ∀ k j, U k j ∈ Set.Icc (-K) K := by
    intro U hU hP k j
    have h1 : congr U Y j j ≤ diagProd 1 Y / L := by
      rw [le_div_iff₀ hLpos]; exact (key U hU j).trans hP
    have h2 : col U j ⬝ᵥ col U j ≤ diagProd 1 Y / L / l := by
      rw [le_div_iff₀ hl]
      have := hlow (col U j)
      rw [congr_apply] at h1
      linarith
    have h3 : |(U k j : ℝ)| ≤ (K : ℝ) := by
      have a := abs_le_sq_int (U k j)
      have b := col_entry_sq_le U j k
      have c := Int.le_ceil (diagProd 1 Y / L / l)
      simp only [col] at b
      linarith
    have h4 : |U k j| ≤ K := by
      rw [← Int.cast_abs] at h3; exact_mod_cast h3
    exact abs_le.mp h4
  let S : Set (Matrix (Fin g) (Fin g) ℤ) := {U | IsUnit U.det ∧ diagProd U Y ≤ diagProd 1 Y}
  have hfin : S.Finite := by
    have hbox : (Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Set.Icc (-K) K).Finite :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine hbox.subset ?_
    intro U hU
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro k j
    exact bound U hU.1 hU.2 k j
  have h1S : (1 : Matrix (Fin g) (Fin g) ℤ) ∈ S := ⟨by simp, le_rfl⟩
  obtain ⟨U0, hU0, hmin⟩ := Set.exists_min_image S (fun U => diagProd U Y) hfin ⟨1, h1S⟩
  refine ⟨U0, hU0.1, fun U hU => ?_⟩
  by_cases h : diagProd U Y ≤ diagProd 1 Y
  · exact hmin U ⟨hU, h⟩
  · exact (hmin 1 h1S).trans (le_of_not_ge h)

theorem two_abs_le_of_min {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (hmin : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → diagProd U Y ≤ diagProd V Y)
    (i j : Fin g) (hij : i ≠ j) : 2 * |congr U Y i j| ≤ congr U Y i i := by
  have step : ∀ s : ℤ, s ^ 2 = 1 → 0 ≤ 2 * (s : ℝ) * congr U Y i j + congr U Y i i := by
    intro s hs
    have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
    set V := updateCol U j (fun k => U k j + s • U k i) with hVdef
    have hV : IsUnit V.det := by
      rw [hVdef, det_updateCol_add_smul_self U hij.symm s]; exact hU
    have hcolV : ∀ k, k ≠ j → col V k = col U k := by
      intro k hk; ext m; simp [hVdef, col, updateCol_apply, hk]
    have hcolVj : col V j = col U j + (s : ℝ) • col U i := by
      ext m; simp [hVdef, col, updateCol_apply]
    have hdiag : ∀ k, k ≠ j → congr V Y k k = congr U Y k k := by
      intro k hk; rw [congr_apply, congr_apply, hcolV k hk]
    have hjj : congr V Y j j =
        congr U Y j j + 2 * (s : ℝ) * congr U Y i j + (s : ℝ) ^ 2 * congr U Y i i := by
      rw [congr_apply, congr_apply, congr_apply, congr_apply, hcolVj]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [quad_symm hY.1 (col U j) (col U i)]
      ring
    have hP := hmin V hV
    rw [diagProd, diagProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at hP
    have hrest : ∏ k ∈ Finset.univ.erase j, congr V Y k k = ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_congr rfl fun k hk => hdiag k (Finset.ne_of_mem_erase hk)
    rw [hrest] at hP
    have hpos : 0 < ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_pos fun k _ => diag_pos hY hU k
    have h1 := le_of_mul_le_mul_right hP hpos
    rw [hjj, hs'] at h1
    linarith
  have a := step 1 (by norm_num)
  have b := step (-1) (by norm_num)
  push_cast at a b
  rcases abs_cases (congr U Y i j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem congr_submatrix {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) (i j : Fin g) :
    congr (U.submatrix id σ) Y i j = congr U Y (σ i) (σ j) := by
  rw [congr_apply, congr_apply]
  rfl

theorem isUnit_det_submatrix {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (σ : Equiv.Perm (Fin g)) : IsUnit (U.submatrix id σ).det := by
  rw [det_permute']
  exact (Units.isUnit _).map (Int.castRingHom ℤ) |>.mul hU

theorem diagProd_submatrix {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) : diagProd (U.submatrix id σ) Y = diagProd U Y := by
  simp only [diagProd, congr_submatrix]
  exact Equiv.prod_comp σ (fun i => congr U Y i i)

end ThetaHeightTheory.Fresh
