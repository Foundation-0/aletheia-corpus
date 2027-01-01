import Ising.PaperII.MagneticField.Matchings.GadgetBasic

/-!
# Stage ExAL (local gadget): the matrices of the decorated torus

The matrices of the seven-port matching representation (`field:app-matching`, tex l.4024-4031):

* the local matrix `A₀ = exAL_A0` is skew-symmetric with zero diagonal (`exAL_A0_isAlt`) and
  compatible with ring homomorphisms (`exAL_A0_map`);
* the unsigned matrix `W_L(v, q)` and the skew matrix `A_L(v, q)` are compatible with ring
  homomorphisms (`exAL_WL_map`, `exAL_AL_map`, and `exAL_A_map` for the matrix over `ℤ[v, q]`),
  and `A_L(v, q)` is skew-symmetric with zero diagonal (`exAL_AL_isAlt`);
* the explicit form of `A_L(v, q)` (`exAL_AL_apply`), for every `L ≥ 1`: the block-diagonal copy
  of `A₀`, plus `±v` on the oriented physical edges, plus `±q` on the field edges oriented by
  increasing lexicographic cell order;
* at `v = q = 0` only the block-diagonal copy of `A₀` remains (`exAL_AL_zero_apply`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The local matrix -/

/-- `A₀` is skew-symmetric with zero diagonal. -/
theorem exAL_A0_isAlt (R : Type*) [CommRing R] : cubAI_IsAlt (exAL_A0 R) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [exAL_A0, Matrix.of_apply]
    rw [Sym2.eq_swap]
    by_cases h : s(i, j) ∈ exAL_localEdges
    · have hij : i ≠ j := by
        rintro rfl
        exact exAL_diag_notMem i h
      rcases lt_or_gt_of_ne hij with hl | hl
      · simp [h, hl, not_lt_of_gt hl]
      · simp [h, hl, not_lt_of_gt hl]
    · simp [h]
  · simp [exAL_A0, exAL_diag_notMem]

/-- `A₀` is compatible with ring homomorphisms. -/
theorem exAL_A0_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (exAL_A0 R).map f = exAL_A0 S := by
  ext α β
  simp only [exAL_A0, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The entry `(A₀)_{αβ}` vanishes when `{α, β}` is not a local edge of the gadget. -/
theorem exAL_en_A0_notMem (R : Type*) [CommRing R] {α β : Fin 22}
    (h : s(α, β) ∉ exAL_localEdges) : exAL_A0 R α β = 0 := by
  simp [exAL_A0, h]

/-! ### The matrices of the decorated torus -/

/-- `W_L(v, q)` is compatible with ring homomorphisms. -/
theorem exAL_WL_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {L : ℕ} [NeZero L]
    (v q : R) : (exAL_WL R L v q).map f = exAL_WL S L (f v) (f q) := by
  ext x y
  simp only [exAL_WL, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- `A_L(v, q)` is skew-symmetric with zero diagonal. -/
theorem exAL_AL_isAlt (R : Type*) [CommRing R] {L : ℕ} [NeZero L] (v q : R) :
    cubAI_IsAlt (exAL_AL R L v q) :=
  cubAI_signMat_isAlt _ _

/-- `A_L(v, q)` is compatible with ring homomorphisms. -/
theorem exAL_AL_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {L : ℕ} [NeZero L]
    (v q : R) : (exAL_AL R L v q).map f = exAL_AL S L (f v) (f q) := by
  unfold exAL_AL
  rw [← exAL_WL_map f v q]
  ext x y
  simp only [cubAI_signMat, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The image of the matrix `A_L` over `ℤ[v, q]` under a ring homomorphism `f` is the matrix
`A_L(f v, f q)`. -/
theorem exAL_A_map {S : Type*} [CommRing S] (f : MvPolynomial (Fin 2) ℤ →+* S) {L : ℕ}
    [NeZero L] :
    (exAL_A L).map f = exAL_AL S L (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) :=
  exAL_AL_map f (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- **Explicit form of `A_L(v, q)`** (every `L ≥ 1`): the entry from `(u, α)` to `(w, β)` is
`(A₀)_{αβ}` if `u = w`, plus `v` if `(α, β) = (a_i, b_i)` and `w = u + e_i`, minus `v` if
`(α, β) = (b_i, a_i)` and `u = w + e_i`, plus `q` if `α = β = 13` and `u` precedes `w` in the
lexicographic order of the cells, minus `q` if `α = β = 13` and `w` precedes `u`. -/
theorem exAL_AL_apply (R : Type*) [CommRing R] {L : ℕ} [NeZero L] (v q : R)
    (x y : exAL_Vtx L) :
    exAL_AL R L v q x y =
      (if exAL_site x = exAL_site y then exAL_A0 R (exAL_label x) (exAL_label y) else 0) +
        ∑ i : Fin 3,
          ((if exAL_label x = exAL_out i ∧ exAL_label y = exAL_in i ∧
              exAL_site y = exAL_site x + infraUnit L i then v else 0) -
            (if exAL_label x = exAL_in i ∧ exAL_label y = exAL_out i ∧
              exAL_site x = exAL_site y + infraUnit L i then v else 0)) +
        ((if exAL_label x = 13 ∧ exAL_label y = 13 ∧
            exAL_ckey L (exAL_site x) < exAL_ckey L (exAL_site y) then q else 0) -
          (if exAL_label x = 13 ∧ exAL_label y = 13 ∧
            exAL_ckey L (exAL_site y) < exAL_ckey L (exAL_site x) then q else 0)) := by
  set P : Fin 3 → Prop := fun i ↦ exAL_label x = exAL_out i ∧ exAL_label y = exAL_in i ∧
    exAL_site y = exAL_site x + infraUnit L i with hPdef
  set Q : Fin 3 → Prop := fun i ↦ exAL_label x = exAL_in i ∧ exAL_label y = exAL_out i ∧
    exAL_site x = exAL_site y + infraUnit L i with hQdef
  have hsum : ∑ i : Fin 3, ((if P i then v else 0) - (if Q i then v else 0)) =
      (if ∃ i, P i then v else 0) - (if ∃ i, Q i then v else 0) := by
    rw [Finset.sum_sub_distrib, cubAK_sum_ite_unique P _ v, cubAK_sum_ite_unique Q _ v]
    · exact fun i j hi hj ↦ exAL_in_injective (hi.1.symm.trans hj.1)
    · exact fun i j hi hj ↦ exAL_out_injective (hi.1.symm.trans hj.1)
  rw [hsum]
  have hyx : (∃ i : Fin 3, exAL_label y = exAL_in i ∧ exAL_label x = exAL_out i ∧
      exAL_site y = exAL_site x + infraUnit L i) ↔ ∃ i, P i :=
    ⟨fun ⟨i, h1, h2, h3⟩ ↦ ⟨i, h2, h1, h3⟩, fun ⟨i, h1, h2, h3⟩ ↦ ⟨i, h2, h1, h3⟩⟩
  have hPQ : ∀ i j, P i → ¬ Q j := fun i j hi hj ↦ exAL_out_ne_in i j (hi.1.symm.trans hj.1)
  have hexy : exAL_eps L x y = if ∃ i, Q i then -1 else 1 := rfl
  have heyx : exAL_eps L y x = if ∃ i, P i then -1 else 1 := by
    unfold exAL_eps
    rw [if_congr hyx rfl rfl]
  unfold exAL_AL cubAI_signMat exAL_WL
  simp only [Matrix.of_apply]
  rw [show s(y, x) = s(x, y) from Sym2.eq_swap, hexy, heyx]
  by_cases hl : s(x, y) ∈ exAL_localSet L
  · -- a local edge: the two ends lie in one cell
    obtain ⟨hs, he⟩ := (exAL_mk_mem_localSet x y).mp hl
    have hnP : ¬ ∃ i, P i := fun ⟨i, h1, h2, _⟩ ↦
      exAL_out_in_notMem i i (by rw [← h1, ← h2]; exact he)
    have hnQ : ¬ ∃ i, Q i := fun ⟨i, h1, h2, _⟩ ↦
      exAL_in_out_notMem i i (by rw [← h1, ← h2]; exact he)
    have hxy : x < y ↔ exAL_label x < exAL_label y := by
      rw [← exAL_cell_site_label x, ← exAL_cell_site_label y, ← hs, exAL_cell_lt_cell_iff]
      rfl
    have hyx2 : y < x ↔ exAL_label y < exAL_label x := by
      rw [← exAL_cell_site_label x, ← exAL_cell_site_label y, ← hs, exAL_cell_lt_cell_iff]
      rfl
    have hne : exAL_label x ≠ exAL_label y := by
      intro h
      rw [h] at he
      exact exAL_diag_notMem _ he
    simp only [hl, hnP, hnQ, hs, ↓reduceIte, exAL_A0, Matrix.of_apply, he, hxy, hyx2, sub_self,
      add_zero, lt_self_iff_false, and_false]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h]
    · simp [h, not_lt_of_gt h]
  · have hA0 : (if exAL_site x = exAL_site y then exAL_A0 R (exAL_label x) (exAL_label y)
        else 0) = 0 := by
      split_ifs with hs
      · exact exAL_en_A0_notMem R fun he ↦ hl ((exAL_mk_mem_localSet x y).mpr ⟨hs, he⟩)
      · rfl
    rw [hA0, zero_add]
    simp only [hl, ↓reduceIte]
    by_cases hp : s(x, y) ∈ exAL_physSet L
    · -- a physical edge: the labels are `a_i`, `b_i`, never the field stub
      obtain ⟨i, hi⟩ := (exAL_mk_mem_physSet x y).mp hp
      simp only [hp, ↓reduceIte]
      rcases hi with hi | hi
      · have hP : ∃ i, P i := ⟨i, hi⟩
        have hnQ : ¬ ∃ j, Q j := fun ⟨j, hj⟩ ↦ hPQ i j hi hj
        have hne : x ≠ y := fun h ↦ exAL_out_ne_in i i (hi.1.symm.trans (h ▸ hi.2.1))
        have hfs : exAL_label x ≠ 13 := fun h ↦ exAL_out_ne_fs i (hi.1.symm.trans h)
        simp only [hP, hnQ, hfs, ↓reduceIte, sub_zero, false_and, add_zero]
        rcases lt_or_gt_of_ne hne with h | h
        · simp [h]
        · simp [h, not_lt_of_gt h]
      · have hQ : ∃ i, Q i := ⟨i, hi⟩
        have hnP : ¬ ∃ j, P j := fun ⟨j, hj⟩ ↦ hPQ j i hj hi
        have hne : x ≠ y := fun h ↦ exAL_out_ne_in i i (hi.2.1.symm.trans (h ▸ hi.1))
        have hfs : exAL_label x ≠ 13 := fun h ↦ exAL_in_ne_fs i (hi.1.symm.trans h)
        simp only [hQ, hnP, hfs, ↓reduceIte, zero_sub, false_and, sub_zero, add_zero]
        rcases lt_or_gt_of_ne hne with h | h
        · simp [h]
        · simp [h, not_lt_of_gt h]
    · have hnP : ¬ ∃ i, P i := fun ⟨i, hi⟩ ↦ hp ((exAL_mk_mem_physSet x y).mpr ⟨i, Or.inl hi⟩)
      have hnQ : ¬ ∃ i, Q i := fun ⟨i, hi⟩ ↦ hp ((exAL_mk_mem_physSet x y).mpr ⟨i, Or.inr hi⟩)
      simp only [hp, hnP, hnQ, ↓reduceIte, sub_self, zero_add]
      by_cases hf : s(x, y) ∈ exAL_fieldSet L
      · -- a field edge: two field stubs in different cells, ordered by the cell keys
        obtain ⟨h1, h2, h3⟩ := (exAL_mk_mem_fieldSet x y).mp hf
        have hxy : x < y ↔ exAL_ckey L (exAL_site x) < exAL_ckey L (exAL_site y) := by
          rw [exAL_lt_iff_ckey]
          exact ⟨fun h ↦ h.resolve_right fun h4 ↦ h3 h4.1, Or.inl⟩
        have hyx2 : y < x ↔ exAL_ckey L (exAL_site y) < exAL_ckey L (exAL_site x) := by
          rw [exAL_lt_iff_ckey]
          exact ⟨fun h ↦ h.resolve_right fun h4 ↦ h3 h4.1.symm, Or.inl⟩
        have hne : exAL_ckey L (exAL_site x) ≠ exAL_ckey L (exAL_site y) :=
          fun h ↦ h3 (exAL_ckey_injective L h)
        simp only [hf, h1, h2, hxy, hyx2, ↓reduceIte, true_and]
        rcases lt_or_gt_of_ne hne with h | h
        · simp [h, not_lt_of_gt h]
        · simp [h, not_lt_of_gt h]
      · -- not an edge: two field stubs that do not form a field edge lie in one cell
        have hnF1 : ¬ (exAL_label x = 13 ∧ exAL_label y = 13 ∧
            exAL_ckey L (exAL_site x) < exAL_ckey L (exAL_site y)) := fun ⟨h1, h2, h3⟩ ↦
          hf ((exAL_mk_mem_fieldSet x y).mpr ⟨h1, h2, fun h ↦ by
            rw [h] at h3
            exact lt_irrefl _ h3⟩)
        have hnF2 : ¬ (exAL_label x = 13 ∧ exAL_label y = 13 ∧
            exAL_ckey L (exAL_site y) < exAL_ckey L (exAL_site x)) := fun ⟨h1, h2, h3⟩ ↦
          hf ((exAL_mk_mem_fieldSet x y).mpr ⟨h1, h2, fun h ↦ by
            rw [h] at h3
            exact lt_irrefl _ h3⟩)
        simp [hf, hnF1, hnF2]

/-- At `v = q = 0` the matrix `A_L` is the block-diagonal copy of `A₀`. -/
theorem exAL_AL_zero_apply (R : Type*) [CommRing R] {L : ℕ} [NeZero L] (x y : exAL_Vtx L) :
    exAL_AL R L 0 0 x y =
      if exAL_site x = exAL_site y then exAL_A0 R (exAL_label x) (exAL_label y) else 0 := by
  rw [exAL_AL_apply]
  simp

end Ising3D
