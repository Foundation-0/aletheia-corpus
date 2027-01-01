import Ising.PaperII.Automata.GreenFunctions.Definitions

/-!
# Stage AK: basic facts on the decorated graph and its matrices

* the lexicographic order of `𝒟_L` (`cubAK_lt_iff_lex`) and its restriction to a cell;
* membership in the local and physical edge sets;
* the explicit form of `A_L(z)` (`cubAK_AL_apply`): the block-diagonal copy of `A₀` plus `±z` on
  the oriented intercell edges, for every `L ≥ 1`;
* skew-symmetry and compatibility with ring homomorphisms of `A₀`, `W_L(z)`, `A_L(z)`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {L : ℕ}

/-! ### Cells and labels -/

/-- The cell of the vertex `(u, α)` is `u`. -/
@[simp] theorem cubAK_site_cell (u : InfraSite L) (α : Fin 18) :
    cubAK_site (cubAK_cell L u α) = u := rfl

/-- The label of the vertex `(u, α)` is `α`. -/
@[simp] theorem cubAK_label_cell (u : InfraSite L) (α : Fin 18) :
    cubAK_label (cubAK_cell L u α) = α := rfl

/-- Every vertex is the vertex of its cell and its label. -/
theorem cubAK_cell_site_label (x : cubAK_Vtx L) :
    cubAK_cell L (cubAK_site x) (cubAK_label x) = x := rfl

/-- A vertex is determined by its cell and its label. -/
theorem cubAK_vtx_ext {x y : cubAK_Vtx L} (h1 : cubAK_site x = cubAK_site y)
    (h2 : cubAK_label x = cubAK_label y) : x = y :=
  Prod.ext h1 h2

/-- Two vertices `(u, α)`, `(v, β)` are equal iff `u = v` and `α = β`. -/
theorem cubAK_cell_inj {u v : InfraSite L} {α β : Fin 18} :
    cubAK_cell L u α = cubAK_cell L v β ↔ u = v ∧ α = β :=
  Prod.mk_inj

/-! ### The lexicographic order -/

/-- The order of `𝒟_L` is the order of the keys. -/
theorem cubAK_lt_iff_key [NeZero L] (x y : cubAK_Vtx L) :
    x < y ↔ cubAK_key L x < cubAK_key L y := Iff.rfl

/-- Comparison of mixed-radix numbers: for digits `r, r' < n`,
`q n + r < q' n + r'` iff `q < q'`, or `q = q'` and `r < r'`. -/
theorem cubAK_lt_mixed {n q r q' r' : ℕ} (hr : r < n) (hr' : r' < n) :
    q * n + r < q' * n + r' ↔ q < q' ∨ (q = q' ∧ r < r') := by
  constructor
  · intro h
    rcases lt_trichotomy q q' with hq | rfl | hq
    · exact Or.inl hq
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : (q' + 1) * n ≤ q * n := Nat.mul_le_mul_right n hq
      rw [Nat.add_mul, one_mul] at this
      omega
  · rintro (hq | ⟨rfl, h⟩)
    · have : (q + 1) * n ≤ q' * n := Nat.mul_le_mul_right n hq
      rw [Nat.add_mul, one_mul] at this
      omega
    · omega

/-- Equality of mixed-radix numbers: for digits `r, r' < n`, `q n + r = q' n + r'` iff `q = q'`
and `r = r'`. -/
theorem cubAK_eq_mixed {n q r q' r' : ℕ} (hr : r < n) (hr' : r' < n) :
    q * n + r = q' * n + r' ↔ q = q' ∧ r = r' :=
  ⟨cubAK_divmod_unique hr hr', fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- The order of `𝒟_L` is the lexicographic order of `(u₁, u₂, u₃, α)`, the cells being
represented in `{0, …, L-1}³`. -/
theorem cubAK_lt_iff_lex [NeZero L] (x y : cubAK_Vtx L) :
    x < y ↔
      (cubAK_site x 0).val < (cubAK_site y 0).val ∨
      ((cubAK_site x 0).val = (cubAK_site y 0).val ∧
        (cubAK_site x 1).val < (cubAK_site y 1).val) ∨
      ((cubAK_site x 0).val = (cubAK_site y 0).val ∧
        (cubAK_site x 1).val = (cubAK_site y 1).val ∧
        (cubAK_site x 2).val < (cubAK_site y 2).val) ∨
      ((cubAK_site x 0).val = (cubAK_site y 0).val ∧
        (cubAK_site x 1).val = (cubAK_site y 1).val ∧
        (cubAK_site x 2).val = (cubAK_site y 2).val ∧ cubAK_label x < cubAK_label y) := by
  have hv : ∀ (w : cubAK_Vtx L) (i : Fin 3), (cubAK_site w i).val < L :=
    fun w i ↦ ZMod.val_lt _
  rw [cubAK_lt_iff_key]
  unfold cubAK_key
  rw [cubAK_lt_mixed (cubAK_label x).isLt (cubAK_label y).isLt,
    cubAK_lt_mixed (hv x 2) (hv y 2), cubAK_eq_mixed (hv x 2) (hv y 2),
    cubAK_lt_mixed (hv x 1) (hv y 1), cubAK_eq_mixed (hv x 1) (hv y 1), Fin.lt_def]
  tauto

/-- Inside a cell the order is the order of the labels. -/
theorem cubAK_cell_lt_cell_iff [NeZero L] (u : InfraSite L) (α β : Fin 18) :
    cubAK_cell L u α < cubAK_cell L u β ↔ α < β := by
  rw [cubAK_lt_iff_key]
  simp only [cubAK_key, cubAK_site_cell, cubAK_label_cell, add_lt_add_iff_left, Fin.val_fin_lt]

/-! ### Local and physical edges -/

/-- A pair `{x, y}` is a local edge of `𝒟_L` iff `x, y` lie in the same cell and their labels
form a local edge of the gadget. -/
theorem cubAK_mk_mem_localSet [NeZero L] (x y : cubAK_Vtx L) :
    s(x, y) ∈ cubAK_localSet L ↔
      cubAK_site x = cubAK_site y ∧ s(cubAK_label x, cubAK_label y) ∈ cubAK_localEdges := by
  unfold cubAK_localSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨u, f⟩, hf, he⟩
    rw [Finset.mem_product] at hf
    induction f using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, hf.2⟩
      · exact ⟨rfl, by rw [Sym2.eq_swap]; exact hf.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(cubAK_site x, s(cubAK_label x, cubAK_label y)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, h2⟩
    · rw [Sym2.map_mk]
      simp only
      rw [h1]
      conv_rhs => rw [← cubAK_cell_site_label x, ← cubAK_cell_site_label y, h1]

/-- A pair `{x, y}` is a physical edge of `𝒟_L` iff for some direction `i` it is
`{(u, a_i), (u + e_i, b_i)}`, in one of the two orders. -/
theorem cubAK_mk_mem_physSet [NeZero L] (x y : cubAK_Vtx L) :
    s(x, y) ∈ cubAK_physSet L ↔
      ∃ i : Fin 3,
        (cubAK_label x = cubAK_out i ∧ cubAK_label y = cubAK_in i ∧
          cubAK_site y = cubAK_site x + infraUnit L i) ∨
        (cubAK_label x = cubAK_in i ∧ cubAK_label y = cubAK_out i ∧
          cubAK_site x = cubAK_site y + infraUnit L i) := by
  unfold cubAK_physSet cubAK_phys
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨u, i⟩, -, he⟩
    rw [Sym2.eq_iff] at he
    refine ⟨i, ?_⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
  · rintro ⟨i, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · refine ⟨(cubAK_site x, i), Finset.mem_univ _, ?_⟩
      simp only
      rw [← h1, ← h3, ← h2]
      rfl
    · refine ⟨(cubAK_site y, i), Finset.mem_univ _, ?_⟩
      simp only
      rw [← h2, ← h3, ← h1, Sym2.eq_swap]
      rfl

/-- No local edge joins two stubs `a_i`, `b_j`. -/
theorem cubAK_out_in_notMem (i j : Fin 3) : s(cubAK_out i, cubAK_in j) ∉ cubAK_localEdges := by
  revert i j
  decide

/-- No local edge joins two stubs `b_i`, `a_j`. -/
theorem cubAK_in_out_notMem (i j : Fin 3) : s(cubAK_in i, cubAK_out j) ∉ cubAK_localEdges := by
  revert i j
  decide

/-- The stub labels `a_i` and `b_j` are distinct. -/
theorem cubAK_out_ne_in (i j : Fin 3) : cubAK_out i ≠ cubAK_in j := by
  revert i j
  decide

/-- The labels `a_i` are distinct. -/
theorem cubAK_out_injective : Function.Injective cubAK_out := by
  decide

/-- The labels `b_i` are distinct. -/
theorem cubAK_in_injective : Function.Injective cubAK_in := by
  decide

/-- No local edge is a loop. -/
theorem cubAK_diag_notMem (α : Fin 18) : s(α, α) ∉ cubAK_localEdges := by
  revert α
  decide

/-! ### The matrices -/

/-- `A₀` is skew-symmetric with zero diagonal. -/
theorem cubAK_A0_isAlt (R : Type*) [CommRing R] : cubAI_IsAlt (cubAK_A0 R) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [cubAK_A0, Matrix.of_apply]
    rw [Sym2.eq_swap]
    by_cases h : s(i, j) ∈ cubAK_localEdges
    · have hij : i ≠ j := by
        rintro rfl
        exact cubAK_diag_notMem i h
      rcases lt_or_gt_of_ne hij with hl | hl
      · simp [h, hl, not_lt_of_gt hl]
      · simp [h, hl, not_lt_of_gt hl]
    · simp [h]
  · simp [cubAK_A0, cubAK_diag_notMem]

/-- `A₀` is compatible with ring homomorphisms. -/
theorem cubAK_A0_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (cubAK_A0 R).map f = cubAK_A0 S := by
  ext α β
  simp only [cubAK_A0, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- `W_L(z)` is compatible with ring homomorphisms. -/
theorem cubAK_WL_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) [NeZero L] (z : R) :
    (cubAK_WL R L z).map f = cubAK_WL S L (f z) := by
  ext x y
  simp only [cubAK_WL, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- `A_L(z)` is skew-symmetric with zero diagonal. -/
theorem cubAK_AL_isAlt (R : Type*) [CommRing R] [NeZero L] (z : R) :
    cubAI_IsAlt (cubAK_AL R L z) :=
  cubAI_signMat_isAlt _ _

/-- `A_L(z)` is compatible with ring homomorphisms. -/
theorem cubAK_AL_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) [NeZero L] (z : R) :
    (cubAK_AL R L z).map f = cubAK_AL S L (f z) := by
  unfold cubAK_AL
  rw [← cubAK_WL_map f z]
  ext x y
  simp only [cubAI_signMat, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- A sum `∑_i [P i] z` over pairwise exclusive conditions is `z` if some `P i` holds and `0`
otherwise. -/
theorem cubAK_sum_ite_unique {R : Type*} [CommRing R] (P : Fin 3 → Prop) [DecidablePred P]
    (hP : ∀ i j, P i → P j → i = j) (z : R) :
    ∑ i : Fin 3, (if P i then z else 0) = if ∃ i, P i then z else 0 := by
  by_cases h : ∃ i, P i
  · obtain ⟨i, hi⟩ := h
    have hex : ∃ i, P i := ⟨i, hi⟩
    simp only [hex, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [hi, ↓reduceIte]
    · intro j _ hj
      have hj2 : ¬ P j := fun hj2 ↦ hj (hP j i hj2 hi)
      simp only [hj2, ↓reduceIte]
    · intro hi2
      exact absurd (Finset.mem_univ i) hi2
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ¬ P i := fun hi ↦ h ⟨i, hi⟩
    simp only [hi, ↓reduceIte]

/-- **Explicit form of `A_L(z)`** (every `L ≥ 1`): the entry from `(u, α)` to `(v, β)` is
`(A₀)_{αβ}` if `u = v`, plus `z` if `(α, β) = (a_i, b_i)` and `v = u + e_i`, minus `z` if
`(α, β) = (b_i, a_i)` and `u = v + e_i`. -/
theorem cubAK_AL_apply (R : Type*) [CommRing R] [NeZero L] (z : R) (x y : cubAK_Vtx L) :
    cubAK_AL R L z x y =
      (if cubAK_site x = cubAK_site y then cubAK_A0 R (cubAK_label x) (cubAK_label y) else 0) +
        ∑ i : Fin 3,
          ((if cubAK_label x = cubAK_out i ∧ cubAK_label y = cubAK_in i ∧
              cubAK_site y = cubAK_site x + infraUnit L i then z else 0) -
            (if cubAK_label x = cubAK_in i ∧ cubAK_label y = cubAK_out i ∧
              cubAK_site x = cubAK_site y + infraUnit L i then z else 0)) := by
  set P : Fin 3 → Prop := fun i ↦ cubAK_label x = cubAK_out i ∧ cubAK_label y = cubAK_in i ∧
    cubAK_site y = cubAK_site x + infraUnit L i with hPdef
  set Q : Fin 3 → Prop := fun i ↦ cubAK_label x = cubAK_in i ∧ cubAK_label y = cubAK_out i ∧
    cubAK_site x = cubAK_site y + infraUnit L i with hQdef
  have hsum : ∑ i : Fin 3, ((if P i then z else 0) - (if Q i then z else 0)) =
      (if ∃ i, P i then z else 0) - (if ∃ i, Q i then z else 0) := by
    rw [Finset.sum_sub_distrib, cubAK_sum_ite_unique P _ z, cubAK_sum_ite_unique Q _ z]
    · exact fun i j hi hj ↦ cubAK_in_injective (hi.1.symm.trans hj.1)
    · exact fun i j hi hj ↦ cubAK_out_injective (hi.1.symm.trans hj.1)
  rw [hsum]
  have hyx : (∃ i : Fin 3, cubAK_label y = cubAK_in i ∧ cubAK_label x = cubAK_out i ∧
      cubAK_site y = cubAK_site x + infraUnit L i) ↔ ∃ i, P i :=
    ⟨fun ⟨i, h1, h2, h3⟩ ↦ ⟨i, h2, h1, h3⟩, fun ⟨i, h1, h2, h3⟩ ↦ ⟨i, h2, h1, h3⟩⟩
  have hPQ : ∀ i j, P i → ¬ Q j := fun i j hi hj ↦ cubAK_out_ne_in i j (hi.1.symm.trans hj.1)
  have hexy : cubAK_eps L x y = if ∃ i, Q i then -1 else 1 := rfl
  have heyx : cubAK_eps L y x = if ∃ i, P i then -1 else 1 := by
    unfold cubAK_eps
    rw [if_congr hyx rfl rfl]
  unfold cubAK_AL cubAI_signMat cubAK_WL
  simp only [Matrix.of_apply]
  rw [show s(y, x) = s(x, y) from Sym2.eq_swap, hexy, heyx]
  by_cases hl : s(x, y) ∈ cubAK_localSet L
  · obtain ⟨hs, he⟩ := (cubAK_mk_mem_localSet x y).mp hl
    have hnP : ¬ ∃ i, P i := fun ⟨i, h1, h2, _⟩ ↦
      cubAK_out_in_notMem i i (by rw [← h1, ← h2]; exact he)
    have hnQ : ¬ ∃ i, Q i := fun ⟨i, h1, h2, _⟩ ↦
      cubAK_in_out_notMem i i (by rw [← h1, ← h2]; exact he)
    have hxy : x < y ↔ cubAK_label x < cubAK_label y := by
      rw [← cubAK_cell_site_label x, ← cubAK_cell_site_label y, ← hs, cubAK_cell_lt_cell_iff]
      rfl
    have hyx2 : y < x ↔ cubAK_label y < cubAK_label x := by
      rw [← cubAK_cell_site_label x, ← cubAK_cell_site_label y, ← hs, cubAK_cell_lt_cell_iff]
      rfl
    have hne : cubAK_label x ≠ cubAK_label y := by
      intro h
      rw [h] at he
      exact cubAK_diag_notMem _ he
    simp only [hl, hnP, hnQ, hs, ↓reduceIte, cubAK_A0, Matrix.of_apply, he, hxy, hyx2, sub_self,
      add_zero]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h]
    · simp [h, not_lt_of_gt h]
  · have hA0 : (if cubAK_site x = cubAK_site y then cubAK_A0 R (cubAK_label x) (cubAK_label y)
        else 0) = 0 := by
      split_ifs with hs
      · have : s(cubAK_label x, cubAK_label y) ∉ cubAK_localEdges := fun he ↦
          hl ((cubAK_mk_mem_localSet x y).mpr ⟨hs, he⟩)
        simp [cubAK_A0, this]
      · rfl
    rw [hA0, zero_add]
    simp only [hl, ↓reduceIte]
    by_cases hp : s(x, y) ∈ cubAK_physSet L
    · obtain ⟨i, hi⟩ := (cubAK_mk_mem_physSet x y).mp hp
      simp only [hp, ↓reduceIte]
      rcases hi with hi | hi
      · have hP : ∃ i, P i := ⟨i, hi⟩
        have hnQ : ¬ ∃ j, Q j := fun ⟨j, hj⟩ ↦ hPQ i j hi hj
        have hne : x ≠ y := fun h ↦ cubAK_out_ne_in i i (hi.1.symm.trans (h ▸ hi.2.1))
        simp only [hP, hnQ, ↓reduceIte, sub_zero]
        rcases lt_or_gt_of_ne hne with h | h
        · simp [h]
        · simp [h, not_lt_of_gt h]
      · have hQ : ∃ i, Q i := ⟨i, hi⟩
        have hnP : ¬ ∃ j, P j := fun ⟨j, hj⟩ ↦ hPQ j i hj hi
        have hne : x ≠ y := fun h ↦ cubAK_out_ne_in i i (hi.2.1.symm.trans (h ▸ hi.1))
        simp only [hQ, hnP, ↓reduceIte, zero_sub]
        rcases lt_or_gt_of_ne hne with h | h
        · simp [h]
        · simp [h, not_lt_of_gt h]
    · have hnP : ¬ ∃ i, P i := fun ⟨i, hi⟩ ↦ hp ((cubAK_mk_mem_physSet x y).mpr ⟨i, Or.inl hi⟩)
      have hnQ : ¬ ∃ i, Q i := fun ⟨i, hi⟩ ↦ hp ((cubAK_mk_mem_physSet x y).mpr ⟨i, Or.inr hi⟩)
      simp [hp, hnP, hnQ]

end Ising3D
