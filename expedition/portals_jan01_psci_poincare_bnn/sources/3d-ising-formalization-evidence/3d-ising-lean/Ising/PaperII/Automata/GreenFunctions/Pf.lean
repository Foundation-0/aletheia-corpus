import Ising.PaperII.Automata.GreenFunctions.Match

/-!
# Stage AK: unimodularity (equation `mod:eq-unimodular`, tex l.2320-2337)

The reference pairs are consecutive in the local ordering and have positive signs; their unique
matching gives `Pf A₀ = 1`, `det A₀ = 1` (Lemma `mod:lem-pf-det`), `A₀⁻¹ ∈ M₁₈(ℤ)` (adjugate
formula) and `Pf A_L(0) = 1`. Consequently `A_L(z)` is invertible over `ℤ⟦z⟧` and
`G_L = A_L⁻¹` is a two-sided inverse. All of this holds for every `L ≥ 1` and over every
commutative ring.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- The lower endpoint of an unordered pair is at most the upper one. -/
theorem cubAK_inf_le_sup {V : Type*} [LinearOrder V] (e : Sym2 V) : e.inf ≤ e.sup := by
  induction e using Sym2.ind with
  | _ a b => simp only [Sym2.inf_mk, Sym2.sup_mk]; exact min_le_max

/-- The entry of `A₀` at a local edge `e`, read upwards, is `1`. -/
theorem cubAK_A0_inf_sup (R : Type*) [CommRing R] {e : Sym2 (Fin 18)}
    (he : e ∈ cubAK_localEdges) : cubAK_A0 R e.inf e.sup = 1 := by
  have hlt : e.inf < e.sup := by
    rcases lt_or_eq_of_le (cubAK_inf_le_sup e) with h | h
    · exact h
    · exfalso
      rw [← cubAI_mk_inf_sup e, h] at he
      exact cubAK_diag_notMem _ he
  simp [cubAK_A0, cubAI_mk_inf_sup, he, hlt]

/-- The entry of `A₀` at a pair that is not a local edge vanishes. -/
theorem cubAK_A0_inf_sup_notMem (R : Type*) [CommRing R] {e : Sym2 (Fin 18)}
    (he : e ∉ cubAK_localEdges) : cubAK_A0 R e.inf e.sup = 0 := by
  simp [cubAK_A0, cubAI_mk_inf_sup, he]

/-- The reference edges are local edges. -/
theorem cubAK_refEdges_subset : cubAK_refEdges ⊆ cubAK_localEdges :=
  Finset.subset_union_right

/-- In a perfect matching every point lies in exactly one pair. -/
theorem cubAK_matching_card {V : Type*} [Fintype V] [DecidableEq V] {M : Finset (Sym2 V)}
    (hM : M ∈ evenDetMatchings V) (i : V) : (M.filter (fun e ↦ i ∈ e)).card = 1 :=
  (Finset.mem_filter.mp hM).2.2 i

/-- A set of non-diagonal pairs covering every point exactly once is a perfect matching. -/
theorem cubAK_matching_of {V : Type*} [Fintype V] [DecidableEq V] {M : Finset (Sym2 V)}
    (h1 : ∀ e ∈ M, ¬ e.IsDiag) (h2 : ∀ i, (M.filter (fun e ↦ i ∈ e)).card = 1) :
    M ∈ evenDetMatchings V :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩

/-- A Pfaffian with a single perfect matching of nonzero weight is the signed weight of that
matching. -/
theorem cubAK_Pf_eq_single {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]
    (A : Matrix V V R) (M₀ : Finset (Sym2 V)) (hM₀ : M₀ ∈ evenDetMatchings V)
    (h : ∀ M ∈ evenDetMatchings V, M ≠ M₀ → ∏ e ∈ M, A e.inf e.sup = 0) :
    cubAI_Pf A = (-1) ^ cubAI_cr M₀ * ∏ e ∈ M₀, A e.inf e.sup := by
  unfold cubAI_Pf
  rw [Finset.sum_eq_single M₀]
  · intro M hM hne
    rw [h M hM hne, mul_zero]
  · intro hn
    exact absurd hM₀ hn

/-- The nine reference pairs form a perfect matching of the eighteen labels. -/
theorem cubAK_refEdges_mem : cubAK_refEdges ∈ evenDetMatchings (Fin 18) := by
  have h := (cubAK_local_exists ∅ (Finset.empty_subset _) ⟨0, rfl⟩).2
  rw [cubAK_localMatch_empty] at h
  refine cubAK_matching_of (fun e he hd ↦ ?_) fun i ↦ ?_
  · have hl := cubAK_refEdges_subset he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hd
      subst hd
      exact cubAK_diag_notMem a hl
  · have := h i
    simpa using this

/-- The reference pairs do not cross. -/
theorem cubAK_cr_refEdges : cubAI_cr cubAK_refEdges = 0 := by
  decide

/-- `Pf A₀ = 1` over every commutative ring. -/
theorem cubAK_Pf_A0 (R : Type*) [CommRing R] : cubAI_Pf (cubAK_A0 R) = 1 := by
  rw [cubAK_Pf_eq_single _ cubAK_refEdges cubAK_refEdges_mem, cubAK_cr_refEdges, pow_zero,
    one_mul]
  · exact Finset.prod_eq_one fun e he ↦ cubAK_A0_inf_sup R (cubAK_refEdges_subset he)
  · intro M hM hne
    by_cases hsub : M ⊆ cubAK_localEdges
    · exfalso
      apply hne
      have hdeg : ∀ α : Fin 18, (M.filter (fun e ↦ α ∈ e)).card +
          (if α ∈ (∅ : Finset (Fin 18)) then 1 else 0) = 1 := by
        intro α
        rw [cubAK_matching_card hM α]
        rfl
      rw [(cubAK_local_unique ∅ (Finset.empty_subset _) M hsub hdeg).1, cubAK_localMatch_empty]
    · obtain ⟨e, he, hne2⟩ := Finset.not_subset.mp hsub
      exact Finset.prod_eq_zero he (cubAK_A0_inf_sup_notMem R hne2)

/-- `det A₀ = 1` over every commutative ring. -/
theorem cubAK_det_A0 (R : Type*) [CommRing R] : (cubAK_A0 R).det = 1 := by
  rw [cubAI_det_eq_Pf_sq _ (cubAK_A0_isAlt R), cubAK_Pf_A0, one_pow]

/-- `A₀` is invertible over `ℤ`, with inverse its adjugate. -/
theorem cubAK_A0_inv :
    IsUnit (cubAK_A0 ℤ) ∧ cubAK_A0 ℤ * (cubAK_A0 ℤ)⁻¹ = 1 ∧ (cubAK_A0 ℤ)⁻¹ * cubAK_A0 ℤ = 1 ∧
      (cubAK_A0 ℤ)⁻¹ = (cubAK_A0 ℤ).adjugate := by
  have hd : IsUnit (cubAK_A0 ℤ).det := by
    rw [cubAK_det_A0]
    exact isUnit_one
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hd, Matrix.mul_nonsing_inv _ hd,
    Matrix.nonsing_inv_mul _ hd, ?_⟩
  rw [Matrix.inv_def, cubAK_det_A0, Ring.inverse_one, one_smul]

/-- `A₀⁻¹ ∈ M₁₈(ℤ)`: over every commutative ring `R` (e.g. `ℚ`) the inverse of `A₀` is the image
of the integer matrix `A₀⁻¹`. -/
theorem cubAK_A0_inv_map (R : Type*) [CommRing R] :
    (cubAK_A0 R)⁻¹ = ((cubAK_A0 ℤ)⁻¹).map (Int.castRingHom R) := by
  apply Matrix.inv_eq_right_inv
  rw [← cubAK_A0_map (Int.castRingHom R), ← Matrix.map_mul, cubAK_A0_inv.2.1,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- At `z = 0`, `A_L(0)` is the block-diagonal copy of `A₀`. -/
theorem cubAK_AL_zero_apply (R : Type*) [CommRing R] {L : ℕ} [NeZero L] (x y : cubAK_Vtx L) :
    cubAK_AL R L 0 x y =
      if cubAK_site x = cubAK_site y then cubAK_A0 R (cubAK_label x) (cubAK_label y) else 0 := by
  rw [cubAK_AL_apply]
  simp

/-- `A_L(0)` vanishes on the pairs that are not local edges. -/
theorem cubAK_AL_zero_notMem (R : Type*) [CommRing R] {L : ℕ} [NeZero L]
    {e : Sym2 (cubAK_Vtx L)} (he : e ∉ cubAK_localSet L) : cubAK_AL R L 0 e.inf e.sup = 0 := by
  rw [cubAK_AL_zero_apply]
  split_ifs with hs
  · have hn : s(cubAK_label e.inf, cubAK_label e.sup) ∉ cubAK_localEdges := fun hl ↦
      he (by rw [← cubAI_mk_inf_sup e]; exact (cubAK_mk_mem_localSet _ _).mpr ⟨hs, hl⟩)
    simp [cubAK_A0, hn]
  · rfl

/-- The second label of every reference pair is the successor of the first. -/
theorem cubAK_refPair_succ : ∀ j : Fin 9,
    ((cubAK_refPair j).2 : ℕ) = ((cubAK_refPair j).1 : ℕ) + 1 := by
  decide

/-- An element of the reference matching is a pair `{(u, a), (u, b)}` of consecutive labels
`b = a + 1` forming a reference pair. -/
theorem cubAK_refMatching_elem {L : ℕ} [NeZero L] {e : Sym2 (cubAK_Vtx L)}
    (he : e ∈ cubAK_refMatching L) :
    ∃ (u : InfraSite L) (a b : Fin 18), s(a, b) ∈ cubAK_refEdges ∧ (b : ℕ) = (a : ℕ) + 1 ∧
      e = s(cubAK_cell L u a, cubAK_cell L u b) := by
  unfold cubAK_refMatching at he
  obtain ⟨⟨u, f⟩, hf, rfl⟩ := Finset.mem_image.mp he
  have hf2 := (Finset.mem_product.mp hf).2
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hf2
  exact ⟨u, (cubAK_refPair j).1, (cubAK_refPair j).2, hf2, cubAK_refPair_succ j, rfl⟩

/-- The endpoints of a pair of the reference matching, read upwards: `(u, a) < (u, b)` with
`b = a + 1`. -/
theorem cubAK_refMatching_inf_sup {L : ℕ} [NeZero L] {e : Sym2 (cubAK_Vtx L)}
    (he : e ∈ cubAK_refMatching L) :
    ∃ (u : InfraSite L) (a b : Fin 18), s(a, b) ∈ cubAK_refEdges ∧ (b : ℕ) = (a : ℕ) + 1 ∧
      e.inf = cubAK_cell L u a ∧ e.sup = cubAK_cell L u b := by
  obtain ⟨u, a, b, hab, hb, rfl⟩ := cubAK_refMatching_elem he
  have hlt : cubAK_cell L u a < cubAK_cell L u b := by
    rw [cubAK_cell_lt_cell_iff, Fin.lt_def]
    omega
  refine ⟨u, a, b, hab, hb, ?_, ?_⟩
  · rw [Sym2.inf_mk]
    exact min_eq_left hlt.le
  · rw [Sym2.sup_mk]
    exact max_eq_right hlt.le

/-- In the reference matching the two endpoints of a pair have consecutive keys. -/
theorem cubAK_refMatching_key {L : ℕ} [NeZero L] {e : Sym2 (cubAK_Vtx L)}
    (he : e ∈ cubAK_refMatching L) : cubAK_key L e.sup = cubAK_key L e.inf + 1 := by
  obtain ⟨u, a, b, -, hb, h1, h2⟩ := cubAK_refMatching_inf_sup he
  rw [h1, h2]
  simp only [cubAK_key, cubAK_site_cell, cubAK_label_cell]
  omega

/-- On a pair of the reference matching (read upwards) `A_L(0)` has entry `1`. -/
theorem cubAK_refMatching_AL (R : Type*) [CommRing R] {L : ℕ} [NeZero L]
    {e : Sym2 (cubAK_Vtx L)} (he : e ∈ cubAK_refMatching L) : cubAK_AL R L 0 e.inf e.sup = 1 := by
  obtain ⟨u, a, b, hab, hb, h1, h2⟩ := cubAK_refMatching_inf_sup he
  rw [h1, h2, cubAK_AL_zero_apply]
  simp only [cubAK_site_cell, cubAK_label_cell, ↓reduceIte]
  have := cubAK_A0_inf_sup R (cubAK_refEdges_subset hab)
  have hab2 : a < b := by rw [Fin.lt_def]; omega
  rwa [Sym2.inf_mk, Sym2.sup_mk, min_eq_left hab2.le, max_eq_right hab2.le] at this

/-- The pairs of the reference matching do not cross. -/
theorem cubAK_cr_refMatching (L : ℕ) [NeZero L] : cubAI_cr (cubAK_refMatching L) = 0 := by
  unfold cubAI_cr
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨e, f⟩ hp ⟨h1, h2, -⟩
  have he := cubAK_refMatching_key (Finset.mem_product.mp hp).1
  rw [cubAK_lt_iff_key] at h1 h2
  omega

/-- `Pf A_L(0) = 1` over every commutative ring, for every `L ≥ 1`. -/
theorem cubAK_Pf_AL_zero (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    cubAI_Pf (cubAK_AL R L 0) = 1 := by
  have href : cubAK_refMatching L ∈ evenDetMatchings (cubAK_Vtx L) :=
    (Finset.mem_filter.mp cubAK_refMatching_mem_pm).1
  rw [cubAK_Pf_eq_single _ _ href, cubAK_cr_refMatching, pow_zero, one_mul]
  · exact Finset.prod_eq_one fun e he ↦ cubAK_refMatching_AL R he
  · intro M hM hne
    by_cases hsub : M ⊆ cubAK_localSet L
    · exact absurd (cubAK_eq_refMatching M hM hsub) hne
    · obtain ⟨e, he, hne2⟩ := Finset.not_subset.mp hsub
      exact Finset.prod_eq_zero he (cubAK_AL_zero_notMem R hne2)

/-- Over `ℤ⟦z⟧`, `Pf A_L(z)` has constant term `1`. -/
theorem cubAK_constantCoeff_Pf_AL (L : ℕ) [NeZero L] :
    PowerSeries.constantCoeff (cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X)) = 1 := by
  rw [cubAI_constantCoeff_Pf, cubAK_AL_map, PowerSeries.constantCoeff_X, cubAK_Pf_AL_zero]

/-- `A_L(z)` is invertible over `ℤ⟦z⟧` and `G_L = A_L⁻¹` is a two-sided inverse. -/
theorem cubAK_GL_inv (L : ℕ) [NeZero L] :
    IsUnit (cubAK_AL (PowerSeries ℤ) L PowerSeries.X) ∧
      cubAK_AL (PowerSeries ℤ) L PowerSeries.X * cubAK_GL L = 1 ∧
      cubAK_GL L * cubAK_AL (PowerSeries ℤ) L PowerSeries.X = 1 :=
  cubAI_isUnit_of_constantCoeff_eq_one _ (cubAK_AL_isAlt _ _) (cubAK_constantCoeff_Pf_AL L)

end Ising3D
