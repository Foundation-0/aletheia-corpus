import Ising.PaperII.Arithmetic.Supports.Lattice

set_option autoImplicit false

/-!
# Paper II, stage P2J: inversion by finite differences in the side lengths

Source: `appendices/A-finite-lattice.tex`, l.173-233 (the proof of Theorem `thm:shell`), of the
paper in `IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`. Everything is stated for
`ℤ^d`, `d ≥ 1`, with the weights `(-1)^r binom(2d - 1, r)` (the paper's `binom(5, r)` for `d = 3`,
`binom(7, r)` in Appendix H); the case `d = 3` is spelled out in `P2JMain.lean`.

* `p2J_bdiff_pos`, `p2J_bdiff2_pos`: `Δ_a (a - r + 1)₊ = [a ≥ r]`, `Δ_a² (a - r + 1)₊ = [a = r]`;
* `p2J_D3_eq`: the iterated difference `Δ_a² Δ_b² Δ_c²` is the expanded operator `p2J_D`;
* `p2J_D_place`: `D ∏_i (a_i - r_i + 1)₊ = [a = r]`;
* `p2J_D_H`: `D H_{a,m}` is the sum of `U_m(A)` over the classes with bounding box exactly `a`;
* `p2J_sumD`: the sum of `D H_{a,m}` over the positive `a` with `Σ a_i ≤ K`, `K ≥ m + d - 1`, is
  the sum over all classes;
* `p2J_tail_eq` (eq:weightderive), `p2J_sum_D_eq`: collecting the coefficient of `H_{a,m}`;
* `p2J_shell_gen`: the finite-shell identity in dimension `d`.
-/

open Polynomial

namespace Ising3D

/-! ### One variable -/

/-- **`Δ_a (a - r + 1)₊ = 1_{a ≥ r}`.** -/
theorem p2J_bdiff_pos (r a : ℤ) :
    p2J_bdiff (fun a' ↦ max (a' - r + 1) 0) a = if r ≤ a then 1 else 0 := by
  simp only [p2J_bdiff]
  split_ifs <;> omega

/-- **`Δ_a² (a - r + 1)₊ = 1_{a = r}`.** -/
theorem p2J_bdiff2_pos (r a : ℤ) :
    p2J_bdiff (p2J_bdiff fun a' ↦ max (a' - r + 1) 0) a = if a = r then 1 else 0 := by
  rw [p2J_bdiff, p2J_bdiff_pos, p2J_bdiff_pos]
  split_ifs <;> omega

/-- The second backward difference in expanded form: `Δ² f(a) = Σ_{j=0}^{2} d_j f(a - j)`. -/
theorem p2J_bdiff2_eq {M : Type*} [AddCommGroup M] (f : ℤ → M) (a : ℤ) :
    p2J_bdiff (p2J_bdiff f) a = ∑ j : Fin 3, p2J_dcoef j • f (a - ((j : ℕ) : ℤ)) := by
  have h1 : a - 1 - 1 = a - 2 := by ring
  rw [Fin.sum_univ_three]
  simp only [p2J_bdiff, p2J_dcoef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero,
    h1]
  module

/-! ### Several variables -/

/-- The paper's `D = Δ_a² Δ_b² Δ_c²` is the expanded operator
`(D F)(a) = Σ_{ε ∈ {0,1,2}³} d_{ε_1} d_{ε_2} d_{ε_3} F(a - ε)`. -/
theorem p2J_D3_eq {M : Type*} [AddCommGroup M] (H : ℤ → ℤ → ℤ → M) (a b c : ℤ) :
    p2J_D3 H a b c = p2J_D (fun v : Fin 3 → ℤ ↦ H (v 0) (v 1) (v 2)) ![a, b, c] := by
  set e : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun ε ↦ (ε 0, ε 1, ε 2)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun ε ↦ by
        funext i
        fin_cases i <;> rfl
      right_inv := fun p ↦ rfl } with he
  have h : p2J_D (fun v : Fin 3 → ℤ ↦ H (v 0) (v 1) (v 2)) ![a, b, c] =
      ∑ p : Fin 3 × Fin 3 × Fin 3, (p2J_dcoef p.1 * p2J_dcoef p.2.1 * p2J_dcoef p.2.2) •
        H (a - ((p.1 : ℕ) : ℤ)) (b - ((p.2.1 : ℕ) : ℤ)) (c - ((p.2.2 : ℕ) : ℤ)) := by
    rw [p2J_D]
    refine Fintype.sum_equiv e _ _ fun ε ↦ ?_
    rw [Fin.prod_univ_three]
    rfl
  rw [h, Fintype.sum_prod_type, p2J_D3, p2J_bdiff2_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, p2J_bdiff2_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [p2J_bdiff2_eq, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, smul_smul]

/-- "Second differences in each side length remove the multiplicities":
`D ∏_i (a_i - r_i + 1)₊ = 1_{a = r}`. -/
theorem p2J_D_place {d : ℕ} (r a : Fin d → ℤ) :
    p2J_D (fun a' : Fin d → ℤ ↦ ∏ i, max (a' i - r i + 1) 0) a = if a = r then 1 else 0 := by
  have h : ∀ i, ∑ j : Fin 3, p2J_dcoef j * max (a i - ((j : ℕ) : ℤ) - r i + 1) 0 =
      if a i = r i then 1 else 0 := by
    intro i
    rw [← p2J_bdiff2_pos (r i) (a i), p2J_bdiff2_eq]
    rfl
  rw [p2J_D]
  simp only [smul_eq_mul, ← Finset.prod_mul_distrib]
  have h1 := Finset.prod_univ_sum (fun _ : Fin d ↦ (Finset.univ : Finset (Fin 3)))
    (fun i j ↦ p2J_dcoef j * max (a i - ((j : ℕ) : ℤ) - r i + 1) 0)
  rw [Fintype.piFinset_univ] at h1
  rw [← h1, Finset.prod_congr rfl fun i _ ↦ h i, Finset.prod_boole]
  simp [funext_iff]

/-- **`D H_{a,m} = Σ_{[A] connected, |A| ≤ m, r(A) = a} U_m(A)`**: the operator `D` selects the
supports whose bounding box has sides exactly `a`. -/
theorem p2J_D_H {d : ℕ} {R : Type*} [CommRing R] (ω : Finset (Fin d → ℤ) → R) (hω : ω ∅ = 1)
    (hmul : ∀ S₁ S₂ : Finset (Fin d → ℤ), Disjoint S₁ S₂ →
      (∀ a ∈ S₁, ∀ b ∈ S₂, ¬(p2J_lat d).Adj a b) → ω (S₁ ∪ S₂) = ω S₁ * ω S₂)
    (hinv : ∀ S a, ω (S.image (· + a)) = ω S) (m : ℕ) (a : Fin d → ℤ) :
    p2J_D (p2J_HZ ω m) a =
      ∑ A ∈ (p2J_classes d m).filter (fun A ↦ p2J_side A = a), p2J_U ω m A := by
  have h : ∀ ε : Fin d → Fin 3,
      (∏ i, p2J_dcoef (ε i)) • p2J_HZ ω m (fun i ↦ a i - ((ε i : ℕ) : ℤ)) =
      ∑ A ∈ p2J_classes d m, ((∏ i, p2J_dcoef (ε i)) •
        ∏ i, max (a i - ((ε i : ℕ) : ℤ) - p2J_side A i + 1) 0) • p2J_U ω m A := by
    intro ε
    rw [p2J_placement ω hω hmul hinv, Finset.smul_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by rw [smul_assoc]
  rw [p2J_D, Finset.sum_congr rfl fun ε _ ↦ h ε, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_smul]
  have h2 := p2J_D_place (p2J_side A) a
  rw [p2J_D] at h2
  rw [h2]
  by_cases hA : p2J_side A = a
  · simp [hA]
  · have hA' : ¬a = p2J_side A := fun h ↦ hA h.symm
    simp [hA, hA']

/-- Membership in `p2J_posBox d K`: positive entries with sum at most `K`. -/
theorem p2J_mem_posBox {d : ℕ} {K : ℤ} {a : Fin d → ℤ} :
    a ∈ p2J_posBox d K ↔ (∀ i, 1 ≤ a i) ∧ ∑ i, a i ≤ K := by
  rw [p2J_posBox, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ (Finset.mem_Icc.1 (h1 i)).1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ Finset.mem_Icc.2 ⟨h1 i, le_trans ?_ h2⟩, h2⟩
    exact Finset.single_le_sum (f := a) (fun j _ ↦ by have := h1 j; omega) (Finset.mem_univ i)

/-- **(eq:sumD) in dimension `d`.** For `K ≥ m + d - 1` (the paper: `K = N + 2`, `d = 3`,
`m ≤ N`), "each class occurs once in the sum over ordered triples":
`Σ_{a_i ≥ 1, Σ a_i ≤ K} D H_{a,m} = Σ_{[A] connected, |A| ≤ m} U_m(A)`. -/
theorem p2J_sumD {d : ℕ} {R : Type*} [CommRing R] (ω : Finset (Fin d → ℤ) → R) (hω : ω ∅ = 1)
    (hmul : ∀ S₁ S₂ : Finset (Fin d → ℤ), Disjoint S₁ S₂ →
      (∀ a ∈ S₁, ∀ b ∈ S₂, ¬(p2J_lat d).Adj a b) → ω (S₁ ∪ S₂) = ω S₁ * ω S₂)
    (hinv : ∀ S a, ω (S.image (· + a)) = ω S) (m : ℕ) (K : ℤ) (hK : (m : ℤ) + d - 1 ≤ K) :
    ∑ a ∈ p2J_posBox d K, p2J_D (p2J_HZ ω m) a = ∑ A ∈ p2J_classes d m, p2J_U ω m A := by
  rw [Finset.sum_congr rfl fun a _ ↦ p2J_D_H ω hω hmul hinv m a]
  refine Finset.sum_fiberwise_of_maps_to (g := fun A ↦ p2J_side A) (fun A hA ↦ ?_) _
  obtain ⟨hc, hm, _⟩ := p2J_mem_classes.1 hA
  rw [p2J_mem_posBox]
  exact ⟨p2J_one_le_side A (p2J_conn_nonempty hc), (p2J_extent_le A hc m hm).trans hK⟩

/-- **(eq:weightderive) in dimension `d ≥ 1`.**
`Σ_{ε ∈ {0,1,2}^d, |ε| ≤ s} ∏_i d_{ε_i} = (-1)^s binom(2d - 1, s)`; in particular the sum vanishes
for `s > 2d - 1` (for `d = 3`: `(-1)^r binom(5, r)`, zero for `r > 5`). -/
theorem p2J_tail_eq (d : ℕ) (hd : 1 ≤ d) (s : ℕ) :
    p2J_tail d s = (-1) ^ s * ((Nat.choose (2 * d - 1) s : ℕ) : ℤ) := by
  have hP : (∑ j : Fin 3, C (p2J_dcoef j) * X ^ (j : ℕ) : ℤ[X]) = (1 - X) ^ 2 := by
    rw [Fin.sum_univ_three]
    simp only [p2J_dcoef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two, map_one, map_neg, map_ofNat]
    ring
  have hpow : ((1 - X) ^ (2 * d) : ℤ[X]) =
      ∑ ε : Fin d → Fin 3, C (∏ i, p2J_dcoef (ε i)) * X ^ (∑ i, ((ε i : ℕ))) := by
    have h1 := Finset.prod_univ_sum (fun _ : Fin d ↦ (Finset.univ : Finset (Fin 3)))
      (fun _ j ↦ (C (p2J_dcoef j) * X ^ (j : ℕ) : ℤ[X]))
    rw [Fintype.piFinset_univ, Finset.prod_congr rfl fun i _ ↦ hP, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  have hcoeff : ∀ k, ((1 - X) ^ (2 * d) : ℤ[X]).coeff k = (-1) ^ k * ((2 * d).choose k : ℤ) := by
    intro k
    have h1 : ((1 - X) ^ (2 * d) : ℤ[X]) = ((1 + X) ^ (2 * d) : ℤ[X]).comp (C (-1) * X) := by
      simp [sub_eq_add_neg]
    rw [h1, comp_C_mul_X_coeff, coeff_one_add_X_pow, mul_comm]
  have hsum : p2J_tail d s = ∑ k ∈ Finset.range (s + 1), ((1 - X) ^ (2 * d) : ℤ[X]).coeff k := by
    rw [hpow]
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_comm, p2J_tail]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [Finset.sum_ite_eq']
    simp
  rw [hsum, Finset.sum_congr rfl fun k _ ↦ hcoeff k]
  obtain ⟨n, hn⟩ : ∃ n, 2 * d = n + 1 := ⟨2 * d - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel]
  exact Int.alternating_sum_range_choose_eq_choose

/-- Translation of a sum over the positive vectors of sum at most `K`: for `F` vanishing when a
side is nonpositive, `Σ_a F(a - ε) = Σ_{b, Σ b + |ε| ≤ K} F(b)`. -/
theorem p2J_sum_translate {d : ℕ} {M : Type*} [AddCommGroup M] (F : (Fin d → ℤ) → M)
    (hF : ∀ a, (∃ i, a i ≤ 0) → F a = 0) (K : ℤ) (ε : Fin d → Fin 3) :
    ∑ a ∈ p2J_posBox d K, F (fun i ↦ a i - ((ε i : ℕ) : ℤ)) =
      ∑ b ∈ (p2J_posBox d K).filter (fun b ↦ ∑ i, b i + ∑ i, ((ε i : ℕ) : ℤ) ≤ K), F b := by
  set e : Fin d → ℤ := fun i ↦ ((ε i : ℕ) : ℤ) with he
  have he0 : ∀ i, 0 ≤ e i := fun i ↦ Int.natCast_nonneg _
  symm
  refine Finset.sum_bij_ne_zero (fun b _ _ ↦ b + e) ?_ ?_ ?_ ?_
  · intro b hb _
    rw [Finset.mem_filter, p2J_mem_posBox] at hb
    rw [p2J_mem_posBox]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have h1 := hb.1.1 i
      have h2 := he0 i
      rw [Pi.add_apply]
      omega
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      exact hb.2
  · intro b _ _ b' _ _ h
    exact add_right_cancel h
  · intro a ha hne
    rw [p2J_mem_posBox] at ha
    have hpos : ∀ i, 1 ≤ a i - e i := by
      intro i
      by_contra hi
      exact hne (hF _ ⟨i, by simp only [he] at hi; omega⟩)
    have hsum : ∑ i, (a i - e i) + ∑ i, e i = ∑ i, a i := by
      rw [← Finset.sum_add_distrib]
      simp
    have he1 : 0 ≤ ∑ i, e i := Finset.sum_nonneg fun i _ ↦ he0 i
    refine ⟨fun i ↦ a i - e i, ?_, hne, ?_⟩
    · rw [Finset.mem_filter, p2J_mem_posBox]
      have h3 := ha.2
      exact ⟨⟨hpos, by omega⟩, by rw [hsum]; exact h3⟩
    · funext i
      simp
  · intro b _ _
    congr 1
    funext i
    simp [he]

/-- Collecting the coefficient of `F(a)` in `Σ_{a} (D F)(a)`: for `d ≥ 1` and a function `F` that
vanishes when some side is nonpositive,
`Σ_{a_i ≥ 1, Σ a_i ≤ K} (D F)(a) = Σ_{a_i ≥ 1, Σ a_i ≤ K} (-1)^r binom(2d - 1, r) F(a)`,
`r = K - Σ a_i`. -/
theorem p2J_sum_D_eq {d : ℕ} (hd : 1 ≤ d) {M : Type*} [AddCommGroup M] (F : (Fin d → ℤ) → M)
    (hF : ∀ a, (∃ i, a i ≤ 0) → F a = 0) (K : ℤ) :
    ∑ a ∈ p2J_posBox d K, p2J_D F a = ∑ a ∈ p2J_posBox d K, p2J_shellWt d K a • F a := by
  simp only [p2J_D]
  rw [Finset.sum_comm]
  have h1 : ∀ ε : Fin d → Fin 3, ∑ a ∈ p2J_posBox d K,
      (∏ i, p2J_dcoef (ε i)) • F (fun i ↦ a i - ((ε i : ℕ) : ℤ)) =
      ∑ b ∈ p2J_posBox d K, (if ∑ i, ((ε i : ℕ)) ≤ (K - ∑ i, b i).toNat then
        ∏ i, p2J_dcoef (ε i) else 0) • F b := by
    intro ε
    rw [← Finset.smul_sum, p2J_sum_translate F hF K ε, Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb2 := (p2J_mem_posBox.1 hb).2
    have hiff : ∑ i, b i + ∑ i, ((ε i : ℕ) : ℤ) ≤ K ↔
        ∑ i, ((ε i : ℕ)) ≤ (K - ∑ i, b i).toNat := by
      have h2 : ∑ i, ((ε i : ℕ) : ℤ) = ((∑ i, ((ε i : ℕ)) : ℕ) : ℤ) := by push_cast; rfl
      rw [h2]
      omega
    by_cases h : ∑ i, ((ε i : ℕ)) ≤ (K - ∑ i, b i).toNat
    · simp only [hiff.2 h, h, ↓reduceIte]
    · have h' : ¬(∑ i, b i + ∑ i, ((ε i : ℕ) : ℤ) ≤ K) := fun h2 ↦ h (hiff.1 h2)
      simp only [h', h, ↓reduceIte, zero_smul]
  rw [Finset.sum_congr rfl fun ε _ ↦ h1 ε, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_smul, p2J_shellWt, ← p2J_tail_eq d hd, p2J_tail]

/-- `H_m[Q_a] = 0` when a side is nonpositive. -/
theorem p2J_HZ_eq_zero {d : ℕ} {R : Type*} [CommRing R] (ω : Finset (Fin d → ℤ) → R)
    (hω : ω ∅ = 1) (m : ℕ) (a : Fin d → ℤ) (h : ∃ i, a i ≤ 0) : p2J_HZ ω m a = 0 := by
  obtain ⟨i, hi⟩ := h
  have hbox : p2J_box a = ∅ := by
    rw [← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨x, hx⟩
    have h1 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hx i)
    omega
  rw [p2J_HZ, hbox, p2J_gen_empty ω hω, p2B_H_one]

/-- **The finite-shell identity in dimension `d ≥ 1`**, over ordered side lengths: for
`K ≥ m + d - 1`,
`Σ_{a_i ≥ 1, Σ a_i ≤ K} (-1)^r binom(2d - 1, r) H_m[Q_a] = Σ_{[A] connected, |A| ≤ m} U_m(A)`,
`r = K - Σ a_i`. The same boxes and weights serve all orders `m ≤ K - d + 1`. -/
theorem p2J_shell_gen {d : ℕ} (hd : 1 ≤ d) {R : Type*} [CommRing R]
    (ω : Finset (Fin d → ℤ) → R) (hω : ω ∅ = 1)
    (hmul : ∀ S₁ S₂ : Finset (Fin d → ℤ), Disjoint S₁ S₂ →
      (∀ a ∈ S₁, ∀ b ∈ S₂, ¬(p2J_lat d).Adj a b) → ω (S₁ ∪ S₂) = ω S₁ * ω S₂)
    (hinv : ∀ S a, ω (S.image (· + a)) = ω S) (m : ℕ) (K : ℤ) (hK : (m : ℤ) + d - 1 ≤ K) :
    ∑ a ∈ p2J_posBox d K, p2J_shellWt d K a • p2J_HZ ω m a =
      ∑ A ∈ p2J_classes d m, p2J_U ω m A := by
  rw [← p2J_sum_D_eq hd (p2J_HZ ω m) (p2J_HZ_eq_zero ω hω m) K]
  exact p2J_sumD ω hω hmul hinv m K hK

end Ising3D
