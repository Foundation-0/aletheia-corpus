import Ising.PaperII.Planar.TransferMatrices.CliffordDefinitions

/-!
# Jordan–Wigner generators and the canonical anticommutation relations (stage AU)

The algebra of the generators of `CubAUDefs.lean` (tex 4161-4210) over a commutative ring `R`:

* entries: `α_i |T⟩ = (-1)^{|T ∩ [0, i)|} |T ∆ {i}⟩`, `χ_i |T⟩ = ±(-1)^{|T ∩ [0, i)|} |T ∆ {i}⟩`,
  `f_i` removes `i` (with the string sign), `d_i` adds `i`;
* `α_iᵀ = α_i`, `χ_iᵀ = -χ_i`, the Clifford relations, `Z_i = χ_i α_i`,
  `X_i X_{i+1} = -χ_i α_{i+1}`;
* the canonical anticommutation relations of `f_i`, `d_i`, `f_iᵀ = d_i`, `f_i |∅⟩ = 0`,
  `d_{s_1} ⋯ d_{s_r} |∅⟩ = |{s_1, …, s_r}⟩` (`s_1 < ⋯ < s_r`);
* the common kernel of the `f_i` is spanned by `|∅⟩`; the `f_i`, `d_i` are linearly independent;
* the bond operators `J_e = X_e X_{e+1}` anticommute with `χ_e`, `α_{e+1}` and commute with the
  other generators; `c^{N_W} f_i = c⁻¹ f_i c^{N_W}`, `c^{N_W} d_i = c d_i c^{N_W}`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Matrix

section CommRing

variable {R : Type*} [CommRing R] {W : ℕ}

/-! ### Auxiliary lemmas: symmetric differences, string signs, monomial matrices -/

/-- `S = T ∆ {i}` iff `T = S ∆ {i}`. -/
theorem cubAU_cl_eq_symmDiff_comm {S T : Finset (Fin W)} {i : Fin W} :
    S = symmDiff T {i} ↔ T = symmDiff S {i} := by
  constructor <;> rintro rfl <;> rw [symmDiff_symmDiff_cancel_right]

/-- For `i ∈ T`, `T ∆ {i} = T \ {i}`. -/
theorem cubAU_cl_symmDiff_of_mem {T : Finset (Fin W)} {i : Fin W} (h : i ∈ T) :
    symmDiff T {i} = T.erase i := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
  constructor
  · rintro (⟨hx, hxi⟩ | ⟨rfl, hx⟩)
    · exact ⟨hxi, hx⟩
    · exact absurd h hx
  · rintro ⟨hxi, hx⟩
    exact Or.inl ⟨hx, hxi⟩

/-- For `i ∉ T`, `T ∆ {i} = T ∪ {i}`. -/
theorem cubAU_cl_symmDiff_of_notMem {T : Finset (Fin W)} {i : Fin W} (h : i ∉ T) :
    symmDiff T {i} = insert i T := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨hx, _⟩ | ⟨rfl, _⟩)
    · exact Or.inr hx
    · exact Or.inl rfl
  · rintro (rfl | hx)
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl ⟨hx, fun h' ↦ h (h' ▸ hx)⟩

/-- Adding or removing one element flips the sign: `(-1)^{|T ∆ {i}|} = -(-1)^{|T|}`. -/
theorem cubAU_cl_neg_one_pow_card_symmDiff (T : Finset (Fin W)) (i : Fin W) :
    (-1 : R) ^ (symmDiff T {i}).card = -(-1) ^ T.card := by
  by_cases hi : i ∈ T
  · rw [cubAU_cl_symmDiff_of_mem hi, Finset.card_erase_of_mem hi]
    obtain ⟨n, hn⟩ : ∃ n, T.card = n + 1 := ⟨T.card - 1, by
      have := Finset.card_pos.2 ⟨i, hi⟩; omega⟩
    rw [hn, Nat.add_sub_cancel, pow_succ]
    simp
  · rw [cubAU_cl_symmDiff_of_notMem hi, Finset.card_insert_of_notMem hi, pow_succ]
    simp

/-- A sign squares to one: `(-1)^n (-1)^n = 1`. -/
theorem cubAU_cl_sgn_mul_self (n : ℕ) : (-1 : R) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow]
  simp

/-- The string sign `(-1)^{|T ∩ [0, i)|}` changes under `T ↦ T ∆ {j}` exactly when `j < i`. -/
theorem cubAU_cl_sgn_symmDiff (T : Finset (Fin W)) (i j : Fin W) :
    (-1 : R) ^ ((symmDiff T {j}).filter fun k ↦ k < i).card =
      (if j < i then -1 else 1) * (-1) ^ (T.filter fun k ↦ k < i).card := by
  by_cases hji : j < i
  · have h : (symmDiff T {j}).filter (fun k ↦ k < i) =
        symmDiff (T.filter fun k ↦ k < i) {j} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hx : x = j
      · subst hx
        simp [hji]
      · simp [hx]
    rw [h, cubAU_cl_neg_one_pow_card_symmDiff]
    simp [hji]
  · have h : (symmDiff T {j}).filter (fun k ↦ k < i) = T.filter fun k ↦ k < i := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hx : x = j
      · subst hx
        simp [hji]
      · simp [hx]
    rw [h]
    simp [hji]

/-- The sign `±1` of `(Y_*)_i` on `|T ∆ {j}⟩`: it flips exactly when `j = i`. -/
theorem cubAU_cl_eps_symmDiff (T : Finset (Fin W)) (i j : Fin W) :
    (if i ∈ symmDiff T {j} then (1 : R) else -1) =
      (if i = j then -1 else 1) * (if i ∈ T then 1 else -1) := by
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ T <;> simp [Finset.mem_symmDiff, hi]
  · by_cases hi : i ∈ T <;> simp [Finset.mem_symmDiff, hi, hij]

/-- The left end of an edge lies below its right end. -/
theorem cubAU_cl_edgeL_lt_edgeR (e : Fin (W - 1)) : cubAT_edgeL e < cubAT_edgeR e := by
  simp [Fin.lt_def, cubAT_edgeL, cubAT_edgeR]

/-- The string sign at the right end `e + 1` of an edge:
`(-1)^{|T ∩ [0, e+1)|} = z_e(T) (-1)^{|T ∩ [0, e)|}` with `z_e(T) = -1` if `e ∈ T`, else `1`. -/
theorem cubAU_cl_sgn_edgeR (e : Fin (W - 1)) (T : Finset (Fin W)) :
    (-1 : R) ^ (T.filter fun k ↦ k < cubAT_edgeR e).card =
      (if cubAT_edgeL e ∈ T then -1 else 1) *
        (-1) ^ (T.filter fun k ↦ k < cubAT_edgeL e).card := by
  have key : ∀ x : Fin W, x < cubAT_edgeR e ↔ x < cubAT_edgeL e ∨ x = cubAT_edgeL e := by
    intro x
    simp only [Fin.lt_def, Fin.ext_iff, cubAT_edgeL, cubAT_edgeR]
    omega
  by_cases hL : cubAT_edgeL e ∈ T
  · have h : (T.filter fun k ↦ k < cubAT_edgeR e) =
        insert (cubAT_edgeL e) (T.filter fun k ↦ k < cubAT_edgeL e) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, key]
      by_cases hx : x = cubAT_edgeL e
      · subst hx
        simp [hL]
      · simp [hx]
    rw [h, Finset.card_insert_of_notMem (by simp), pow_succ]
    simp [hL]
  · have h : (T.filter fun k ↦ k < cubAT_edgeR e) = T.filter fun k ↦ k < cubAT_edgeL e := by
      ext x
      simp only [Finset.mem_filter, key]
      by_cases hx : x = cubAT_edgeL e
      · subst hx
        simp [hL]
      · simp [hx]
    rw [h]
    simp [hL]

/-- The monomial matrix `|T⟩ ↦ c(T) |T ∆ {i}⟩`, the common shape of `X_i`, `α_i`, `χ_i`, `f_i`
and `d_i`. -/
def cubAU_cl_mono (i : Fin W) (c : Finset (Fin W) → R) :
    Matrix (Finset (Fin W)) (Finset (Fin W)) R :=
  Matrix.of fun S T ↦ if S = symmDiff T {i} then c T else 0

/-- Right multiplication by a monomial matrix: `(M m_j(d))_{S,T} = M_{S, T ∆ {j}} d(T)`. -/
theorem cubAU_cl_mul_mono_apply (M : Matrix (Finset (Fin W)) (Finset (Fin W)) R) (j : Fin W)
    (d : Finset (Fin W) → R) (S T : Finset (Fin W)) :
    (M * cubAU_cl_mono j d) S T = M S (symmDiff T {j}) * d T := by
  simp only [Matrix.mul_apply, cubAU_cl_mono, Matrix.of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The product of two monomial matrices:
`(m_i(c) m_j(d))_{S,T} = [S = T ∆ {j} ∆ {i}] c(T ∆ {j}) d(T)`. -/
theorem cubAU_cl_mono_mul_mono_apply (i j : Fin W) (c d : Finset (Fin W) → R)
    (S T : Finset (Fin W)) :
    (cubAU_cl_mono i c * cubAU_cl_mono j d) S T =
      if S = symmDiff (symmDiff T {j}) {i} then c (symmDiff T {j}) * d T else 0 := by
  rw [cubAU_cl_mul_mono_apply]
  simp only [cubAU_cl_mono, Matrix.of_apply, ite_mul, zero_mul]

/-- The product of two monomial matrices at the same site is diagonal:
`m_i(c) m_i(d) = diag(c(T ∆ {i}) d(T))`. -/
theorem cubAU_cl_mono_mul_mono_same (i : Fin W) (c d : Finset (Fin W) → R) :
    cubAU_cl_mono i c * cubAU_cl_mono i d =
      Matrix.diagonal fun T ↦ c (symmDiff T {i}) * d T := by
  ext S T
  rw [cubAU_cl_mono_mul_mono_apply, symmDiff_symmDiff_cancel_right, Matrix.diagonal_apply]
  by_cases h : S = T
  · subst h
    rfl
  · simp [h]

/-- The anticommutator of two monomial matrices, when the coefficient identity
`c(T ∆ {j}) d(T) + d(T ∆ {i}) c(T) = δ_{ij} e` holds for all `T`, is `δ_{ij} e I`. -/
theorem cubAU_cl_mono_anticomm (i j : Fin W) (c d : Finset (Fin W) → R) (e : R)
    (h : ∀ T, c (symmDiff T {j}) * d T + d (symmDiff T {i}) * c T = if i = j then e else 0) :
    cubAU_cl_mono i c * cubAU_cl_mono j d + cubAU_cl_mono j d * cubAU_cl_mono i c =
      if i = j then Matrix.diagonal (fun _ ↦ e) else 0 := by
  ext S T
  rw [Matrix.add_apply, cubAU_cl_mono_mul_mono_apply, cubAU_cl_mono_mul_mono_apply,
    symmDiff_right_comm T {i} {j}]
  by_cases hS : S = symmDiff (symmDiff T {j}) {i}
  · simp only [hS, ↓reduceIte]
    rw [h]
    by_cases hij : i = j
    · subst hij
      simp [symmDiff_symmDiff_cancel_right]
    · simp [hij]
  · simp only [hS, ↓reduceIte, add_zero]
    by_cases hij : i = j
    · subst hij
      rw [symmDiff_symmDiff_cancel_right] at hS
      simp [hS]
    · simp [hij]

/-- Transpose of a monomial matrix: `m_i(c)ᵀ = m_i(T ↦ c(T ∆ {i}))`. -/
theorem cubAU_cl_mono_transpose (i : Fin W) (c : Finset (Fin W) → R) :
    (cubAU_cl_mono i c)ᵀ = cubAU_cl_mono i fun T ↦ c (symmDiff T {i}) := by
  ext S T
  simp only [Matrix.transpose_apply, cubAU_cl_mono, Matrix.of_apply]
  by_cases h : S = symmDiff T {i}
  · subst h
    simp [symmDiff_symmDiff_cancel_right]
  · have h' : ¬ T = symmDiff S {i} := fun h' ↦ h (cubAU_cl_eq_symmDiff_comm.2 h')
    simp [h, h']

/-- Action of a monomial matrix on a vector: `(m_i(c) v)_S = c(S ∆ {i}) v_{S ∆ {i}}`. -/
theorem cubAU_cl_mono_mulVec (i : Fin W) (c : Finset (Fin W) → R) (v : Finset (Fin W) → R)
    (S : Finset (Fin W)) :
    (cubAU_cl_mono i c *ᵥ v) S = c (symmDiff S {i}) * v (symmDiff S {i}) := by
  simp only [Matrix.mulVec, dotProduct, cubAU_cl_mono, Matrix.of_apply, ite_mul, zero_mul,
    cubAU_cl_eq_symmDiff_comm (S := S), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `X_i` is the monomial matrix with coefficient `1`. -/
theorem cubAU_cl_X_eq (i : Fin W) : cubAT_X R W i = cubAU_cl_mono i fun _ ↦ 1 := rfl

/-- The action of a matrix on a basis vector: `M |T⟩` is the column `T` of `M`. -/
theorem cubAU_cl_mulVec_ket (M : Matrix (Finset (Fin W)) (Finset (Fin W)) R)
    (T : Finset (Fin W)) : M *ᵥ cubAU_ket R W T = fun S ↦ M S T := by
  ext S
  simp [cubAU_ket, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The Jordan–Wigner string `∏_{k<i} Z_k` is diagonal with entry `(-1)^{|S ∩ [0, i)|}`. -/
theorem cubAU_string_eq (i : Fin W) :
    cubAU_string R W i = Matrix.diagonal fun S ↦ (-1) ^ (S.filter fun k ↦ k < i).card := by
  have hmap : ∀ l : List (Fin W), (l.map (cubAT_Z R W)).prod =
      Matrix.diagonal fun S ↦ (l.map fun k ↦ if k ∈ S then (-1 : R) else 1).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, cubAT_Z, Matrix.diagonal_mul_diagonal]
      simp
  rw [cubAU_string, hmap]
  congr 1
  ext S
  rw [← List.prod_toFinset _ ((List.nodup_finRange W).filter _), List.toFinset_filter,
    List.toFinset_finRange, Finset.prod_ite_mem, Finset.prod_const]
  congr 2
  ext k
  simp [and_comm]

/-- The entries of `α_i`: `α_i |T⟩ = (-1)^{|T ∩ [0, i)|} |T ∆ {i}⟩`. -/
theorem cubAU_alpha_apply (i : Fin W) (S T : Finset (Fin W)) :
    cubAU_alpha R W i S T =
      if S = symmDiff T {i} then (-1) ^ (T.filter fun k ↦ k < i).card else 0 := by
  rw [cubAU_alpha, cubAU_string_eq, Matrix.diagonal_mul]
  simp only [cubAT_X, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · subst h
    rw [cubAU_cl_sgn_symmDiff]
    simp
  · rfl

/-- The entries of `χ_i`: `χ_i |T⟩ = ±(-1)^{|T ∩ [0, i)|} |T ∆ {i}⟩`, with sign `+` if `i ∈ T`
and `-` if `i ∉ T`. -/
theorem cubAU_chi_apply (i : Fin W) (S T : Finset (Fin W)) :
    cubAU_chi R W i S T =
      if S = symmDiff T {i} then
        (-1) ^ (T.filter fun k ↦ k < i).card * (if i ∈ T then 1 else -1) else 0 := by
  rw [cubAU_chi, cubAU_string_eq, Matrix.diagonal_mul]
  simp only [cubAU_Ystar, Matrix.of_apply]
  by_cases h : S = symmDiff T {i}
  · subst h
    simp only [↓reduceIte]
    rw [cubAU_cl_sgn_symmDiff]
    simp
  · simp [h]

/-- `α_i` is the monomial matrix with coefficient `(-1)^{|T ∩ [0, i)|}`. -/
theorem cubAU_cl_alpha_eq (i : Fin W) :
    cubAU_alpha R W i = cubAU_cl_mono i fun T ↦ (-1) ^ (T.filter fun k ↦ k < i).card := by
  ext S T
  rw [cubAU_alpha_apply]
  rfl

/-- `χ_i` is the monomial matrix with coefficient `±(-1)^{|T ∩ [0, i)|}`. -/
theorem cubAU_cl_chi_eq (i : Fin W) :
    cubAU_chi R W i = cubAU_cl_mono i fun T ↦
      (-1) ^ (T.filter fun k ↦ k < i).card * (if i ∈ T then 1 else -1) := by
  ext S T
  rw [cubAU_chi_apply]
  rfl

/-- `α_i² = I`. -/
theorem cubAU_cl_alpha_mul_self (i : Fin W) : cubAU_alpha R W i * cubAU_alpha R W i = 1 := by
  rw [cubAU_cl_alpha_eq, cubAU_cl_mono_mul_mono_same, ← Matrix.diagonal_one]
  congr 1
  ext T
  rw [cubAU_cl_sgn_symmDiff]
  simp [cubAU_cl_sgn_mul_self]

/-- `χ_i² = -I`. -/
theorem cubAU_cl_chi_mul_self (i : Fin W) : cubAU_chi R W i * cubAU_chi R W i = -1 := by
  rw [cubAU_cl_chi_eq, cubAU_cl_mono_mul_mono_same, ← Matrix.diagonal_one, Matrix.diagonal_neg]
  congr 1
  ext T
  rw [cubAU_cl_sgn_symmDiff, cubAU_cl_eps_symmDiff]
  have h := cubAU_cl_sgn_mul_self (R := R) (T.filter fun k ↦ k < i).card
  by_cases hi : i ∈ T
  · simp only [lt_irrefl, ↓reduceIte, hi, one_mul, mul_one]
    linear_combination (-1 : R) * h
  · simp only [lt_irrefl, ↓reduceIte, hi, one_mul]
    linear_combination (-1 : R) * h

/-- `α_iᵀ = α_i` (tex 4170). -/
theorem cubAU_alpha_transpose (i : Fin W) : (cubAU_alpha R W i)ᵀ = cubAU_alpha R W i := by
  rw [cubAU_cl_alpha_eq, cubAU_cl_mono_transpose]
  congr 1
  funext T
  rw [cubAU_cl_sgn_symmDiff]
  simp

/-- `χ_iᵀ = -χ_i` (tex 4170). -/
theorem cubAU_chi_transpose (i : Fin W) : (cubAU_chi R W i)ᵀ = -cubAU_chi R W i := by
  rw [cubAU_cl_chi_eq, cubAU_cl_mono_transpose]
  ext S T
  simp only [cubAU_cl_mono, Matrix.of_apply, Matrix.neg_apply]
  rw [cubAU_cl_sgn_symmDiff, cubAU_cl_eps_symmDiff]
  by_cases h : S = symmDiff T {i}
  · by_cases hi : i ∈ T <;> simp [h, hi]
  · simp [h]

/-- `α_i α_j + α_j α_i = 2 δ_{ij} I` (tex 4171). -/
theorem cubAU_alpha_anticomm (i j : Fin W) :
    cubAU_alpha R W i * cubAU_alpha R W j + cubAU_alpha R W j * cubAU_alpha R W i =
      if i = j then 2 else 0 := by
  rw [cubAU_cl_alpha_eq, cubAU_cl_alpha_eq, cubAU_cl_mono_anticomm i j _ _ 2]
  · split_ifs
    · ext S T
      simp [Matrix.diagonal_apply, Matrix.ofNat_apply]
    · rfl
  · intro T
    rw [cubAU_cl_sgn_symmDiff, cubAU_cl_sgn_symmDiff]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, hij.ne, not_lt_of_gt hij]
      ring
    · simp only [lt_irrefl, ↓reduceIte, one_mul]
      linear_combination 2 * cubAU_cl_sgn_mul_self (R := R) (T.filter fun k ↦ k < i).card
    · simp [hij, hij.ne', not_lt_of_gt hij]
      ring

/-- `χ_i χ_j + χ_j χ_i = -2 δ_{ij} I` (tex 4171). -/
theorem cubAU_chi_anticomm (i j : Fin W) :
    cubAU_chi R W i * cubAU_chi R W j + cubAU_chi R W j * cubAU_chi R W i =
      if i = j then -2 else 0 := by
  rw [cubAU_cl_chi_eq, cubAU_cl_chi_eq, cubAU_cl_mono_anticomm i j _ _ (-2)]
  · split_ifs
    · ext S T
      by_cases hST : S = T <;> simp [hST, Matrix.ofNat_apply]
    · rfl
  · intro T
    rw [cubAU_cl_sgn_symmDiff, cubAU_cl_sgn_symmDiff, cubAU_cl_eps_symmDiff,
      cubAU_cl_eps_symmDiff]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [hij, hij.ne, not_lt_of_gt hij, hij.ne', ↓reduceIte]
      split_ifs <;> ring
    · simp only [lt_irrefl, ↓reduceIte, one_mul]
      have h := cubAU_cl_sgn_mul_self (R := R) (T.filter fun k ↦ k < i).card
      split_ifs <;> linear_combination (-2) * h
    · simp only [hij, hij.ne, not_lt_of_gt hij, hij.ne', ↓reduceIte]
      split_ifs <;> ring

/-- `α_i χ_j + χ_j α_i = 0` (tex 4171). -/
theorem cubAU_alpha_chi_anticomm (i j : Fin W) :
    cubAU_alpha R W i * cubAU_chi R W j + cubAU_chi R W j * cubAU_alpha R W i = 0 := by
  rw [cubAU_cl_alpha_eq, cubAU_cl_chi_eq, cubAU_cl_mono_anticomm i j _ _ 0]
  · simp
  · intro T
    rw [cubAU_cl_sgn_symmDiff, cubAU_cl_sgn_symmDiff, cubAU_cl_eps_symmDiff]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [hij, hij.ne, not_lt_of_gt hij, hij.ne', ↓reduceIte]
      ring
    · simp only [lt_irrefl, ↓reduceIte]
      ring
    · simp only [hij, hij.ne, not_lt_of_gt hij, hij.ne', ↓reduceIte]
      ring

/-- `Z_i = χ_i α_i` (tex 4172). -/
theorem cubAU_Z_eq (i : Fin W) : cubAT_Z R W i = cubAU_chi R W i * cubAU_alpha R W i := by
  rw [cubAU_cl_chi_eq, cubAU_cl_alpha_eq, cubAU_cl_mono_mul_mono_same, cubAT_Z]
  congr 1
  funext T
  rw [cubAU_cl_sgn_symmDiff, cubAU_cl_eps_symmDiff]
  have h := cubAU_cl_sgn_mul_self (R := R) (T.filter fun k ↦ k < i).card
  by_cases hi : i ∈ T
  · simp only [hi, lt_irrefl, ↓reduceIte]
    linear_combination h
  · simp only [hi, lt_irrefl, ↓reduceIte]
    linear_combination (-1 : R) * h

/-- `X_i X_{i+1} = -χ_i α_{i+1}` (tex 4172). -/
theorem cubAU_J_eq (e : Fin (W - 1)) :
    cubAT_J R W e = -(cubAU_chi R W (cubAT_edgeL e) * cubAU_alpha R W (cubAT_edgeR e)) := by
  rw [cubAT_J, cubAU_cl_X_eq, cubAU_cl_X_eq, cubAU_cl_chi_eq, cubAU_cl_alpha_eq]
  ext S T
  rw [Matrix.neg_apply, cubAU_cl_mono_mul_mono_apply, cubAU_cl_mono_mul_mono_apply]
  by_cases hS : S = symmDiff (symmDiff T {cubAT_edgeR e}) {cubAT_edgeL e}
  · simp only [hS, ↓reduceIte]
    rw [cubAU_cl_sgn_symmDiff, cubAU_cl_eps_symmDiff, cubAU_cl_sgn_edgeR]
    have hlt := cubAU_cl_edgeL_lt_edgeR e
    have h := cubAU_cl_sgn_mul_self (R := R) (T.filter fun k ↦ k < cubAT_edgeL e).card
    simp only [not_lt_of_gt hlt, hlt.ne, ↓reduceIte, one_mul]
    by_cases hL : cubAT_edgeL e ∈ T
    · simp only [hL, ↓reduceIte]
      linear_combination (-1 : R) * h
    · simp only [hL, ↓reduceIte]
      linear_combination (-1 : R) * h
  · simp [hS]

/-- `χ_e J_e = α_{e+1}` for the bond operator `J_e = X_e X_{e+1}`. -/
theorem cubAU_chi_mul_J (e : Fin (W - 1)) :
    cubAU_chi R W (cubAT_edgeL e) * cubAT_J R W e = cubAU_alpha R W (cubAT_edgeR e) := by
  rw [cubAU_J_eq, mul_neg, ← mul_assoc, cubAU_cl_chi_mul_self, neg_one_mul, neg_neg]

/-- `α_{e+1} J_e = χ_e` for the bond operator `J_e = X_e X_{e+1}`. -/
theorem cubAU_alpha_mul_J (e : Fin (W - 1)) :
    cubAU_alpha R W (cubAT_edgeR e) * cubAT_J R W e = cubAU_chi R W (cubAT_edgeL e) := by
  rw [cubAU_J_eq, mul_neg, ← mul_assoc,
    eq_neg_of_add_eq_zero_left (cubAU_alpha_chi_anticomm (R := R) _ _), neg_mul, neg_neg,
    mul_assoc, cubAU_cl_alpha_mul_self, mul_one]

/-- The bond operator `J_e` anticommutes with `χ_e` and `α_{e+1}` and commutes with every other
Clifford generator (tex 4180-4185). -/
theorem cubAU_J_mul_maj (e : Fin (W - 1)) (k : Fin W ⊕ Fin W) :
    cubAT_J R W e * cubAU_maj R W k =
      (if k = Sum.inr (cubAT_edgeL e) ∨ k = Sum.inl (cubAT_edgeR e) then -1 else 1 : R) •
        (cubAU_maj R W k * cubAT_J R W e) := by
  have hac : ∀ a b : Fin W, cubAU_alpha R W a * cubAU_chi R W b =
      -(cubAU_chi R W b * cubAU_alpha R W a) :=
    fun a b ↦ eq_neg_of_add_eq_zero_left (cubAU_alpha_chi_anticomm a b)
  rcases k with j | j
  · simp only [cubAU_maj, Sum.elim_inl, Sum.inl.injEq, reduceCtorEq, false_or]
    by_cases hj : j = cubAT_edgeR e
    · subst hj
      simp only [↓reduceIte, neg_one_smul]
      rw [cubAU_alpha_mul_J, cubAU_J_eq, neg_mul, mul_assoc, cubAU_cl_alpha_mul_self, mul_one]
    · have haa : cubAU_alpha R W (cubAT_edgeR e) * cubAU_alpha R W j =
          -(cubAU_alpha R W j * cubAU_alpha R W (cubAT_edgeR e)) := by
        refine eq_neg_of_add_eq_zero_left ?_
        rw [cubAU_alpha_anticomm]
        simp [Ne.symm hj]
      simp only [hj, ↓reduceIte, one_smul]
      rw [cubAU_J_eq]
      calc _ = -(cubAU_chi R W (cubAT_edgeL e) *
              (cubAU_alpha R W (cubAT_edgeR e) * cubAU_alpha R W j)) := by
            rw [neg_mul, mul_assoc]
        _ = -(cubAU_alpha R W j * cubAU_chi R W (cubAT_edgeL e)) *
              cubAU_alpha R W (cubAT_edgeR e) := by
            rw [haa, mul_neg, neg_neg, hac, neg_neg, mul_assoc]
        _ = _ := by rw [neg_mul, mul_neg, mul_assoc]
  · simp only [cubAU_maj, Sum.elim_inr, Sum.inr.injEq, reduceCtorEq, or_false]
    by_cases hj : j = cubAT_edgeL e
    · subst hj
      simp only [↓reduceIte, neg_one_smul]
      rw [cubAU_chi_mul_J, cubAU_J_eq, neg_mul, mul_assoc, hac, mul_neg, neg_neg, ← mul_assoc,
        cubAU_cl_chi_mul_self, neg_one_mul]
    · have hcc : cubAU_chi R W (cubAT_edgeL e) * cubAU_chi R W j =
          -(cubAU_chi R W j * cubAU_chi R W (cubAT_edgeL e)) := by
        refine eq_neg_of_add_eq_zero_left ?_
        rw [cubAU_chi_anticomm]
        simp [Ne.symm hj]
      simp only [hj, ↓reduceIte, one_smul]
      rw [cubAU_J_eq]
      calc _ = -(cubAU_chi R W (cubAT_edgeL e) *
              (cubAU_alpha R W (cubAT_edgeR e) * cubAU_chi R W j)) := by
            rw [neg_mul, mul_assoc]
        _ = -(cubAU_chi R W j * cubAU_chi R W (cubAT_edgeL e)) *
              cubAU_alpha R W (cubAT_edgeR e) := by
            rw [hac, mul_neg, neg_neg, ← mul_assoc, hcc]
        _ = _ := by rw [neg_mul, mul_neg, mul_assoc]

/-- The commutator of the quadratic expression `X_e X_{e+1} = -χ_e α_{e+1}` with any Clifford
generator is a linear combination of the generators (tex 4226-4227). -/
theorem cubAU_J_commutator_mem (e : Fin (W - 1)) (k : Fin W ⊕ Fin W) :
    cubAT_J R W e * cubAU_maj R W k - cubAU_maj R W k * cubAT_J R W e ∈
      Submodule.span R (Set.range (cubAU_maj R W)) := by
  rw [cubAU_J_mul_maj]
  rcases k with j | j
  · by_cases hj : j = cubAT_edgeR e
    · subst hj
      simp only [cubAU_maj, Sum.elim_inl, reduceCtorEq, or_true, ↓reduceIte, neg_one_smul]
      rw [cubAU_alpha_mul_J]
      exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.subset_span ⟨Sum.inr _, rfl⟩))
        (Submodule.subset_span ⟨Sum.inr _, rfl⟩)
    · simp only [Sum.inl.injEq, reduceCtorEq, false_or, hj, ↓reduceIte, one_smul, sub_self]
      exact Submodule.zero_mem _
  · by_cases hj : j = cubAT_edgeL e
    · subst hj
      simp only [cubAU_maj, Sum.elim_inr, true_or, ↓reduceIte, neg_one_smul]
      rw [cubAU_chi_mul_J]
      exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.subset_span ⟨Sum.inl _, rfl⟩))
        (Submodule.subset_span ⟨Sum.inl _, rfl⟩)
    · simp only [Sum.inr.injEq, reduceCtorEq, or_false, hj, ↓reduceIte, one_smul, sub_self]
      exact Submodule.zero_mem _

end CommRing

section Algebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {W : ℕ}

/-- Halving a double: `2⁻¹ • (x + x) = x` in a `ℚ`-vector space. -/
theorem cubAU_cl_half_add {M : Type*} [AddCommGroup M] [Module ℚ M] (x : M) :
    (2⁻¹ : ℚ) • (x + x) = x := by
  rw [← two_smul ℚ x, smul_smul]
  norm_num

/-- The entries of the annihilator `f_i`: `f_i |T⟩ = (-1)^{|T ∩ [0, i)|} |T \ {i}⟩` if `i ∈ T`,
and `0` otherwise. -/
theorem cubAU_f_apply (i : Fin W) (S T : Finset (Fin W)) :
    cubAU_f R W i S T =
      if i ∈ T ∧ S = T.erase i then (-1) ^ (T.filter fun k ↦ k < i).card else 0 := by
  rw [cubAU_f, Matrix.smul_apply, Matrix.add_apply, cubAU_alpha_apply, cubAU_chi_apply]
  by_cases hi : i ∈ T
  · rw [cubAU_cl_symmDiff_of_mem hi]
    by_cases hS : S = T.erase i
    · simp only [hS, hi, true_and, ↓reduceIte, mul_one]
      exact cubAU_cl_half_add _
    · simp [hS]
  · simp only [hi, false_and, ↓reduceIte, mul_neg, mul_one]
    split_ifs <;> simp

/-- The entries of the creator `d_i`: `d_i |T⟩ = (-1)^{|T ∩ [0, i)|} |T ∪ {i}⟩` if `i ∉ T`,
and `0` otherwise. -/
theorem cubAU_d_apply (i : Fin W) (S T : Finset (Fin W)) :
    cubAU_d R W i S T =
      if i ∉ T ∧ S = insert i T then (-1) ^ (T.filter fun k ↦ k < i).card else 0 := by
  rw [cubAU_d, Matrix.smul_apply, Matrix.sub_apply, cubAU_alpha_apply, cubAU_chi_apply]
  by_cases hi : i ∈ T
  · simp only [hi, not_true_eq_false, false_and, ↓reduceIte, mul_one]
    split_ifs <;> simp
  · rw [cubAU_cl_symmDiff_of_notMem hi]
    by_cases hS : S = insert i T
    · simp only [hS, hi, not_false_eq_true, true_and, ↓reduceIte, mul_neg, mul_one,
        sub_neg_eq_add]
      exact cubAU_cl_half_add _
    · simp [hS]

/-- `f_i` is the monomial matrix with coefficient `[i ∈ T] (-1)^{|T ∩ [0, i)|}`. -/
theorem cubAU_cl_f_eq_mono (i : Fin W) :
    cubAU_f R W i = cubAU_cl_mono i fun T ↦
      if i ∈ T then (-1) ^ (T.filter fun k ↦ k < i).card else 0 := by
  ext S T
  rw [cubAU_f_apply]
  simp only [cubAU_cl_mono, Matrix.of_apply]
  by_cases hi : i ∈ T
  · simp [hi, cubAU_cl_symmDiff_of_mem hi]
  · simp [hi]

/-- `α_i = f_i + d_i`. -/
theorem cubAU_alpha_eq_f_add_d (i : Fin W) :
    cubAU_alpha R W i = cubAU_f R W i + cubAU_d R W i := by
  rw [cubAU_f, cubAU_d, ← smul_add, add_add_sub_cancel, cubAU_cl_half_add]

/-- `χ_i = f_i - d_i`. -/
theorem cubAU_chi_eq_f_sub_d (i : Fin W) :
    cubAU_chi R W i = cubAU_f R W i - cubAU_d R W i := by
  rw [cubAU_f, cubAU_d, ← smul_sub, add_sub_sub_cancel, cubAU_cl_half_add]

/-- `f_iᵀ = d_i` (tex 4198). -/
theorem cubAU_f_transpose (i : Fin W) : (cubAU_f R W i)ᵀ = cubAU_d R W i := by
  rw [cubAU_f, cubAU_d, Matrix.transpose_smul, Matrix.transpose_add, cubAU_alpha_transpose,
    cubAU_chi_transpose, ← sub_eq_add_neg]

/-- `d_iᵀ = f_i`. -/
theorem cubAU_d_transpose (i : Fin W) : (cubAU_d R W i)ᵀ = cubAU_f R W i := by
  rw [cubAU_f, cubAU_d, Matrix.transpose_smul, Matrix.transpose_sub, cubAU_alpha_transpose,
    cubAU_chi_transpose, sub_neg_eq_add]

/-- `f_i f_j + f_j f_i = 0` (tex 4196). -/
theorem cubAU_f_anticomm (i j : Fin W) :
    cubAU_f R W i * cubAU_f R W j + cubAU_f R W j * cubAU_f R W i = 0 := by
  have key : (cubAU_alpha R W i + cubAU_chi R W i) * (cubAU_alpha R W j + cubAU_chi R W j) +
      (cubAU_alpha R W j + cubAU_chi R W j) * (cubAU_alpha R W i + cubAU_chi R W i) =
      (cubAU_alpha R W i * cubAU_alpha R W j + cubAU_alpha R W j * cubAU_alpha R W i) +
      (cubAU_alpha R W i * cubAU_chi R W j + cubAU_chi R W j * cubAU_alpha R W i) +
      (cubAU_alpha R W j * cubAU_chi R W i + cubAU_chi R W i * cubAU_alpha R W j) +
      (cubAU_chi R W i * cubAU_chi R W j + cubAU_chi R W j * cubAU_chi R W i) := by
    simp only [add_mul, mul_add]
    abel
  rw [cubAU_f, cubAU_f, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, key,
    cubAU_alpha_anticomm, cubAU_alpha_chi_anticomm, cubAU_alpha_chi_anticomm, cubAU_chi_anticomm]
  split_ifs <;> simp

/-- `d_i d_j + d_j d_i = 0` (tex 4197). -/
theorem cubAU_d_anticomm (i j : Fin W) :
    cubAU_d R W i * cubAU_d R W j + cubAU_d R W j * cubAU_d R W i = 0 := by
  have key : (cubAU_alpha R W i - cubAU_chi R W i) * (cubAU_alpha R W j - cubAU_chi R W j) +
      (cubAU_alpha R W j - cubAU_chi R W j) * (cubAU_alpha R W i - cubAU_chi R W i) =
      (cubAU_alpha R W i * cubAU_alpha R W j + cubAU_alpha R W j * cubAU_alpha R W i) -
      (cubAU_alpha R W i * cubAU_chi R W j + cubAU_chi R W j * cubAU_alpha R W i) -
      (cubAU_alpha R W j * cubAU_chi R W i + cubAU_chi R W i * cubAU_alpha R W j) +
      (cubAU_chi R W i * cubAU_chi R W j + cubAU_chi R W j * cubAU_chi R W i) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [cubAU_d, cubAU_d, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, key,
    cubAU_alpha_anticomm, cubAU_alpha_chi_anticomm, cubAU_alpha_chi_anticomm, cubAU_chi_anticomm]
  split_ifs <;> simp

/-- `f_i d_j + d_j f_i = δ_{ij} I` (tex 4198). -/
theorem cubAU_f_d_anticomm (i j : Fin W) :
    cubAU_f R W i * cubAU_d R W j + cubAU_d R W j * cubAU_f R W i = if i = j then 1 else 0 := by
  have key : (cubAU_alpha R W i + cubAU_chi R W i) * (cubAU_alpha R W j - cubAU_chi R W j) +
      (cubAU_alpha R W j - cubAU_chi R W j) * (cubAU_alpha R W i + cubAU_chi R W i) =
      (cubAU_alpha R W i * cubAU_alpha R W j + cubAU_alpha R W j * cubAU_alpha R W i) -
      (cubAU_alpha R W i * cubAU_chi R W j + cubAU_chi R W j * cubAU_alpha R W i) +
      (cubAU_alpha R W j * cubAU_chi R W i + cubAU_chi R W i * cubAU_alpha R W j) -
      (cubAU_chi R W i * cubAU_chi R W j + cubAU_chi R W j * cubAU_chi R W i) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub]
    abel
  rw [cubAU_f, cubAU_d, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, key,
    cubAU_alpha_anticomm, cubAU_alpha_chi_anticomm, cubAU_alpha_chi_anticomm, cubAU_chi_anticomm]
  split_ifs
  · have h2 : (2 : Matrix (Finset (Fin W)) (Finset (Fin W)) R) = (2 : ℚ) • 1 := by
      rw [two_smul, one_add_one_eq_two]
    rw [sub_zero, add_zero, sub_neg_eq_add, h2, ← add_smul, smul_smul]
    norm_num
  · simp

/-- The anticommutators of the column `(f_1, …, f_W, d_1, …, d_W)` are the scalars
`[[0, I], [I, 0]]`. -/
theorem cubAU_gen_anticomm (k l : Fin W ⊕ Fin W) :
    cubAU_gen R W k * cubAU_gen R W l + cubAU_gen R W l * cubAU_gen R W k =
      cubAU_Gmat R W k l • (1 : Matrix (Finset (Fin W)) (Finset (Fin W)) R) := by
  rcases k with i | i <;> rcases l with j | j
  · simp only [cubAU_gen, cubAU_Gmat, Sum.elim_inl, Matrix.fromBlocks_apply₁₁,
      Matrix.zero_apply, zero_smul]
    exact cubAU_f_anticomm i j
  · simp only [cubAU_gen, cubAU_Gmat, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.one_apply]
    rw [cubAU_f_d_anticomm]
    split_ifs <;> simp
  · simp only [cubAU_gen, cubAU_Gmat, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁,
      Matrix.one_apply]
    rw [add_comm, cubAU_f_d_anticomm]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]
  · simp only [cubAU_gen, cubAU_Gmat, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_smul]
    exact cubAU_d_anticomm i j

/-- `f_i |∅⟩ = 0` (tex 4200). -/
theorem cubAU_f_mulVec_vac (i : Fin W) : cubAU_f R W i *ᵥ cubAU_ket R W ∅ = 0 := by
  rw [cubAU_cl_mulVec_ket]
  funext S
  rw [cubAU_f_apply]
  simp

/-- `d_{s_1} ⋯ d_{s_r} |∅⟩ = |{s_1, …, s_r}⟩` for `s_1 < ⋯ < s_r` (tex 4201-4204). -/
theorem cubAU_d_prod_vac (S : Finset (Fin W)) :
    ((S.sort (· ≤ ·)).map (cubAU_d R W)).prod *ᵥ cubAU_ket R W ∅ = cubAU_ket R W S := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun h ↦ lt_irrefl a (ha a h)
    rw [Finset.sort_insert _ (fun b hb ↦ (ha b hb).le) haS, List.map_cons, List.prod_cons,
      ← Matrix.mulVec_mulVec, ih, cubAU_cl_mulVec_ket]
    funext U
    rw [cubAU_d_apply]
    have hf : S.filter (fun k ↦ k < a) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x hx ↦ not_lt.2 (ha x hx).le
    simp [cubAU_ket, Pi.single_apply, haS, hf]

/-- The common kernel of the annihilators `f_i` is spanned by `|∅⟩`. -/
theorem cubAU_ker_f {v : Finset (Fin W) → R} (h : ∀ i, cubAU_f R W i *ᵥ v = 0) :
    v = v ∅ • cubAU_ket R W ∅ := by
  funext T
  rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp [cubAU_ket]
  · have h1 := congrFun (h i) (T.erase i)
    rw [cubAU_cl_f_eq_mono, cubAU_cl_mono_mulVec,
      cubAU_cl_symmDiff_of_notMem (Finset.notMem_erase i T), Finset.insert_erase hi] at h1
    simp only [hi, ↓reduceIte, Pi.zero_apply] at h1
    have hT : T ≠ ∅ := Finset.ne_empty_of_mem hi
    simp only [cubAU_ket, Pi.smul_apply, Pi.single_apply, hT, ↓reduceIte, smul_zero]
    calc v T = (-1) ^ (T.filter fun k ↦ k < i).card *
          ((-1) ^ (T.filter fun k ↦ k < i).card * v T) := by
          rw [← mul_assoc, cubAU_cl_sgn_mul_self, one_mul]
      _ = 0 := by rw [h1, mul_zero]

/-- The `2W` operators `f_1, …, f_W, d_1, …, d_W` are linearly independent over `R`. -/
theorem cubAU_gen_linearIndependent (a : Fin W ⊕ Fin W → R)
    (h : ∑ k, a k • cubAU_gen R W k = 0) : a = 0 := by
  have hS : ∀ S T, ∑ k, a k * cubAU_gen R W k S T = 0 := by
    intro S T
    have := congrFun (congrFun h S) T
    simpa [Matrix.sum_apply] using this
  funext k
  rcases k with i | i
  · have h1 := hS ∅ {i}
    rw [Fintype.sum_sum_type] at h1
    have e1 : ∀ x, cubAU_f R W x ∅ {i} = if x = i then 1 else 0 := by
      intro x
      rw [cubAU_f_apply]
      by_cases hx : x = i
      · subst hx
        simp [Finset.filter_singleton]
      · simp [hx]
    have e2 : ∀ x, cubAU_d R W x ∅ {i} = 0 := by
      intro x
      rw [cubAU_d_apply]
      simp [(Finset.insert_nonempty x {i}).ne_empty.symm]
    simpa [cubAU_gen, e1, e2] using h1
  · have h1 := hS {i} ∅
    rw [Fintype.sum_sum_type] at h1
    simpa [cubAU_gen, cubAU_f_apply, cubAU_d_apply] using h1

/-- The `R`-span of the Clifford generators `α_i, χ_i` is that of the `f_i, d_i`. -/
theorem cubAU_span_maj_eq_span_gen :
    Submodule.span R (Set.range (cubAU_maj R W)) =
      Submodule.span R (Set.range (cubAU_gen R W)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with i | i
    · simp only [cubAU_maj, Sum.elim_inl]
      rw [cubAU_alpha_eq_f_add_d]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
        (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
    · simp only [cubAU_maj, Sum.elim_inr]
      rw [cubAU_chi_eq_f_sub_d]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
        (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with i | i
    · simp only [cubAU_gen, Sum.elim_inl]
      rw [cubAU_f]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span ⟨Sum.inl i, rfl⟩) (Submodule.subset_span ⟨Sum.inr i, rfl⟩))
    · simp only [cubAU_gen, Sum.elim_inr]
      rw [cubAU_d]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨Sum.inl i, rfl⟩) (Submodule.subset_span ⟨Sum.inr i, rfl⟩))

/-- `c^{N_W} f_i = c⁻¹ f_i c^{N_W}`, in the form `c (c^{N_W} f_i) = f_i c^{N_W}` (tex 4213). -/
theorem cubAU_cPowN_mul_f (c : R) (i : Fin W) :
    c • (cubAT_cPowN W c * cubAU_f R W i) = cubAU_f R W i * cubAT_cPowN W c := by
  ext S T
  rw [Matrix.smul_apply, cubAT_cPowN, Matrix.diagonal_mul, Matrix.mul_diagonal, cubAU_f_apply,
    smul_eq_mul]
  split_ifs with h
  · obtain ⟨hi, rfl⟩ := h
    rw [Finset.card_erase_of_mem hi]
    obtain ⟨n, hn⟩ : ∃ n, T.card = n + 1 := ⟨T.card - 1, by
      have := Finset.card_pos.2 ⟨i, hi⟩; omega⟩
    rw [hn, Nat.add_sub_cancel, pow_succ]
    ring
  · simp

/-- `c^{N_W} d_i = c d_i c^{N_W}` (tex 4213-4214). -/
theorem cubAU_cPowN_mul_d (c : R) (i : Fin W) :
    cubAT_cPowN W c * cubAU_d R W i = c • (cubAU_d R W i * cubAT_cPowN W c) := by
  ext S T
  rw [Matrix.smul_apply, cubAT_cPowN, Matrix.diagonal_mul, Matrix.mul_diagonal, cubAU_d_apply,
    smul_eq_mul]
  split_ifs with h
  · obtain ⟨hi, rfl⟩ := h
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    ring
  · simp

end Algebra

end

end Ising3D
