import Ising.PaperII.Automata.Cofactors.Grass

/-!
# Stage AI: `det A = (Pf A)²` over every commutative ring, and the congruence formula

* `cubAI_det_eq_Pf_sq`: for a skew-symmetric matrix `A` with zero diagonal, indexed by a finite
  linear order, over any commutative ring, `det A = (Pf A)²` (Lemma `mod:lem-pf-det`, tex
  l.1968-1972);
* `cubAI_Pf_congr`: `Pf(Sᵀ A S) = det S · Pf A` (the congruence formula of the proof, l.1988).

Route (different from the paper's symplectic normal form). By specialisation it suffices to
treat the generic skew-symmetric matrix `X` over `ℤ[x_{ij}]`, an integral domain of
characteristic zero, inside its fraction field `K`. Odd size: `det X = det Xᵀ = -det X`.
Even size `2m + 2`, by induction on `m`: `Pf X ≠ 0` (it specialises to `1` at the standard
symplectic matrix), so `X` is invertible over `K` (Pfaffian adjugate, `cubAI_pfAdj_mul`);
with `G = X⁻¹` and `G'` its restriction to the first `2m` indices,
`X_{2m,2m+1} = Pf X · (-1)^m · Pf G'` (`cubAI_thetaList_jacobi`, `cubAI_thetaList_castAdd`),
`det X · det G' = X_{2m,2m+1}²` (block-triangular factorisation of `X · N`, `N` the identity
with its first `2m` columns replaced by those of `G`), and `det G' = (Pf G')²` by induction.
Congruence: `Pf(Yᵀ X Y)² = (det Y · Pf X)²` for generic `X, Y`; the sign is fixed by `Y = 1`.

Helper declarations (prefix `cubAI_dt_`):
* `cubAI_dt_gen W`: the generic skew-symmetric matrix over `ℤ[x_p : p ∈ W × W]`, and
  `cubAI_dt_spec A`: the specialisation `x_{(i,j)} ↦ A i j` (`cubAI_dt_gen_map`);
* `cubAI_dt_J n`: the standard symplectic matrix, with `Pf J = 1` in even size;
* `cubAI_dt_det_block`: `det Y · det G₁₁ = det Y₂₂` whenever `Y G = 1` (block form);
* `cubAI_dt_gen_odd`, `cubAI_dt_gen_even`, `cubAI_dt_gen_fin`: `det X = (Pf X)²` for the
  generic matrix on `Fin n`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]

/-- The generic skew-symmetric matrix with zero diagonal over `ℤ[x_p : p ∈ W × W]`: the entry
`(i, j)` is `x_{(i,j)}` for `i < j`, `-x_{(j,i)}` for `j < i`, and `0` for `i = j`. -/
noncomputable def cubAI_dt_gen (W : Type*) [LinearOrder W] :
    Matrix W W (MvPolynomial (W × W) ℤ) :=
  Matrix.of fun i j ↦
    if i < j then MvPolynomial.X (i, j) else if j < i then -MvPolynomial.X (j, i) else 0

/-- The specialisation `x_{(i,j)} ↦ A i j` of the generic entries to the entries of a matrix
`A` over `R`. -/
noncomputable def cubAI_dt_spec {W : Type*} (A : Matrix W W R) :
    MvPolynomial (W × W) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) fun p ↦ A p.1 p.2

/-- The generic matrix is skew-symmetric with zero diagonal. -/
theorem cubAI_dt_gen_isAlt (W : Type*) [LinearOrder W] : cubAI_IsAlt (cubAI_dt_gen W) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [cubAI_dt_gen, Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, lt_asymm h]
    · simp
    · simp [h, lt_asymm h]
  · simp [cubAI_dt_gen]

/-- Every skew-symmetric matrix `A` with zero diagonal is the specialisation of the generic
matrix at `x_{(i,j)} = A i j`. -/
theorem cubAI_dt_gen_map {W : Type*} [LinearOrder W] {A : Matrix W W R}
    (hA : cubAI_IsAlt A) : (cubAI_dt_gen W).map (cubAI_dt_spec A) = A := by
  ext i j
  simp only [Matrix.map_apply, cubAI_dt_gen, Matrix.of_apply, cubAI_dt_spec]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h]
  · simp [hA.2 i]
  · simp [h, lt_asymm h, hA.1 j i]

/-- If `det = Pf²` holds for the generic matrix on `W`, it holds for every skew-symmetric
matrix with zero diagonal on `W` over every commutative ring. -/
theorem cubAI_dt_of_gen {W : Type*} [Fintype W] [LinearOrder W]
    (h : (cubAI_dt_gen W).det = cubAI_Pf (cubAI_dt_gen W) ^ 2) (A : Matrix W W R)
    (hA : cubAI_IsAlt A) : A.det = cubAI_Pf A ^ 2 := by
  have h2 := congrArg (cubAI_dt_spec A) h
  rwa [map_pow, cubAI_Pf_map, RingHom.map_det, RingHom.mapMatrix_apply,
    cubAI_dt_gen_map hA] at h2

/-- Over an integral domain of characteristic zero, a matrix `M` with `Mᵀ = -M` is
skew-symmetric with zero diagonal. -/
theorem cubAI_dt_isAlt_of_transpose {W : Type*} {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] {M : Matrix W W K} (hM : M.transpose = -M) : cubAI_IsAlt M := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have := congrFun (congrFun hM i) j
    simpa using this
  · have := congrFun (congrFun hM i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    have h2 : M i i + M i i = 0 := by linear_combination this
    simpa using h2

/-- Odd size: the generic matrix has `det X = 0 = (Pf X)²`, since `det X = det Xᵀ = -det X` in
a domain of characteristic zero and there is no perfect matching. -/
theorem cubAI_dt_gen_odd (W : Type*) [Fintype W] [LinearOrder W] (hW : Odd (Fintype.card W)) :
    (cubAI_dt_gen W).det = cubAI_Pf (cubAI_dt_gen W) ^ 2 := by
  have hPf : cubAI_Pf (cubAI_dt_gen W) = 0 := by
    rw [cubAI_Pf_eq_pfOn]
    exact cubAI_pfOn_odd _ (by simpa using hW)
  have ht : (cubAI_dt_gen W).transpose = -cubAI_dt_gen W := by
    ext i j
    simp [(cubAI_dt_gen_isAlt W).1 i j]
  have h1 := Matrix.det_transpose (cubAI_dt_gen W)
  rw [ht, Matrix.det_neg, hW.neg_one_pow] at h1
  have h2 : (cubAI_dt_gen W).det + (cubAI_dt_gen W).det = 0 := by linear_combination -h1
  rw [hPf]
  simpa using h2

/-- The entries of the standard symplectic matrix: `1` at `(a, a + 1)` and `-1` at `(a + 1, a)`
for even `a`, and `0` elsewhere. -/
def cubAI_dt_jN (a b : ℕ) : ℤ :=
  if a % 2 = 0 ∧ b = a + 1 then 1 else if b % 2 = 0 ∧ a = b + 1 then -1 else 0

/-- The standard symplectic matrix `J` of size `n` (blocks `[[0, 1], [-1, 0]]` on the
diagonal). -/
def cubAI_dt_J (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ cubAI_dt_jN i j

/-- The standard symplectic matrix is skew-symmetric with zero diagonal. -/
theorem cubAI_dt_J_isAlt (n : ℕ) : cubAI_IsAlt (cubAI_dt_J n) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [cubAI_dt_J, Matrix.of_apply, cubAI_dt_jN] <;> split_ifs <;> omega

/-- Removing the first two indices of `J` of size `n + 2` gives `J` of size `n`. -/
theorem cubAI_dt_J_submatrix (n : ℕ) :
    (cubAI_dt_J (n + 2)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
      cubAI_dt_J n := by
  ext i j
  simp only [cubAI_dt_J, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply,
    Fin.val_succ, cubAI_dt_jN]
  split_ifs <;> omega

/-- The standard symplectic matrix of size `2m` has Pfaffian `1`. -/
theorem cubAI_dt_Pf_J (m : ℕ) : cubAI_Pf (cubAI_dt_J (2 * m)) = 1 := by
  induction m with
  | zero =>
    show cubAI_Pf (cubAI_dt_J 0) = 1
    rw [cubAI_Pf_eq_pfOn, Finset.univ_eq_empty, cubAI_pfOn_empty]
  | succ m ih =>
    show cubAI_Pf (cubAI_dt_J (2 * m + 2)) = 1
    rw [cubAI_Pf_succ_succ, Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      rw [cubAI_dt_J_submatrix, ih]
      simp [cubAI_dt_J, cubAI_dt_jN]
    · intro j _ hj
      have hj' : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
      have h0 : cubAI_dt_J (2 * m + 2) 0 j.succ = 0 := by
        show cubAI_dt_jN 0 ((j : ℕ) + 1) = 0
        unfold cubAI_dt_jN
        split_ifs with h1 h2
        · omega
        · exact h2.2.elim
        · rfl
      rw [h0, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **Block factorisation.** If `Y G = 1` for block matrices over `p ⊕ q`, then
`det Y · det G₁₁ = det Y₂₂`: with `N = [[G₁₁, 0], [G₂₁, 1]]`, `Y N = [[1, Y₁₂], [0, Y₂₂]]`. -/
theorem cubAI_dt_det_block {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (Y G : Matrix (p ⊕ q) (p ⊕ q) R) (h : Y * G = 1) :
    Y.det * G.toBlocks₁₁.det = Y.toBlocks₂₂.det := by
  have hN : (Matrix.fromBlocks G.toBlocks₁₁ 0 G.toBlocks₂₁ 1).det = G.toBlocks₁₁.det := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hb : Matrix.fromBlocks (Y.toBlocks₁₁ * G.toBlocks₁₁ + Y.toBlocks₁₂ * G.toBlocks₂₁)
      (Y.toBlocks₁₁ * G.toBlocks₁₂ + Y.toBlocks₁₂ * G.toBlocks₂₂)
      (Y.toBlocks₂₁ * G.toBlocks₁₁ + Y.toBlocks₂₂ * G.toBlocks₂₁)
      (Y.toBlocks₂₁ * G.toBlocks₁₂ + Y.toBlocks₂₂ * G.toBlocks₂₂) =
      Matrix.fromBlocks 1 0 0 1 := by
    rw [← Matrix.fromBlocks_multiply, Matrix.fromBlocks_toBlocks, Matrix.fromBlocks_toBlocks, h,
      Matrix.fromBlocks_one]
  obtain ⟨h11, -, h21, -⟩ := Matrix.fromBlocks_inj.mp hb
  have hYN : Y * Matrix.fromBlocks G.toBlocks₁₁ 0 G.toBlocks₂₁ 1 =
      Matrix.fromBlocks 1 Y.toBlocks₁₂ 0 Y.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Y]
    rw [Matrix.fromBlocks_multiply, h11, h21]
    simp
  rw [← hN, ← Matrix.det_mul, hYN, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- `θ_u θ_j` as a list of length two. -/
theorem cubAI_dt_thetaList_two {W : Type*} [LinearOrder W] (u j : W) (x : Finset W → R) :
    cubAI_thetaList 2 ![u, j] x = cubAI_theta u (cubAI_theta j x) := rfl

/-- `θ_u θ_u = 0`. -/
theorem cubAI_dt_theta_self {W : Type*} [LinearOrder W] (u : W) (x : Finset W → R)
    (S : Finset W) : cubAI_theta u (cubAI_theta u x) S = 0 := by
  simp [cubAI_theta]

/-- Even size `2m + 2`: `det X = (Pf X)²` for the generic matrix, given the same identity for
the generic matrix of size `2m`. -/
theorem cubAI_dt_gen_even (m : ℕ)
    (ih : (cubAI_dt_gen (Fin (2 * m))).det = cubAI_Pf (cubAI_dt_gen (Fin (2 * m))) ^ 2) :
    (cubAI_dt_gen (Fin (2 * m + 2))).det = cubAI_Pf (cubAI_dt_gen (Fin (2 * m + 2))) ^ 2 := by
  let P := MvPolynomial (Fin (2 * m + 2) × Fin (2 * m + 2)) ℤ
  let K := FractionRing P
  let X := cubAI_dt_gen (Fin (2 * m + 2))
  let Y : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) K := X.map (algebraMap P K)
  have hinj : Function.Injective (algebraMap P K) := IsFractionRing.injective P K
  have hX := cubAI_dt_gen_isAlt (Fin (2 * m + 2))
  have hY : cubAI_IsAlt Y :=
    ⟨fun i j ↦ by simp [Y, X, hX.1 i j], fun i ↦ by simp [Y, X, hX.2 i]⟩
  -- `Pf X ≠ 0`: it specialises to `Pf J = 1`
  have hPfX : cubAI_Pf X ≠ 0 := by
    intro h0
    have h1 := congrArg (cubAI_dt_spec (cubAI_dt_J (2 * m + 2))) h0
    rw [cubAI_Pf_map, cubAI_dt_gen_map (cubAI_dt_J_isAlt _), map_zero] at h1
    exact one_ne_zero ((cubAI_dt_Pf_J (m + 1)).symm.trans h1)
  have hPfY : cubAI_Pf Y ≠ 0 := by
    rw [← cubAI_Pf_map]
    exact (map_ne_zero_iff _ hinj).mpr hPfX
  -- the Pfaffian adjugate
  let C : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) K :=
    Matrix.of fun j u ↦ cubAI_thetaList 2 ![u, j] (cubAI_expOmega Y) univ
  have hYC : Y * C = cubAI_Pf Y • (1 : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) K) := by
    ext a u
    simp only [Matrix.mul_apply, C, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [cubAI_pfAdj_mul Y hY a u]
    split_ifs <;> simp
  let G := (cubAI_Pf Y)⁻¹ • C
  have hYG : Y * G = 1 := by
    simp only [G, Matrix.mul_smul, hYC, smul_smul, inv_mul_cancel₀ hPfY, one_smul]
  have hGY : G * Y = 1 := mul_eq_one_comm.mp hYG
  have hG : cubAI_IsAlt G := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [G, C, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        cubAI_dt_thetaList_two]
      rw [cubAI_theta_theta, mul_neg]
    · simp only [G, C, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        cubAI_dt_thetaList_two, cubAI_dt_theta_self, mul_zero]
  -- the Jacobi identity for the first `2m` indices
  let I : Fin (2 * m) → Fin (2 * m + 2) := fun i ↦ Fin.castAdd 2 i
  let G' := G.submatrix I I
  have hjac : Y (Fin.natAdd (2 * m) 0) (Fin.natAdd (2 * m) 1) =
      cubAI_Pf Y * (-1) ^ m * cubAI_Pf G' := by
    rw [← cubAI_thetaList_castAdd Y]
    exact cubAI_thetaList_jacobi Y G hY hGY m I
  -- the block factorisation
  have hblock : Y.det * G'.det = Y (Fin.natAdd (2 * m) 0) (Fin.natAdd (2 * m) 1) ^ 2 := by
    have h1 := cubAI_dt_det_block (Y.submatrix finSumFinEquiv finSumFinEquiv)
      (G.submatrix finSumFinEquiv finSumFinEquiv)
      (by rw [Matrix.submatrix_mul_equiv, hYG, Matrix.submatrix_one_equiv])
    rw [Matrix.det_submatrix_equiv_self] at h1
    have h2 : (G.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ = G' := by
      ext i j
      simp [Matrix.toBlocks₁₁, G', I]
    rw [h2] at h1
    rw [h1, Matrix.det_fin_two]
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply,
      finSumFinEquiv_apply_right, hY.2, hY.1 (Fin.natAdd (2 * m) 0) (Fin.natAdd (2 * m) 1)]
    ring
  have hG' : cubAI_IsAlt G' := ⟨fun i j ↦ hG.1 _ _, fun i ↦ hG.2 _⟩
  have hdetG' : G'.det = cubAI_Pf G' ^ 2 := cubAI_dt_of_gen ih G' hG'
  have hab : Y (Fin.natAdd (2 * m) 0) (Fin.natAdd (2 * m) 1) ≠ 0 := by
    have hlt : (Fin.natAdd (2 * m) 0 : Fin (2 * m + 2)) < Fin.natAdd (2 * m) 1 := by
      simp [Fin.lt_def]
    simp only [Y, X, Matrix.map_apply, cubAI_dt_gen, Matrix.of_apply, hlt, ↓reduceIte]
    exact (map_ne_zero_iff _ hinj).mpr (MvPolynomial.X_ne_zero _)
  have hPfG' : cubAI_Pf G' ≠ 0 := fun h ↦ hab (by rw [hjac, h, mul_zero])
  have hsq : ((-1 : K) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  have key : (Y.det - cubAI_Pf Y ^ 2) * cubAI_Pf G' ^ 2 = 0 := by
    rw [hdetG', hjac] at hblock
    linear_combination hblock + (cubAI_Pf Y ^ 2 * cubAI_Pf G' ^ 2) * hsq
  have hdetY : Y.det = cubAI_Pf Y ^ 2 := by
    rcases mul_eq_zero.mp key with h | h
    · exact sub_eq_zero.mp h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hPfG'
  apply hinj
  rw [map_pow, cubAI_Pf_map, RingHom.map_det, RingHom.mapMatrix_apply]
  exact hdetY

/-- `det X = (Pf X)²` for the generic skew-symmetric matrix on `Fin n`, by strong induction
on `n`. -/
theorem cubAI_dt_gen_fin (n : ℕ) :
    (cubAI_dt_gen (Fin n)).det = cubAI_Pf (cubAI_dt_gen (Fin n)) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with hn | hn
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [Matrix.det_isEmpty, cubAI_Pf_eq_pfOn, Finset.univ_eq_empty, cubAI_pfOn_empty,
          one_pow]
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 2 := by
          obtain ⟨k, hk⟩ := hn
          exact ⟨k - 1, by omega⟩
        exact cubAI_dt_gen_even m (ih (2 * m) (by omega))
    · exact cubAI_dt_gen_odd (Fin n) (by simpa using hn)

/-- The Pfaffian is invariant under reindexing along an order isomorphism. -/
theorem cubAI_dt_Pf_submatrix_iso {W : Type*} [Fintype W] [LinearOrder W] (A : Matrix V V R)
    (e : W ≃o V) : cubAI_Pf (A.submatrix e e) = cubAI_Pf A := by
  rw [cubAI_Pf_submatrix_strictMono A e e.strictMono,
    Finset.image_univ_of_surjective e.surjective, ← cubAI_Pf_eq_pfOn]

/-- **`det A = (Pf A)²`** (Lemma `mod:lem-pf-det`, tex l.1968-1970): for a skew-symmetric matrix
with zero diagonal over any commutative ring. -/
theorem cubAI_det_eq_Pf_sq (A : Matrix V V R) (hA : cubAI_IsAlt A) :
    A.det = cubAI_Pf A ^ 2 := by
  let e : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
  have h := cubAI_dt_of_gen (cubAI_dt_gen_fin (Fintype.card V)) (A.submatrix e e)
    ⟨fun i j ↦ hA.1 _ _, fun i ↦ hA.2 _⟩
  rw [cubAI_dt_Pf_submatrix_iso] at h
  rw [← h]
  exact (Matrix.det_submatrix_equiv_self e.toEquiv A).symm

/-- **Congruence formula** `Pf(Sᵀ A S) = det S · Pf A` (tex l.1986-1988) for a skew-symmetric
matrix `A` with zero diagonal and any square matrix `S`, over any commutative ring. -/
theorem cubAI_Pf_congr (A S : Matrix V V R) (hA : cubAI_IsAlt A) :
    cubAI_Pf (S.transpose * A * S) = S.det * cubAI_Pf A := by
  let P := MvPolynomial (V × V) ℤ
  let Q := MvPolynomial (V × V) P
  let X : Matrix V V Q := (cubAI_dt_gen V).map MvPolynomial.C
  let Y : Matrix V V Q := Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  let T := Y.transpose * X * Y
  have hXt : X.transpose = -X := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [X, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply,
      (cubAI_dt_gen_isAlt V).1 i j, map_neg]
  have hX : cubAI_IsAlt X := cubAI_dt_isAlt_of_transpose hXt
  have hT : cubAI_IsAlt T := by
    apply cubAI_dt_isAlt_of_transpose
    simp only [T, Matrix.transpose_mul, Matrix.transpose_transpose, hXt, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
  have hsq : cubAI_Pf T ^ 2 = (Y.det * cubAI_Pf X) ^ 2 := by
    rw [← cubAI_det_eq_Pf_sq T hT, mul_pow, ← cubAI_det_eq_Pf_sq X hX]
    simp only [T, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hgen : cubAI_Pf T = Y.det * cubAI_Pf X := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · let ψ : Q →+* P := MvPolynomial.eval₂Hom (RingHom.id P) fun p ↦ if p.1 = p.2 then 1 else 0
      have hXψ : X.map ψ = cubAI_dt_gen V := by
        refine Matrix.ext fun i j ↦ ?_
        exact MvPolynomial.eval₂Hom_C _ _ _
      have hYψ : Y.map ψ = 1 := by
        refine Matrix.ext fun i j ↦ ?_
        rw [Matrix.one_apply]
        exact MvPolynomial.eval₂Hom_X' _ _ _
      have hTψ : T.map ψ = cubAI_dt_gen V := by
        simp only [T, Matrix.map_mul, Matrix.transpose_map, hXψ, hYψ, Matrix.transpose_one,
          Matrix.one_mul, Matrix.mul_one]
      have h1 := congrArg ψ h
      rw [cubAI_Pf_map, map_neg, map_mul, cubAI_Pf_map, RingHom.map_det, RingHom.mapMatrix_apply,
        hTψ, hXψ, hYψ, Matrix.det_one, one_mul] at h1
      have h2 : cubAI_Pf (cubAI_dt_gen V) + cubAI_Pf (cubAI_dt_gen V) = 0 := by
        linear_combination h1
      have h0 : cubAI_Pf (cubAI_dt_gen V) = 0 := by simpa using h2
      have hX0 : cubAI_Pf X = 0 := by rw [← cubAI_Pf_map, h0, map_zero]
      rw [h, hX0]
      ring
  let φ : Q →+* R := MvPolynomial.eval₂Hom (cubAI_dt_spec A) fun p ↦ S p.1 p.2
  have hXφ : X.map φ = A := by
    have : X.map φ = (cubAI_dt_gen V).map (φ.comp MvPolynomial.C) := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [X, Matrix.map_apply, RingHom.coe_comp, Function.comp_apply]
    rw [this, MvPolynomial.eval₂Hom_comp_C, cubAI_dt_gen_map hA]
  have hYφ : Y.map φ = S := by
    refine Matrix.ext fun i j ↦ ?_
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hTφ : T.map φ = S.transpose * A * S := by
    simp only [T, Matrix.map_mul, Matrix.transpose_map, hXφ, hYφ]
  have h1 := congrArg φ hgen
  rwa [cubAI_Pf_map, map_mul, RingHom.map_det, cubAI_Pf_map, RingHom.mapMatrix_apply, hTφ, hXφ,
    hYφ] at h1

end Ising3D
