import PCurvature.Hull.Steps.Linear
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace PCurvatureTheory.Hull.Infinity.Compare
open Matrix Module
open Fintype (card)
open scoped Matrix.Norms.Elementwise
variable {l m n k : Type} [Fintype l] [Fintype m] [Fintype n] [Fintype k] {r d : ℝ}

theorem norm_mul_le_of {a : Matrix l m ℂ} {b : Matrix m n ℂ} (p : 0 ≤ r) (h : ∀ i j k, ‖a i j‖ * ‖b j k‖ ≤ r) : ‖a * b‖ ≤ card m * r :=
  (norm_le_iff (by positivity)).2 fun i k => (norm_sum_le_of_le _ fun j _ => (norm_mul_le ..).trans (h i j k)).trans (by simp)

theorem norm_mul_le_card (a : Matrix l m ℂ) (b : Matrix m n ℂ) : ‖a * b‖ ≤ card m * (‖a‖ * ‖b‖) :=
  norm_mul_le_of (by positivity) fun _ _ _ => by gcongr <;> exact norm_entry_le_entrywise_sup_norm _

theorem norm_mulVec_le (a : Matrix l m ℂ) {x : m → ℂ} (h : ‖x‖ ≤ 1) : ‖a *ᵥ x‖ ≤ card m * ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le_of_le _ fun j _ =>
    norm_mul_le_of_le (norm_entry_le_entrywise_sup_norm a) ((norm_le_pi_norm x j).trans h)).trans (by simp)

def keep (R : Type) [Semiring R] [DecidableEq n] (S : Finset n) : Matrix n n R := diagonal fun j => if j ∈ S then 1 else 0

omit [Fintype n] in
@[simp] theorem map_keep {R R' : Type} [Semiring R] [Semiring R'] [DecidableEq n] (f : R →+* R') (S : Finset n) : (keep R S).map f = keep R' S := by
  simp [keep]

@[simp] theorem rank_keep {R : Type} [Field R] [DecidableEq n] (S : Finset n) : (keep R S).rank = S.card := by
  classical simp [keep, rank_diagonal]

theorem exists_cut [DecidableEq n] (a : Matrix m n ℂ) (p : 0 ≤ r) : ∃ (c : Matrix n m ℂ) (v v' : Matrix n n ℂ) (S : Finset n),
    ‖v‖ ≤ 1 ∧ ‖v'‖ ≤ 1 ∧ v' * v = 1 ∧ c * a = v * keep ℂ S * v' ∧ (0 < r → ‖c‖ ≤ card n * r⁻¹) ∧ ‖a * c‖ ≤ card n * 1 ∧ ‖a - a * c * a‖ ≤ card n * r := by
  obtain ⟨v, x, u, e⟩ : ∃ (v : Matrix n n ℂ) (x : n → ℝ), v ∈ unitaryGroup n ℂ ∧ (a * v)ᴴ * (a * v) = diagonal fun j => (x j : ℂ) :=
    have h := isHermitian_conjTranspose_mul_self a
    ⟨_, h.eigenvalues, h.eigenvectorUnitary.2, by simpa [Matrix.mul_assoc] using! h.conjStarAlgAut_star_eigenvectorUnitary⟩
  have one : vᴴ * v = 1 := u.1
  have top := entry_norm_bound_of_unitary u
  obtain ⟨b, rfl⟩ : ∃ b : Matrix m n ℂ, b * vᴴ = a := ⟨a * v, by rw [Matrix.mul_assoc, show v * vᴴ = 1 from u.2, Matrix.mul_one]⟩
  rw [Matrix.mul_assoc b, one, Matrix.mul_one] at e
  have sq (i j) : ‖b i j‖ ^ 2 ≤ x j := by
    have h : ∑ i, ((‖b i j‖ : ℂ)) ^ 2 = x j := by simpa [mul_apply, Complex.conj_mul'] using congr($e j j)
    exact (Finset.single_le_sum (f := fun i => ‖b i j‖ ^ 2) (by simp) (Finset.mem_univ i)).trans_eq (mod_cast h)
  let g j : ℂ := if r ^ 2 < x j then (x j : ℂ)⁻¹ else 0
  have pos {j} (h : r ^ 2 < x j) : 0 < x j := (sq_nonneg r).trans_lt h
  refine ⟨v * (diagonal g * bᴴ), v, vᴴ, Finset.univ.filter (r ^ 2 < x ·), (norm_le_iff zero_le_one).2 top, (norm_le_iff zero_le_one).2 (by simp [top]), one, ?_,
    fun q => norm_mul_le_of (by positivity) fun i j k => ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc v, Matrix.mul_assoc v, ← Matrix.mul_assoc _ b, Matrix.mul_assoc _ _ b, e, diagonal_mul_diagonal, keep]
    congr 3; ext j; by_cases h : r ^ 2 < x j
    · simp [g, h, (pos h).ne']
    · simp [g, h]
  · grw [top, diagonal_mul]; by_cases h : r ^ 2 < x j
    · simp [g, h, abs_of_pos (pos h)]; have := pos h; field_simp; nlinarith [sq k j, sq_nonneg (r - ‖b k j‖)]
    · simp [g, h, p]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, one, Matrix.one_mul]
    refine norm_mul_le_of zero_le_one fun i j k => ?_
    by_cases h : r ^ 2 < x j
    · simp [g, h, abs_of_pos (pos h)]; have := pos h; field_simp; nlinarith [sq k j, sq i j, sq_nonneg (‖b i j‖ - ‖b k j‖)]
    · simp [g, h]
  · rw [Matrix.mul_assoc b, ← Matrix.mul_assoc vᴴ, one, Matrix.one_mul, ← Matrix.mul_assoc _ b, Matrix.mul_assoc b, Matrix.mul_assoc _ _ b, e,
      diagonal_mul_diagonal, ← Matrix.sub_mul]
    refine norm_mul_le_of p fun i j k => ?_
    by_cases h : r ^ 2 < x j
    · simp [g, h, (pos h).ne', p]
    · simp [g, h]; grw [top, mul_one]; exact le_of_sq_le_sq ((sq i j).trans (not_lt.1 h)) p

theorem rank_rest {a : Matrix m n ℂ} {c : Matrix n m ℂ} (h : c * a * (c * a) = c * a) : (a - a * c * a).rank + (c * a).rank ≤ a.rank := by
  have k := (c.mulVecLin.domRestrict (LinearMap.range a.mulVecLin)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, ← mulVecLin_mul, ← Submodule.finrank_map_subtype_eq, add_comm] at k
  refine (Nat.add_le_add_right (Submodule.finrank_mono ?_) _).trans k.le
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨(a - a * c * a) *ᵥ x, x - (c * a) *ᵥ x, by simp [sub_mulVec, mulVec_sub, Matrix.mul_assoc]⟩, ?_, rfl⟩
  simp only [Matrix.mul_assoc] at h
  simp [Matrix.mul_sub, Matrix.mul_assoc, h]

variable {F : Type} [Field F] {φ : F →+* ℂ} {Z : Submodule F (m → F)} {A : Matrix m n ℂ} {T : Matrix l n ℂ} {H : Matrix m m ℂ}

theorem exists_of_near (z : Steps.extend φ Z = LinearMap.range H.mulVecLin) (h : Near φ (A.mulVec '' {x | ‖x‖ ≤ 1 ∧ ‖T *ᵥ x‖ ≤ 1}) Z r d) (pos : 0 ≤ r)
    (p : Matrix m m ℂ) (q : Matrix n k ℂ) : ∃ b : Matrix m k ℂ, ‖b‖ ≤ (‖q‖ + ‖T * q‖ + 1) * r ∧ ((p * (A * q - b)).rank : ℝ) ≤ (p * H).rank + d := by
  obtain ⟨E, dim, h⟩ := h
  set M := ‖q‖ + ‖T * q‖ + 1 with eq
  have big : 0 < M := by positivity
  have col {n : Type} [Fintype n] (a : Matrix n k ℂ) (j) (l : ‖a‖ ≤ M) : ‖(M : ℂ)⁻¹ • a.col j‖ ≤ 1 := by
    simpa [norm_smul, abs_of_pos big, inv_mul_le_one₀ big, pi_norm_le_iff_of_nonneg big.le] using fun i => (norm_entry_le_entrywise_sup_norm a).trans l
  choose y mem le using fun j => h _ ⟨_, ⟨col q j (by linarith [norm_nonneg (T * q)]), by
    rw [mulVec_smul]; exact col (T * q) j (by linarith [norm_nonneg q])⟩, rfl⟩
  refine ⟨A * q - .of fun i j => M * y j i, (norm_le_iff (by positivity)).2 fun i j => ?_, ?_⟩
  · refine le_trans (le_of_eq (congrArg _ ?_)) (norm_mul_le_of_le (Complex.norm_of_nonneg big.le).le ((norm_le_pi_norm _ i).trans (le j)))
    simp [mulVec_smul, mul_sub, big.ne']; rfl
  · grw [← dim, ← Submodule.finrank_map_le p.mulVecLin E, sub_sub_cancel]; norm_cast
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank ..)
    rw [mulVecLin_mul, mulVecLin_mul, LinearMap.range_comp, LinearMap.range_comp, ← Submodule.map_sup, ← z, range_mulVecLin]
    exact Submodule.map_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => Submodule.smul_mem _ (M : ℂ) (mem j)))

theorem near_of_eq (z : Steps.extend φ Z = LinearMap.range H.mulVecLin) {Y B b : Matrix m n ℂ} {C c : Matrix m l ℂ} (eq : A = H * Y + B + C * T)
    (small : card n * ‖b‖ + card l * ‖c‖ ≤ r) (thin : ((B - b).rank : ℝ) + (C - c).rank ≤ d) : Near φ (A.mulVec '' {x | ‖x‖ ≤ 1 ∧ ‖T *ᵥ x‖ ≤ 1}) Z r d := by
  refine ⟨LinearMap.range (B - b).mulVecLin ⊔ LinearMap.range (C - c).mulVecLin, le_trans (mod_cast Submodule.finrank_add_le_finrank_add_finrank ..) thin, ?_⟩
  rintro _ ⟨x, ⟨h, k⟩, rfl⟩
  refine ⟨_, Submodule.add_mem_sup (z.ge ⟨Y *ᵥ x, rfl⟩) (Submodule.add_mem_sup ⟨x, rfl⟩ ⟨T *ᵥ x, rfl⟩),
    le_trans (le_of_eq (congrArg _ ?_)) ((norm_add_le_of_le (norm_mulVec_le b h) (norm_mulVec_le c k)).trans small)⟩
  simp only [eq, mulVecLin_apply, add_mulVec, sub_mulVec, ← mulVec_mulVec]; abel

end PCurvatureTheory.Hull.Infinity.Compare
