module

public import AbelianVarieties.ThetaHeight.ReductionStatements
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Round
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ThetaHeightTheory.Fresh

open Matrix

def cm {R : Type*} {g : ℕ} (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => R) (Fin.cases (motive := fun _ => R) a u j)
      (fun i' => Fin.cases (motive := fun _ => R) (v i') (B i') j) i

section Block

variable {R : Type*} {g : ℕ}

@[simp] theorem cm_zero_zero (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    cm a u v B 0 0 = a := by simp [cm]

@[simp] theorem cm_zero_succ (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (j : Fin g) :
    cm a u v B 0 j.succ = u j := by simp [cm]

@[simp] theorem cm_succ_zero (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i : Fin g) :
    cm a u v B i.succ 0 = v i := by simp [cm]

@[simp] theorem cm_succ_succ (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i j : Fin g) :
    cm a u v B i.succ j.succ = B i j := by simp [cm]

theorem ext_cm {A B : Matrix (Fin (g + 1)) (Fin (g + 1)) R} (h00 : A 0 0 = B 0 0)
    (h0s : ∀ j : Fin g, A 0 j.succ = B 0 j.succ) (hs0 : ∀ i : Fin g, A i.succ 0 = B i.succ 0)
    (hss : ∀ i j : Fin g, A i.succ j.succ = B i.succ j.succ) : A = B := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact h00
  · exact h0s j
  · exact hs0 i
  · exact hss i j

@[simp] theorem cm_submatrix_succ (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (cm a u v B).submatrix Fin.succ Fin.succ = B := by
  ext i j; simp

theorem cm_transpose (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (cm a u v B)ᵀ = cm a v u Bᵀ := by
  apply ext_cm <;> intros <;> simp

theorem cm_map {S : Type*} (f : R → S) (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (cm a u v B).map f = cm (f a) (fun j => f (u j)) (fun i => f (v i)) (B.map f) := by
  apply ext_cm <;> intros <;> simp

theorem cm_mul [CommRing R] (a a' : R) (u v u' v' : Fin g → R) (B B' : Matrix (Fin g) (Fin g) R) :
    cm a u v B * cm a' u' v' B' =
      cm (a * a' + u ⬝ᵥ v') (a • u' + u ᵥ* B') (a' • v + B *ᵥ v') (vecMulVec v u' + B * B') := by
  apply ext_cm <;> intros <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, vecMul, mulVec, vecMulVec_apply]; try ring)

theorem det_cm [CommRing R] (a : R) (u : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (cm a u 0 B).det = a * B.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove_zero]

theorem cm_one [CommRing R] : (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) R) = cm 1 0 0 1 := by
  apply ext_cm
  · simp
  · intro j; simp [one_apply, (Fin.succ_ne_zero j).symm]
  · intro i; simp [one_apply, Fin.succ_ne_zero i]
  · intro i j; simp [one_apply]

theorem diagonal_cons [CommRing R] (y : R) (d : Fin g → R) :
    diagonal (Fin.cons y d : Fin (g + 1) → R) = cm y 0 0 (diagonal d) := by
  apply ext_cm
  · simp
  · intro j; simp [(Fin.succ_ne_zero j).symm]
  · intro i; simp [Fin.succ_ne_zero i]
  · intro i j; simp [diagonal_apply]

end Block

theorem castDet {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) U
  simpa [RingHom.mapMatrix_apply] using h.symm

theorem map_mul_int {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) :
    (U * W).map ((↑) : ℤ → ℝ) = U.map ((↑) : ℤ → ℝ) * W.map ((↑) : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

theorem congr_mul {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    congr (U * W) Y = congr W (congr U Y) := by
  simp only [congr, map_mul_int, transpose_mul, Matrix.mul_assoc]

theorem posDef_tmul {n : ℕ} {P Y : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) (hY : Y.PosDef) :
    (Pᵀ * Y * P).PosDef := by
  have hinj : Function.Injective P.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hP)
  simpa [conjTranspose_eq_transpose_of_trivial] using hY.conjTranspose_mul_mul_same hinj

theorem congr_posDef {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef) : (congr U Y).PosDef := by
  have hdet : IsUnit (U.map ((↑) : ℤ → ℝ)).det := by
    rw [castDet]; simpa using hU.map (Int.castRingHom ℝ)
  exact posDef_tmul hdet hY

def qf {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℤ) : ℝ :=
  (fun i => (x i : ℝ)) ⬝ᵥ Y *ᵥ (fun i => (x i : ℝ))

theorem congr_diag {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    congr U Y i i = qf Y (fun k => U k i) := by
  simp only [congr, qf, Matrix.mul_apply, transpose_apply, map_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem coercive {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : Fin n → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : Fin n → ℝ => x ⬝ᵥ Y *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x 0]⟩
  · obtain ⟨x0, hx0, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
    have hx0n : ‖x0‖ = 1 := by simpa using hx0
    have hx0ne : x0 ≠ 0 := fun h => by simp [h] at hx0n
    have hpos : 0 < x0 ⬝ᵥ Y *ᵥ x0 := by simpa using hY.dotProduct_mulVec_pos hx0ne
    refine ⟨_, hpos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    have h1 := isMinOn_iff.mp hmin _ hu
    have key : (‖x‖⁻¹ • x) ⬝ᵥ Y *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
      simp [Matrix.mulVec_smul, smul_eq_mul]; ring
    simp only [key] at h1
    calc (x0 ⬝ᵥ Y *ᵥ x0) * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x ⬝ᵥ Y *ᵥ x := by field_simp

theorem jac_exists_min {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧
      ∀ U' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U'.det → congr U Y 0 0 ≤ congr U' Y 0 0 := by
  obtain ⟨m, hm, hmY⟩ := coercive Y hY
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = congr 1 Y 0 0 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ⌈1 + B / m⌉ := ⟨_, rfl⟩
  let s : Set (Fin (n + 1) → ℤ) :=
    {x | (∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧ (fun k => U k 0) = x) ∧ qf Y x ≤ B}
  have hfin : s.Finite := by
    refine (Fintype.piFinset fun _ => Finset.Icc (-K) K).finite_toSet.subset ?_
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 : m * ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B := le_trans (hmY _) hx.2
    have h2 : |(x i : ℝ)| ≤ ‖(fun k => (x k : ℝ))‖ := by
      have := norm_le_pi_norm (fun k => (x k : ℝ)) i
      simpa [Real.norm_eq_abs] using this
    have h3 : ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B / m := by
      rw [le_div_iff₀ hm]; linarith
    have h4 : |(x i : ℝ)| ≤ 1 + B / m := by
      nlinarith [abs_nonneg (x i : ℝ), norm_nonneg (fun k => (x k : ℝ))]
    have h5 : |(x i : ℝ)| ≤ (K : ℝ) := by rw [hK]; exact h4.trans (Int.le_ceil _)
    have h6 : |x i| ≤ K := by exact_mod_cast h5
    exact abs_le.mp h6
  have hne : s.Nonempty :=
    ⟨fun k => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) k 0, ⟨1, by simp, rfl⟩,
      by rw [hB, congr_diag]⟩
  obtain ⟨a, ⟨⟨U, hU, rfl⟩, haB⟩, hmina⟩ := Set.exists_min_image s (qf Y) hfin hne
  refine ⟨U, hU, fun U' hU' => ?_⟩
  rw [congr_diag, congr_diag]
  by_cases h : qf Y (fun k => U' k 0) ≤ B
  · exact hmina _ ⟨⟨U', hU', rfl⟩, h⟩
  · linarith [not_le.mp h]

def JacobiAt (g : ℕ) : Prop :=
  ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∃ (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, N i i = 1) ∧ (∀ i j, j < i → N i j = 0) ∧
        (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧
        (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧ congr U Y = Nᵀ * diagonal d * N

theorem jacobiAt_zero : JacobiAt 0 := by
  intro Y _
  refine ⟨1, by simp, 1, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, ?_⟩
  ext i; exact i.elim0

theorem first_diag {g : ℕ} (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ) (hN1 : ∀ i, N i i = 1)
    (hN2 : ∀ i j, j < i → N i j = 0) (j : Fin g) (hj : (j : ℕ) = 0) :
    (Nᵀ * diagonal d * N) j j = d j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [mul_diagonal, hN1]
  · intro k _ hk
    have hlt : j < k := by
      rw [Fin.lt_def, hj]
      exact Nat.pos_of_ne_zero fun h => hk (Fin.ext (h.trans hj.symm))
    simp [mul_diagonal, hN2 k j hlt]
  · simp

theorem jacobiAt_succ (g : ℕ) (ih : JacobiAt g) : JacobiAt (g + 1) := by
  intro Y hY
  obtain ⟨U0, hU0, hmin⟩ := jac_exists_min Y hY
  obtain ⟨Y1, hY1def⟩ : ∃ Y1, Y1 = congr U0 Y := ⟨_, rfl⟩
  have hY1 : Y1.PosDef := by rw [hY1def]; exact congr_posDef U0 hU0 hY
  obtain ⟨y, hy_def⟩ : ∃ y, y = Y1 0 0 := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r : Fin g → ℝ, r = fun j => Y1 0 j.succ := ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T, T = Y1.submatrix Fin.succ Fin.succ := ⟨_, rfl⟩
  have hy : 0 < y := by rw [hy_def]; exact hY1.diag_pos
  have hsym : ∀ i j, Y1 j i = Y1 i j := fun i j => by simpa using hY1.isHermitian.apply i j
  have hY1cm : Y1 = cm y r r T := by
    apply ext_cm
    · simp [hy_def]
    · intro j; simp [hr_def]
    · intro i; simp [hr_def, hsym 0 i.succ]
    · intro i j; simp [hT_def]
  obtain ⟨S, hS_def⟩ : ∃ S : Matrix (Fin g) (Fin g) ℝ, S = T - vecMulVec (y⁻¹ • r) r := ⟨_, rfl⟩
  have hcan : y • (y⁻¹ • r) = r := smul_inv_smul₀ hy.ne' r
  have hBlock : (cm 1 (-(y⁻¹ • r)) 0 1)ᵀ * Y1 * cm 1 (-(y⁻¹ • r)) 0 1 = cm y 0 0 S := by
    rw [hY1cm, cm_transpose, cm_mul, cm_mul]
    have hz : y • -(y⁻¹ • r) + r = 0 := by rw [smul_neg, hcan, neg_add_cancel]
    congr 1
    · simp
    · simp [smul_neg, hcan]
    · simp [smul_neg, hcan]
    · rw [hS_def]
      simp only [transpose_one, one_mulVec, smul_neg, hcan,
        neg_add_cancel, Matrix.mul_one, Matrix.one_mul]
      ext i j; simp [vecMulVec_apply]; ring
  have hBpd : (cm y 0 0 S).PosDef := by
    rw [← hBlock]
    refine posDef_tmul ?_ hY1
    rw [det_cm, det_one, mul_one]; exact isUnit_one
  have hS : S.PosDef := by simpa using hBpd.submatrix (Fin.succ_injective g)
  obtain ⟨V, hV, N', d', hN'1, hN'2, hN'3, hd'1, hd'2, hSV⟩ := ih S hS
  obtain ⟨Vr, hVr⟩ : ∃ Vr, Vr = V.map ((↑) : ℤ → ℝ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = r ᵥ* Vr := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin g → ℤ, t = fun j => round (-(y⁻¹ * w j)) := ⟨_, rfl⟩
  obtain ⟨tr, htr⟩ : ∃ tr : Fin g → ℝ, tr = fun j => (t j : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, harderNarasimhan_def⟩ : ∃ n : Fin g → ℝ, n = tr + y⁻¹ • w := ⟨_, rfl⟩
  have hn : ∀ j, |n j| ≤ 1 / 2 := by
    intro j
    have h := abs_sub_round (-(y⁻¹ * w j))
    have he : n j = -(-(y⁻¹ * w j) - (round (-(y⁻¹ * w j)) : ℝ)) := by
      simp [harderNarasimhan_def, htr, ht]
    rw [he, abs_neg]; exact h
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, W = cm 1 t 0 V := ⟨_, rfl⟩
  have hInducedRep_det : IsUnit W.det := by rw [hW, det_cm, one_mul]; exact hV
  have hUdet : IsUnit (U0 * W).det := by rw [det_mul]; exact hU0.mul hInducedRep_det
  have hWr : W.map ((↑) : ℤ → ℝ) = cm 1 tr 0 Vr := by
    rw [hW, hVr, htr]
    apply ext_cm <;> intros <;> simp
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, N = cm 1 n 0 N' := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin (g + 1) → ℝ, d = Fin.cons y d' := ⟨_, rfl⟩
  have hQ : N'ᵀ * diagonal d' * N' = Vrᵀ * T * Vr - vecMulVec (y⁻¹ • w) w := by
    rw [← hSV, congr, ← hVr, hS_def, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul,
      mulVec_transpose, hw]
    congr 2
    ext j; simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  have hRHS : Nᵀ * diagonal d * N = cm y (y • n) (y • n) (vecMulVec (y • n) n + N'ᵀ * diagonal d' * N') := by
    rw [hN, hd, diagonal_cons, cm_transpose, cm_mul, cm_mul]
    congr 1
    · simp
    · simp
    · simp
    · ext i j; simp [vecMulVec_apply]
  have hEq : congr (U0 * W) Y = Nᵀ * diagonal d * N := by
    rw [congr_mul, ← hY1def, hRHS]
    change (W.map ((↑) : ℤ → ℝ))ᵀ * Y1 * W.map ((↑) : ℤ → ℝ) = _
    rw [hWr, hY1cm, cm_transpose, cm_mul, cm_mul, hQ]
    have hnw : y • n = y • tr + w := by rw [harderNarasimhan_def, smul_add, smul_inv_smul₀ hy.ne']
    congr 1
    · simp
    · rw [hnw, hw]; simp
    · rw [hnw, hw]; simp [mulVec_transpose]
    · rw [Matrix.add_mul, vecMulVec_mul, mulVec_transpose, ← hw]
      ext i j
      simp [vecMulVec_apply, harderNarasimhan_def]
      field_simp
      ring
  refine ⟨U0 * W, hUdet, N, d, ?_, ?_, ?_, ?_, ?_, hEq⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hN]
    · simp [hN, hN'1]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (Fin.not_lt_zero _)
    · simp [hN]
    · simp only [hN, cm_succ_succ]; exact hN'2 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · simp only [hN, cm_zero_succ]; exact hn j
    · exact absurd hij (Fin.not_lt_zero _)
    · simp only [hN, cm_succ_succ]; exact hN'3 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [hd] using hy
    · simpa [hd] using hd'1 i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · simp at hij
    · have hj : (j : ℕ) = 0 := by simp [Fin.val_succ] at hij; omega
      have hle : congr U0 Y 0 0 ≤ congr (U0 * W) Y j.succ j.succ := by
        have h := hmin ((U0 * W).submatrix id (Equiv.swap 0 j.succ)) (by
          rw [det_permute']; exact IsUnit.mul (by simp) hUdet)
        rw [congr_diag, congr_diag] at h
        rw [congr_diag, congr_diag]
        simpa [Matrix.submatrix_apply, Equiv.swap_apply_left] using h
      rw [← hY1def, ← hy_def, hEq, hRHS, cm_succ_succ, Matrix.add_apply, vecMulVec_apply,
        first_diag N' d' hN'1 hN'2 j hj] at hle
      have hnj := hn j
      have hsq : n j * n j ≤ 1 / 4 := by
        have := abs_mul_abs_self (n j)
        nlinarith [abs_nonneg (n j)]
      have hd'j := hd'1 j
      simp only [hd, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at hle ⊢
      nlinarith [mul_le_mul_of_nonneg_left hsq hy.le]
    · simp [Fin.val_succ] at hij
    · simp only [hd, Fin.cons_succ]
      exact hd'2 i j (by simpa [Fin.val_succ] using hij)

theorem jacobi_holds : Jacobi := by
  intro g
  induction g with
  | zero => exact jacobiAt_zero
  | succ g ih => exact jacobiAt_succ g ih

end ThetaHeightTheory.Fresh
