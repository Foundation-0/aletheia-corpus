import ExactKreiss.InfiniteShift
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 6: Finite-Dimensional Joined Shift and Lower Bound

Formalizes Section 6 of the manuscript:
- For any `0 < b < 1`, any `K' ≥ 1` with `HasKreissBound (weightedShift b) K'`, and any `N ≥ 1`,
  constructs the explicit nilpotent operator `T = ρ • W` on `EuclideanSpace ℂ (Fin N)` (`T ^ N = 0`)
  satisfying `HasKreissBound T K'` and
  `‖T ^ (N - 1)‖ ≥ Real.exp (-5 * K') * ((N : ℝ) / 4) ^ b`.
- Specializes to `K > 1`, `b = bVal K`, `K' = K` using `weightedShift_hasKreissBound`.
-/

noncomputable section

open scoped Real ComplexConjugate
open Real Complex

namespace ExactKreiss

section ReversalAndAdjoint

/-- Reversal unitary on `EuclideanSpace ℂ (Fin N)`: `(revU N x) i = x (N - 1 - i)`. -/
def revU (N : ℕ) : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
  { toFun := fun x => WithLp.toLp 2 (fun i : Fin N => x.ofLp ⟨N - 1 - i.val, by omega⟩)
    invFun := fun x => WithLp.toLp 2 (fun i : Fin N => x.ofLp ⟨N - 1 - i.val, by omega⟩)
    left_inv := fun x => by
      ext i; exact congrArg x.ofLp (Fin.ext (by dsimp; omega))
    right_inv := fun x => by
      ext i; exact congrArg x.ofLp (Fin.ext (by dsimp; omega))
    map_add' := fun x y => by ext i; rfl
    map_smul' := fun c x => by ext i; rfl
    norm_map' := fun x => by
      change ‖WithLp.toLp 2 (fun i : Fin N => x.ofLp ⟨N - 1 - i.val, by omega⟩)‖ = ‖x‖
      have hsq : ‖WithLp.toLp 2 (fun i : Fin N => x.ofLp ⟨N - 1 - i.val, by omega⟩)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_bij (fun i _ => (⟨N - 1 - i.val, by omega⟩ : Fin N))
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => by
            have hval := congrArg Fin.val h; dsimp at hval
            exact Fin.ext (by omega))
          (fun j _ => ⟨⟨N - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ => rfl)
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin N => x.ofLp ⟨N - 1 - i.val, by omega⟩)),
        norm_nonneg x] }

theorem revU_apply (N : ℕ) (x : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (revU N x).ofLp i = x.ofLp ⟨N - 1 - i.val, by omega⟩ := rfl

theorem revU_symm_apply (N : ℕ) (x : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    ((revU N).symm x).ofLp i = x.ofLp ⟨N - 1 - i.val, by omega⟩ := rfl

/-- Coordinate formula for the Hilbert adjoint of `finiteShift N a` (backward shift with weights `a`). -/
theorem finiteShift_adjoint_apply (N : ℕ) (a : Fin (N - 1) → ℝ)
    (y : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (ContinuousLinearMap.adjoint (finiteShift N a) y).ofLp i =
      if hi : i.val < N - 1 then
        (a ⟨i.val, hi⟩ : ℂ) * y.ofLp ⟨i.val + 1, by omega⟩
      else 0 := by
  let B : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v =>
          WithLp.toLp 2 (fun k : Fin N =>
            if hk : k.val < N - 1 then
              (a ⟨k.val, hk⟩ : ℂ) * v.ofLp ⟨k.val + 1, by omega⟩
            else 0)
        map_add' := fun u v => by
          ext k; simp only [PiLp.add_apply]; split_ifs <;> ring
        map_smul' := fun c u => by
          ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hadj : ContinuousLinearMap.adjoint (finiteShift N a) = B := by
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff B (finiteShift N a)).mpr
    intro v x
    rw [PiLp.inner_apply, PiLp.inner_apply]
    -- Both sides equal `∑ j : Fin (N - 1), a j * star (v (j + 1)) * x j`
    have hlhs : ∑ k : Fin N, inner ℂ ((B v).ofLp k) (x.ofLp k) =
        ∑ j : Fin (N - 1), (a j : ℂ) * starRingEnd ℂ (v.ofLp ⟨j.val + 1, by omega⟩) *
          x.ofLp ⟨j.val, by omega⟩ := by
      cases N with
      | zero => simp
      | succ N' =>
        rw [Fin.sum_univ_castSucc]
        have hlast : inner ℂ ((B v).ofLp (Fin.last N')) (x.ofLp (Fin.last N')) = 0 := by
          have : (B v).ofLp (Fin.last N') = 0 := by simp [B]
          rw [this, inner_zero_left]
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hB_j : (B v).ofLp j.castSucc =
            (a j : ℂ) * v.ofLp ⟨j.val + 1, by omega⟩ := by
          change (if hj : j.val < N' + 1 - 1 then (a ⟨j.val, hj⟩ : ℂ) * v.ofLp ⟨j.val + 1, by omega⟩ else 0) = _
          simp only [show j.val < N' + 1 - 1 by omega, ↓reduceDIte]
          rfl
        rw [hB_j, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
        have hj_cast : (⟨j.val, by omega⟩ : Fin (N' + 1)) = j.castSucc := Fin.ext rfl
        rw [hj_cast]
        ring
    have hrhs : ∑ k : Fin N, inner ℂ (v.ofLp k) ((finiteShift N a x).ofLp k) =
        ∑ j : Fin (N - 1), (a j : ℂ) * starRingEnd ℂ (v.ofLp ⟨j.val + 1, by omega⟩) *
          x.ofLp ⟨j.val, by omega⟩ := by
      cases N with
      | zero => simp
      | succ N' =>
        rw [Fin.sum_univ_succ]
        have h0 : inner ℂ (v.ofLp 0) ((finiteShift (N' + 1) a x).ofLp 0) = 0 := by
          have : (finiteShift (N' + 1) a x).ofLp 0 = 0 := finiteShift_apply_zero (N' + 1) a x (Nat.succ_pos N')
          rw [this, inner_zero_right]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsucc : (finiteShift (N' + 1) a x).ofLp j.succ =
            (a ⟨j.val, by omega⟩ : ℂ) * x.ofLp ⟨j.val, by omega⟩ :=
          finiteShift_apply_succ (N' + 1) a x j.val j.succ.isLt
        rw [hsucc, RCLike.inner_apply]
        have hj_eq : (⟨j.val, by omega⟩ : Fin (N' + 1 - 1)) = j := Fin.ext rfl
        have hj_succ : (⟨j.val + 1, by omega⟩ : Fin (N' + 1)) = j.succ := Fin.ext rfl
        rw [hj_eq, hj_succ]
        ring
    rw [hlhs, hrhs]
  rw [hadj]
  rfl

/-- Conjugating `adjoint (finiteShift N a)` by `revU N` yields `finiteShift N (reversed a)`. -/
theorem revU_conj_adjoint_finiteShift (N : ℕ) (a : Fin (N - 1) → ℝ) :
    (revU N).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.adjoint (finiteShift N a)).comp
        (revU N).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      finiteShift N (fun j => a ⟨N - 2 - j.val, by omega⟩) := by
  apply ContinuousLinearMap.ext; intro x
  ext i
  change (revU N (ContinuousLinearMap.adjoint (finiteShift N a) ((revU N).symm x))).ofLp i = _
  rw [revU_apply, finiteShift_adjoint_apply]
  by_cases hi0 : 0 < i.val
  · have hlt : N - 1 - i.val < N - 1 := by omega
    simp only [hlt, ↓reduceDIte]
    rw [revU_symm_apply]
    have hi_eq : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    conv_rhs => rw [hi_eq, finiteShift_apply_succ]
    congr 1
    · exact congrArg (fun k => (a k : ℂ)) (Fin.ext (by dsimp; omega))
    · exact congrArg x.ofLp (Fin.ext (by dsimp; omega))
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hnot : ¬ (N - 1 - i.val < N - 1) := by omega
    simp only [hnot, ↓reduceDIte]
    rw [hi_eq, finiteShift_apply_zero]

end ReversalAndAdjoint

section JoinedShiftConstruction

/-- Left-modified shift weights: `wShift b j` for `j < N / 4`, else `1`. -/
def aLeft (b : ℝ) (N : ℕ) (j : Fin (N - 1)) : ℝ :=
  if j.val < N / 4 then wShift b j.val else 1

/-- Right-modified shift weights: `wShift b (N - 2 - j)` for `N - 1 - j ≤ N / 4`, else `1`. -/
def aRight (b : ℝ) (N : ℕ) (j : Fin (N - 1)) : ℝ :=
  if N - 1 - j.val ≤ N / 4 then wShift b (N - 2 - j.val) else 1

/-- Joined shift weights `aJoined b N` on `Fin (N - 1)`. -/
def aJoined (b : ℝ) (N : ℕ) (j : Fin (N - 1)) : ℝ :=
  if j.val < N / 4 then wShift b j.val
  else if N - 1 - j.val ≤ N / 4 then wShift b (N - 2 - j.val)
  else 1

theorem aRight_eq_rev_aLeft (b : ℝ) (N : ℕ) (j : Fin (N - 1)) :
    aRight b N j = aLeft b N ⟨N - 2 - j.val, by omega⟩ := by
  unfold aRight aLeft
  have hiff : (N - 1 - j.val ≤ N / 4) ↔ (N - 2 - j.val < N / 4) := by omega
  by_cases h : N - 1 - j.val ≤ N / 4
  · simp [h, hiff.mp h]
  · have h' : ¬ (N - 2 - j.val < N / 4) := fun h' => h (hiff.mpr h')
    simp [h, h']

theorem aLeft_nonneg {b : ℝ} (N : ℕ) (j : Fin (N - 1)) : 0 ≤ aLeft b N j := by
  unfold aLeft; split_ifs
  · exact wShift_nonneg b j.val
  · exact zero_le_one

theorem aLeft_le_wShift {b : ℝ} (hb0 : 0 ≤ b) (N : ℕ) (j : Fin (N - 1)) :
    aLeft b N j ≤ wShift b j.val := by
  unfold aLeft; split_ifs
  · exact le_rfl
  · exact one_le_wShift hb0 j.val

theorem aJoined_ge_one {b : ℝ} (hb0 : 0 ≤ b) (N : ℕ) (j : Fin (N - 1)) :
    1 ≤ aJoined b N j := by
  unfold aJoined; split_ifs
  · exact one_le_wShift hb0 _
  · exact one_le_wShift hb0 _
  · exact le_rfl

theorem aJoined_sq_le_two {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (N : ℕ) (j : Fin (N - 1)) :
    aJoined b N j ^ 2 ≤ 2 := by
  unfold aJoined; split_ifs
  · rw [wShift_sq hb0]
    have h1 : b / ((j.val : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  · rw [wShift_sq hb0]
    have h1 : b / (((N - 2 - j.val : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  · norm_num

/-- Ramp angle `φ_j = π * min (1/2) (max 0 ((j + 1) / N - 1/4))` for `j : Fin N`. -/
noncomputable def rampAngle (N : ℕ) (i : Fin N) : ℝ :=
  π * min (1 / 2 : ℝ) (max (0 : ℝ) (((i.val : ℝ) + 1) / (N : ℝ) - 1 / 4))

theorem rampAngle_eq_zero_of_lt {N : ℕ} (hN : 0 < N) {i : Fin N} (hi : i.val < N / 4) :
    rampAngle N i = 0 := by
  unfold rampAngle
  have h1 : ((i.val : ℝ) + 1) / (N : ℝ) - 1 / 4 ≤ 0 := by
    have hnat : i.val + 1 ≤ N / 4 := hi
    have h4 : 4 * (i.val + 1) ≤ N := by omega
    have h4r : (4 : ℝ) * ((i.val : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast h4
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [sub_nonpos, div_le_iff₀ hN_pos]
    linarith
  rw [max_eq_left h1, min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero]

theorem rampAngle_eq_pi_div_two_of_ge {N : ℕ} (hN : 0 < N) {i : Fin N} (hi : N - 1 - i.val ≤ N / 4) :
    rampAngle N i = π / 2 := by
  unfold rampAngle
  have h1 : (1 / 2 : ℝ) ≤ ((i.val : ℝ) + 1) / (N : ℝ) - 1 / 4 := by
    have h4 : 3 * N ≤ 4 * (i.val + 1) := by omega
    have h4r : (3 : ℝ) * (N : ℝ) ≤ (4 : ℝ) * ((i.val : ℝ) + 1) := by exact_mod_cast h4
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [le_sub_iff_add_le, le_div_iff₀ hN_pos]
    linarith
  rw [max_eq_right (by linarith), min_eq_left h1]
  ring

theorem rampAngle_step_le {N : ℕ} (hN : 0 < N) (j : Fin (N - 1)) :
    0 ≤ rampAngle N ⟨j.val + 1, by omega⟩ - rampAngle N ⟨j.val, by omega⟩ ∧
    rampAngle N ⟨j.val + 1, by omega⟩ - rampAngle N ⟨j.val, by omega⟩ ≤ π / (N : ℝ) := by
  unfold rampAngle
  set x : ℝ := ((j.val : ℝ) + 1) / (N : ℝ) - 1 / 4
  set y : ℝ := (((j.val + 1 : ℕ) : ℝ) + 1) / (N : ℝ) - 1 / 4
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiff : y - x = 1 / (N : ℝ) := by
    dsimp [x, y]; push_cast; field_simp [hN_pos.ne']; ring
  have hxy : x ≤ y := by linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
  have hclamp_mono : min (1 / 2 : ℝ) (max 0 x) ≤ min (1 / 2 : ℝ) (max 0 y) :=
    min_le_min_left _ (max_le_max_left _ hxy)
  have hclamp_lip : min (1 / 2 : ℝ) (max 0 y) - min (1 / 2 : ℝ) (max 0 x) ≤ y - x := by
    rcases le_total (1 / 2 : ℝ) (max 0 x) with hx1 | hx1
    · rw [min_eq_left hx1, min_eq_left (hx1.trans (max_le_max_left 0 hxy))]; linarith
    · rw [min_eq_right hx1]
      rcases le_total (0 : ℝ) x with hx0 | hx0
      · rw [max_eq_right hx0, max_eq_right (hx0.trans hxy)]
        have h1 : min (1 / 2 : ℝ) y ≤ y := min_le_right _ _
        linarith
      · rw [max_eq_left hx0]
        rcases le_total (0 : ℝ) y with hy0 | hy0
        · have h1 : min (1 / 2 : ℝ) (max 0 y) ≤ y := by
            rw [max_eq_right hy0]; exact min_le_right _ _
          linarith
        · rw [max_eq_left hy0, min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith
  constructor
  · rw [← mul_sub]; exact mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hclamp_mono)
  · calc
      π * min (1 / 2) (max 0 y) - π * min (1 / 2) (max 0 x)
          = π * (min (1 / 2) (max 0 y) - min (1 / 2) (max 0 x)) := by ring
      _ ≤ π * (y - x) := mul_le_mul_of_nonneg_left hclamp_lip Real.pi_pos.le
      _ = π / (N : ℝ) := by rw [hdiff]; ring

/-- Diagonal operator on `EuclideanSpace ℂ (Fin N)` with real entries `d : Fin N → ℝ`. -/
def diagOp (N : ℕ) (d : Fin N → ℝ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin N => (d i : ℂ) * x.ofLp i)
      map_add' := fun x y => by ext i; simp only [PiLp.add_apply]; ring
      map_smul' := fun c x => by ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

theorem diagOp_apply (N : ℕ) (d : Fin N → ℝ) (x : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (diagOp N d x).ofLp i = (d i : ℂ) * x.ofLp i := rfl

/-- Hilbert space partition of unity: `E₁ = diag(cos φ_i)`, `E₂ = diag(sin φ_i)`. -/
noncomputable def partE1 (N : ℕ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  diagOp N (fun i => Real.cos (rampAngle N i))

noncomputable def partE2 (N : ℕ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  diagOp N (fun i => Real.sin (rampAngle N i))

theorem partE_norm_sq_sum (N : ℕ) (x : EuclideanSpace ℂ (Fin N)) :
    ‖partE1 N x‖ ^ 2 + ‖partE2 N x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖(Real.cos (rampAngle N i) : ℂ) * x.ofLp i‖ ^ 2 +
      ‖(Real.sin (rampAngle N i) : ℂ) * x.ofLp i‖ ^ 2 = ‖x.ofLp i‖ ^ 2
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← add_mul,
    Real.cos_sq_add_sin_sq, one_mul]

/-- Localization identities `W * E₁ = W₁ * E₁` and `W * E₂ = W₂ * E₂`. -/
theorem joined_mul_partE1 (b : ℝ) {N : ℕ} (hN : 0 < N) :
    finiteShift N (aJoined b N) * partE1 N = finiteShift N (aLeft b N) * partE1 N := by
  apply ContinuousLinearMap.ext; intro x
  ext i
  change (finiteShift N (aJoined b N) (partE1 N x)).ofLp i =
      (finiteShift N (aLeft b N) (partE1 N x)).ofLp i
  by_cases hi0 : 0 < i.val
  · have hi_eq : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, finiteShift_apply_succ, finiteShift_apply_succ]
    change (aJoined b N ⟨i.val - 1, by omega⟩ : ℂ) * ((Real.cos (rampAngle N ⟨i.val - 1, by omega⟩) : ℂ) * _) =
        (aLeft b N ⟨i.val - 1, by omega⟩ : ℂ) * ((Real.cos (rampAngle N ⟨i.val - 1, by omega⟩) : ℂ) * _)
    set j : Fin (N - 1) := ⟨i.val - 1, by omega⟩
    unfold aJoined aLeft
    split_ifs with h1 h2
    · rfl
    · have hφ : rampAngle N ⟨j.val, by omega⟩ = π / 2 :=
        rampAngle_eq_pi_div_two_of_ge hN h2
      rw [hφ, Real.cos_pi_div_two, Complex.ofReal_zero, zero_mul, mul_zero, mul_zero]
    · rfl
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, finiteShift_apply_zero, finiteShift_apply_zero]

theorem joined_mul_partE2 (b : ℝ) {N : ℕ} (hN : 0 < N) :
    finiteShift N (aJoined b N) * partE2 N = finiteShift N (aRight b N) * partE2 N := by
  apply ContinuousLinearMap.ext; intro x
  ext i
  change (finiteShift N (aJoined b N) (partE2 N x)).ofLp i =
      (finiteShift N (aRight b N) (partE2 N x)).ofLp i
  by_cases hi0 : 0 < i.val
  · have hi_eq : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, finiteShift_apply_succ, finiteShift_apply_succ]
    change (aJoined b N ⟨i.val - 1, by omega⟩ : ℂ) * ((Real.sin (rampAngle N ⟨i.val - 1, by omega⟩) : ℂ) * _) =
        (aRight b N ⟨i.val - 1, by omega⟩ : ℂ) * ((Real.sin (rampAngle N ⟨i.val - 1, by omega⟩) : ℂ) * _)
    set j : Fin (N - 1) := ⟨i.val - 1, by omega⟩
    unfold aJoined aRight
    split_ifs with h1 h2
    · have hφ : rampAngle N ⟨j.val, by omega⟩ = 0 :=
        rampAngle_eq_zero_of_lt hN h1
      rw [hφ, Real.sin_zero, Complex.ofReal_zero, zero_mul, mul_zero, mul_zero]
    · have hφ : rampAngle N ⟨j.val, by omega⟩ = 0 :=
        rampAngle_eq_zero_of_lt hN h1
      rw [hφ, Real.sin_zero, Complex.ofReal_zero, zero_mul, mul_zero, mul_zero]
    · rfl
    · rfl
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, finiteShift_apply_zero, finiteShift_apply_zero]

/-- Elementary trigonometric chord bound: `(cos a - cos b)^2 + (sin a - sin b)^2 ≤ (b - a)^2`. -/
private theorem cos_sin_diff_sq_le (α β : ℝ) :
    (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 ≤ (β - α) ^ 2 := by
  have hid : (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 =
      4 * Real.sin ((β - α) / 2) ^ 2 := by
    have hcos : Real.cos (β - α) = Real.cos β * Real.cos α + Real.sin β * Real.sin α :=
      Real.cos_sub β α
    have hhalf : 1 - Real.cos (β - α) = 2 * Real.sin ((β - α) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul ((β - α) / 2)
      rw [show 2 * ((β - α) / 2) = β - α by ring] at h2
      have hcs := Real.cos_sq_add_sin_sq ((β - α) / 2)
      linarith
    have h1 := Real.cos_sq_add_sin_sq α
    have h2 := Real.cos_sq_add_sin_sq β
    nlinarith
  rw [hid]
  have hsin : |Real.sin ((β - α) / 2)| ≤ |(β - α) / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin ((β - α) / 2) ^ 2 ≤ ((β - α) / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs ((β - α) / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

/-- **Equation (12) — Commutator bound:**
`‖(W E₁ - E₁ W) x‖^2 + ‖(W E₂ - E₂ W) x‖^2 ≤ (5 / N)^2 * ‖x‖^2`. -/
theorem commutator_sq_sum_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℂ (Fin N)) :
    let W := finiteShift N (aJoined b N)
    ‖(W * partE1 N - partE1 N * W) x‖ ^ 2 + ‖(W * partE2 N - partE2 N * W) x‖ ^ 2 ≤
      (5 / (N : ℝ)) ^ 2 * ‖x‖ ^ 2 := by
  intro W
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  cases N with
  | zero => exact (Nat.lt_irrefl 0 hN).elim
  | succ N' =>
    rw [Fin.sum_univ_succ]
    have h0 : ‖((W * partE1 (N' + 1) - partE1 (N' + 1) * W) x).ofLp 0‖ ^ 2 +
        ‖((W * partE2 (N' + 1) - partE2 (N' + 1) * W) x).ofLp 0‖ ^ 2 = 0 := by
      have hW0 : ∀ v : EuclideanSpace ℂ (Fin (N' + 1)), (W v).ofLp 0 = 0 := fun v =>
        finiteShift_apply_zero (N' + 1) (aJoined b (N' + 1)) v (Nat.succ_pos N')
      have h1 : ((W * partE1 (N' + 1) - partE1 (N' + 1) * W) x).ofLp 0 = 0 := by
        change (W (partE1 (N' + 1) x)).ofLp 0 - (partE1 (N' + 1) (W x)).ofLp 0 = 0
        rw [hW0, partE1, diagOp_apply, hW0, mul_zero, sub_zero]
      have h2 : ((W * partE2 (N' + 1) - partE2 (N' + 1) * W) x).ofLp 0 = 0 := by
        change (W (partE2 (N' + 1) x)).ofLp 0 - (partE2 (N' + 1) (W x)).ofLp 0 = 0
        rw [hW0, partE2, diagOp_apply, hW0, mul_zero, sub_zero]
      rw [h1, h2, norm_zero, zero_pow two_ne_zero, add_zero]
    rw [h0, zero_add]
    rw [Fin.sum_univ_castSucc]
    have hlast_nn : 0 ≤ (5 / ((N' + 1 : ℕ) : ℝ)) ^ 2 * ‖x.ofLp (Fin.last N')‖ ^ 2 := by positivity
    suffices hbody :
        ∑ j : Fin N',
          (‖((W * partE1 (N' + 1) - partE1 (N' + 1) * W) x).ofLp j.succ‖ ^ 2 +
            ‖((W * partE2 (N' + 1) - partE2 (N' + 1) * W) x).ofLp j.succ‖ ^ 2) ≤
        ∑ j : Fin N', (5 / ((N' + 1 : ℕ) : ℝ)) ^ 2 * ‖x.ofLp j.castSucc‖ ^ 2 by
      linarith
    refine Finset.sum_le_sum fun j _ => ?_
    have hE1 : ((W * partE1 (N' + 1) - partE1 (N' + 1) * W) x).ofLp j.succ =
        ((aJoined b (N' + 1) j * (Real.cos (rampAngle (N' + 1) j.castSucc) -
          Real.cos (rampAngle (N' + 1) j.succ)) : ℝ) : ℂ) * x.ofLp j.castSucc := by
      change (W (partE1 (N' + 1) x)).ofLp j.succ - (partE1 (N' + 1) (W x)).ofLp j.succ = _
      have h1 : (W (partE1 (N' + 1) x)).ofLp j.succ =
          (aJoined b (N' + 1) j : ℂ) * ((Real.cos (rampAngle (N' + 1) j.castSucc) : ℂ) * x.ofLp j.castSucc) := by
        have hsucc : (⟨j.val + 1, j.succ.isLt⟩ : Fin (N' + 1)) = j.succ := Fin.ext rfl
        have hcast : (⟨j.val, by omega⟩ : Fin (N' + 1)) = j.castSucc := Fin.ext rfl
        have hstep := finiteShift_apply_succ (N' + 1) (aJoined b (N' + 1)) (partE1 (N' + 1) x) j.val j.succ.isLt
        rw [hsucc, hcast] at hstep
        exact hstep
      have h2 : (partE1 (N' + 1) (W x)).ofLp j.succ =
          (Real.cos (rampAngle (N' + 1) j.succ) : ℂ) * ((aJoined b (N' + 1) j : ℂ) * x.ofLp j.castSucc) := by
        rw [partE1, diagOp_apply]; congr 1
      rw [h1, h2]
      push_cast; ring
    have hE2 : ((W * partE2 (N' + 1) - partE2 (N' + 1) * W) x).ofLp j.succ =
        ((aJoined b (N' + 1) j * (Real.sin (rampAngle (N' + 1) j.castSucc) -
          Real.sin (rampAngle (N' + 1) j.succ)) : ℝ) : ℂ) * x.ofLp j.castSucc := by
      change (W (partE2 (N' + 1) x)).ofLp j.succ - (partE2 (N' + 1) (W x)).ofLp j.succ = _
      have h1 : (W (partE2 (N' + 1) x)).ofLp j.succ =
          (aJoined b (N' + 1) j : ℂ) * ((Real.sin (rampAngle (N' + 1) j.castSucc) : ℂ) * x.ofLp j.castSucc) := by
        have hsucc : (⟨j.val + 1, j.succ.isLt⟩ : Fin (N' + 1)) = j.succ := Fin.ext rfl
        have hcast : (⟨j.val, by omega⟩ : Fin (N' + 1)) = j.castSucc := Fin.ext rfl
        have hstep := finiteShift_apply_succ (N' + 1) (aJoined b (N' + 1)) (partE2 (N' + 1) x) j.val j.succ.isLt
        rw [hsucc, hcast] at hstep
        exact hstep
      have h2 : (partE2 (N' + 1) (W x)).ofLp j.succ =
          (Real.sin (rampAngle (N' + 1) j.succ) : ℂ) * ((aJoined b (N' + 1) j : ℂ) * x.ofLp j.castSucc) := by
        rw [partE2, diagOp_apply]; congr 1
      rw [h1, h2]
      push_cast; ring
    rw [hE1, hE2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      mul_pow, mul_pow, ← add_mul, ← mul_add]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have ha2 : aJoined b (N' + 1) j ^ 2 ≤ 2 := aJoined_sq_le_two hb0 hb1 (N' + 1) j
    have htrig := cos_sin_diff_sq_le (rampAngle (N' + 1) j.castSucc) (rampAngle (N' + 1) j.succ)
    obtain ⟨hstep_nn, hstep_le⟩ := rampAngle_step_le (Nat.succ_pos N') j
    have hstep_sq : (rampAngle (N' + 1) j.succ - rampAngle (N' + 1) j.castSucc) ^ 2 ≤
        (π / ((N' + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hstep_nn hstep_le 2
    have h2pi2 : 2 * π ^ 2 ≤ 25 := by
      have hpi : π < 3.15 := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    calc
      aJoined b (N' + 1) j ^ 2 *
          ((Real.cos (rampAngle (N' + 1) j.castSucc) - Real.cos (rampAngle (N' + 1) j.succ)) ^ 2 +
            (Real.sin (rampAngle (N' + 1) j.castSucc) - Real.sin (rampAngle (N' + 1) j.succ)) ^ 2)
          ≤ 2 * (π / ((N' + 1 : ℕ) : ℝ)) ^ 2 :=
            mul_le_mul ha2 (htrig.trans hstep_sq) (by positivity) (by norm_num)
      _ = (2 * π ^ 2) / ((N' + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ 25 / ((N' + 1 : ℕ) : ℝ) ^ 2 := by gcongr
      _ = (5 / ((N' + 1 : ℕ) : ℝ)) ^ 2 := by ring

/-- Minkowski inequality in `ℝ²` for nonnegative numbers. -/
private theorem sqrt_sum_sq_add_le {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    Real.sqrt ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  have hcs : a₁ * b₁ + a₂ * b₂ ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
    have hsq : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (a₁ ^ 2 + a₂ ^ 2)) (Real.sqrt_nonneg (b₁ ^ 2 + b₂ ^ 2))]
  have hsq : (Real.sqrt ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2)) ^ 2 ≤
      (Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have h1 := Real.sq_sqrt (show 0 ≤ a₁ ^ 2 + a₂ ^ 2 by positivity)
    have h2 := Real.sq_sqrt (show 0 ≤ b₁ ^ 2 + b₂ ^ 2 by positivity)
    nlinarith
  nlinarith [Real.sqrt_nonneg ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2),
    Real.sqrt_nonneg (a₁ ^ 2 + a₂ ^ 2), Real.sqrt_nonneg (b₁ ^ 2 + b₂ ^ 2)]

/-- Weighted-AM/GM telescoping product bound:
`∏_{j < m} (1 + b / (j + 1)) ≥ (m + 1) ^ b` for `0 < b < 1`. -/
private theorem prod_one_add_div_ge_rpow {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (m : ℕ) :
    ((m : ℝ) + 1) ^ b ≤ ∏ j ∈ Finset.range m, (1 + b / ((j : ℝ) + 1)) := by
  have hstep : ∀ j : ℕ, (((j : ℝ) + 2) / ((j : ℝ) + 1)) ^ b ≤ 1 + b / ((j : ℝ) + 1) := by
    intro j
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hgm := Real.geom_mean_le_arith_mean2_weighted hb0.le (by linarith : 0 ≤ 1 - b)
      (show 0 ≤ ((j : ℝ) + 2) / ((j : ℝ) + 1) by positivity) zero_le_one (by ring : b + (1 - b) = 1)
    rw [Real.one_rpow, mul_one] at hgm
    have hrhs : b * (((j : ℝ) + 2) / ((j : ℝ) + 1)) + (1 - b) * 1 = 1 + b / ((j : ℝ) + 1) := by
      field_simp [hj1.ne']; ring
    linarith
  have htelescope : (∏ j ∈ Finset.range m, (((j : ℝ) + 2) / ((j : ℝ) + 1))) = (m : ℝ) + 1 := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]; ring
  have hprod_rpow : (∏ j ∈ Finset.range m, (((j : ℝ) + 2) / ((j : ℝ) + 1))) ^ b =
      ∏ j ∈ Finset.range m, (((j : ℝ) + 2) / ((j : ℝ) + 1)) ^ b := by
    have hind : ∀ F : Finset ℕ,
        (∏ j ∈ F, (((j : ℝ) + 2) / ((j : ℝ) + 1))) ^ b =
          ∏ j ∈ F, (((j : ℝ) + 2) / ((j : ℝ) + 1)) ^ b := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp [Real.one_rpow]
      | insert k F hk ih =>
        rw [Finset.prod_insert hk, Finset.prod_insert hk,
          Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ => by positivity), ih]
    exact hind (Finset.range m)
  calc
    ((m : ℝ) + 1) ^ b = (∏ j ∈ Finset.range m, (((j : ℝ) + 2) / ((j : ℝ) + 1))) ^ b := by
        rw [htelescope]
    _ = ∏ j ∈ Finset.range m, (((j : ℝ) + 2) / ((j : ℝ) + 1)) ^ b := hprod_rpow
    _ ≤ ∏ j ∈ Finset.range m, (1 + b / ((j : ℝ) + 1)) := by
        gcongr with j _
        exact hstep j

/-- Helper: any nilpotent operator `T ^ N = 0` has `z • 1 - T` invertible for all `z ≠ 0`. -/
private theorem isUnit_sub_of_nilpotent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {N : ℕ} (hTN : T ^ N = 0) {z : ℂ} (hz0 : z ≠ 0) :
    IsUnit (z • (1 : E →L[ℂ] E) - T) := by
  let R : E →L[ℂ] E := ∑ m ∈ Finset.range N, (z ^ (m + 1))⁻¹ • T ^ m
  have hRapp : ∀ v, R v = ∑ m ∈ Finset.range N, (z ^ (m + 1))⁻¹ • (T ^ m) v := by
    intro v
    have hind : ∀ F : Finset ℕ, (∑ m ∈ F, (z ^ (m + 1))⁻¹ • T ^ m) v =
        ∑ m ∈ F, (z ^ (m + 1))⁻¹ • (T ^ m) v := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | insert k F hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        change ((z ^ (k + 1))⁻¹ • T ^ k) v + (∑ m ∈ F, (z ^ (m + 1))⁻¹ • T ^ m) v = _
        rw [ih]; rfl
    exact hind (Finset.range N)
  have hmul1 : (z • (1 : E →L[ℂ] E) - T) * R = 1 := by
    apply ContinuousLinearMap.ext; intro x
    change z • (R x) - T (R x) = x
    rw [hRapp x, Finset.smul_sum, map_sum]
    have h1 : ∑ m ∈ Finset.range N, z • ((z ^ (m + 1))⁻¹ • (T ^ m) x) =
        ∑ m ∈ Finset.range N, (z ^ m)⁻¹ • (T ^ m) x := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_smul, pow_succ, mul_inv, mul_comm (z ^ m)⁻¹, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
    have h2 : ∑ m ∈ Finset.range N, T ((z ^ (m + 1))⁻¹ • (T ^ m) x) =
        ∑ m ∈ Finset.range N, (z ^ (m + 1))⁻¹ • (T ^ (m + 1)) x := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [T.map_smul, pow_succ' T m]; rfl
    rw [h1, h2]
    cases N with
    | zero =>
      have h10 : (1 : E →L[ℂ] E) = 0 := by simpa using hTN
      have hx0 : x = 0 := by simpa using congrArg (fun S : E →L[ℂ] E => S x) h10
      simp [hx0]
    | succ N' =>
      rw [Finset.sum_range_succ' (f := fun m => (z ^ m)⁻¹ • (T ^ m) x), pow_zero, inv_one, one_smul,
        pow_zero]
      change (∑ k ∈ Finset.range N', (z ^ (k + 1))⁻¹ • (T ^ (k + 1)) x) + x -
        ∑ m ∈ Finset.range (N' + 1), (z ^ (m + 1))⁻¹ • (T ^ (m + 1)) x = x
      rw [Finset.sum_range_succ (f := fun m => (z ^ (m + 1))⁻¹ • (T ^ (m + 1)) x)]
      have hTNx : (T ^ (N' + 1)) x = 0 := congrArg (fun S : E →L[ℂ] E => S x) hTN
      rw [hTNx, smul_zero, add_zero]
      abel
  have hmul2 : R * (z • (1 : E →L[ℂ] E) - T) = 1 := by
    apply ContinuousLinearMap.ext; intro x
    change R (z • x - T x) = x
    rw [hRapp]
    have hterm : ∀ m : ℕ, (z ^ (m + 1))⁻¹ • (T ^ m) (z • x - T x) =
        (z ^ m)⁻¹ • (T ^ m) x - (z ^ (m + 1))⁻¹ • (T ^ (m + 1)) x := by
      intro m
      rw [map_sub, map_smul, smul_sub, smul_smul]
      have hcoeff : (z ^ (m + 1))⁻¹ * z = (z ^ m)⁻¹ := by
        rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
      rw [hcoeff, pow_succ T m]
      rfl
    simp_rw [hterm, Finset.sum_sub_distrib]
    cases N with
    | zero =>
      have h10 : (1 : E →L[ℂ] E) = 0 := by simpa using hTN
      have hx0 : x = 0 := by simpa using congrArg (fun S : E →L[ℂ] E => S x) h10
      simp [hx0]
    | succ N' =>
      rw [Finset.sum_range_succ' (f := fun m => (z ^ m)⁻¹ • (T ^ m) x), pow_zero, inv_one, one_smul,
        pow_zero]
      change (∑ k ∈ Finset.range N', (z ^ (k + 1))⁻¹ • (T ^ (k + 1)) x) + x -
        ∑ m ∈ Finset.range (N' + 1), (z ^ (m + 1))⁻¹ • (T ^ (m + 1)) x = x
      rw [Finset.sum_range_succ (f := fun m => (z ^ (m + 1))⁻¹ • (T ^ (m + 1)) x)]
      have hTNx : (T ^ (N' + 1)) x = 0 := congrArg (fun S : E →L[ℂ] E => S x) hTN
      rw [hTNx, smul_zero, add_zero]
      abel
  exact isUnit_iff_exists.mpr ⟨R, hmul1, hmul2⟩

/-- **Section 6 General Lower-Bound Construction (parameterized by any `K'` bounding `weightedShift b`):**
Needed both for the main lower bound (`K' = K`) and for Corollary 4 (proving the exact Kreiss
constant of `weightedShift b` cannot be `< K`). -/
theorem exists_nilpotent_lower_bound_of_shift {b K' : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hK' : 1 ≤ K') (hS : HasKreissBound (weightedShift b) K') {N : ℕ} (hN : 1 ≤ N) :
    ∃ T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N),
      T ^ N = 0 ∧
      HasKreissBound T K' ∧
      Real.exp (-5 * K') * ((N : ℝ) / 4) ^ b ≤ ‖T ^ (N - 1)‖ := by
  have hK'_pos : 0 < K' := by linarith
  have hN_pos : 0 < N := hN
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  set W := finiteShift N (aJoined b N)
  set W₁ := finiteShift N (aLeft b N)
  set W₂ := finiteShift N (aRight b N)
  set ρ : ℝ := (1 + 5 * K' / (N : ℝ))⁻¹
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt1 : ρ < 1 := by
    dsimp [ρ]
    rw [inv_lt_one_iff₀]
    right
    have : 0 < 5 * K' / (N : ℝ) := by positivity
    linarith
  have hρ_mul : ρ * (1 + 5 * K' / (N : ℝ)) = 1 :=
    inv_mul_cancel₀ (by positivity)
  set T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) := (ρ : ℂ) • W
  have hT_pow : ∀ k : ℕ, T ^ k = ((ρ : ℂ) ^ k) • W ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      apply ContinuousLinearMap.ext; intro x
      rw [pow_succ, pow_succ, pow_succ]
      change (T ^ k) ((ρ : ℂ) • W x) = ((ρ : ℂ) ^ k * (ρ : ℂ)) • (W ^ k) (W x)
      rw [ih]
      change ((ρ : ℂ) ^ k) • (W ^ k) ((ρ : ℂ) • W x) = _
      rw [map_smul, smul_smul]
  refine ⟨T, ?_, ?_, ?_⟩
  · -- Part 1: Nilpotency `T ^ N = 0`
    rw [hT_pow N, finiteShift_nilpotent]; apply ContinuousLinearMap.ext; intro x; simp
  · -- Part 2: `HasKreissBound T K'`
    have hW₁ : HasKreissBound W₁ K' :=
      finiteShift_hasKreissBound hb0.le hb1.le hS (aLeft b N)
        (aLeft_nonneg N) (aLeft_le_wShift hb0.le N)
    have hW₂_eq : W₂ = (revU N).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.adjoint W₁).comp
          (revU N).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
      symm
      exact (revU_conj_adjoint_finiteShift N (aLeft b N)).trans
        (by dsimp [W₂]; congr 1; funext j; exact (aRight_eq_rev_aLeft b N j).symm)
    have hW₂ : HasKreissBound W₂ K' := by
      rw [hW₂_eq]
      exact hW₁.adjoint.conj_unitary (revU N)
    have hTN : T ^ N = 0 := by
      rw [hT_pow N, finiteShift_nilpotent]; apply ContinuousLinearMap.ext; intro x; simp
    intro z hz
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hu : IsUnit (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - T) :=
      isUnit_sub_of_nilpotent hTN hz0
    refine ⟨hu, ?_⟩
    -- Lower bound `‖(z • 1 - ρ • W_k) y‖ ≥ ((‖z‖ - ρ) / K') * ‖y‖`
    have hWk_lower : ∀ (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)),
        HasKreissBound A K' → ∀ y : EuclideanSpace ℂ (Fin N),
          ((‖z‖ - ρ) / K') * ‖y‖ ≤ ‖z • y - (ρ : ℂ) • A y‖ := by
      intro A hA y
      set w : ℂ := z / (ρ : ℂ)
      have hw_norm : ‖w‖ = ‖z‖ / ρ := by
        dsimp [w]; rw [norm_div, Complex.norm_of_nonneg hρ_pos.le]
      have hw_gt1 : 1 < ‖w‖ := by
        rw [hw_norm, one_lt_div hρ_pos]; linarith
      obtain ⟨huA, hboundA⟩ := hA w hw_gt1
      have hinvA : ‖Ring.inverse (w • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - A)‖ ≤
          K' / (‖w‖ - 1) := by
        rw [le_div_iff₀' (sub_pos.mpr hw_gt1)]; exact hboundA
      have hy_eq : y = Ring.inverse (w • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - A)
          (w • y - A y) := by
        have hm := Ring.inverse_mul_cancel _ huA
        exact (congrArg (fun S : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) => S y) hm).symm
      have hy_le : ‖y‖ ≤ (K' / (‖w‖ - 1)) * ‖w • y - A y‖ := by
        calc
          ‖y‖ = ‖Ring.inverse (w • 1 - A) (w • y - A y)‖ := by conv_lhs => rw [hy_eq]
          _ ≤ ‖Ring.inverse (w • 1 - A)‖ * ‖w • y - A y‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K' / (‖w‖ - 1)) * ‖w • y - A y‖ := mul_le_mul_of_nonneg_right hinvA (norm_nonneg _)
      have hscale : z • y - (ρ : ℂ) • A y = (ρ : ℂ) • (w • y - A y) := by
        have hw_def : w = z / (ρ : ℂ) := rfl
        rw [smul_sub, smul_smul, hw_def, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')]
      rw [hscale, norm_smul, Complex.norm_of_nonneg hρ_pos.le]
      have hdiff : ‖w‖ - 1 = (‖z‖ - ρ) / ρ := by
        rw [hw_norm]; field_simp [hρ_pos.ne']
      rw [hdiff] at hy_le
      have hcoeff : K' / ((‖z‖ - ρ) / ρ) = K' * ρ / (‖z‖ - ρ) := by
        field_simp [hρ_pos.ne', show ‖z‖ - ρ ≠ 0 by linarith]
      rw [hcoeff] at hy_le
      have hzp : 0 < ‖z‖ - ρ := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hK'_pos]
      rw [div_mul_eq_mul_div, le_div_iff₀ hzp] at hy_le
      linarith
    -- Main lower bound `((‖z‖ - 1) / K') * ‖x‖ ≤ ‖z • x - T x‖` for all `x`
    have hT_lower : ∀ x : EuclideanSpace ℂ (Fin N),
        ((‖z‖ - 1) / K') * ‖x‖ ≤ ‖z • x - T x‖ := by
      intro x
      have h1 := hWk_lower W₁ hW₁ (partE1 N x)
      have h2 := hWk_lower W₂ hW₂ (partE2 N x)
      have hid1 : z • partE1 N x - (ρ : ℂ) • W₁ (partE1 N x) =
          partE1 N (z • x - T x) - (ρ : ℂ) • (W * partE1 N - partE1 N * W) x := by
        have hloc : W₁ (partE1 N x) = W (partE1 N x) :=
          (congrArg (fun S : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) => S x)
            (joined_mul_partE1 b hN_pos)).symm
        rw [hloc, map_sub, map_smul]
        change z • partE1 N x - (ρ : ℂ) • W (partE1 N x) =
          z • partE1 N x - partE1 N ((ρ : ℂ) • W x) -
            (ρ : ℂ) • (W (partE1 N x) - partE1 N (W x))
        rw [map_smul, smul_sub]
        abel
      have hid2 : z • partE2 N x - (ρ : ℂ) • W₂ (partE2 N x) =
          partE2 N (z • x - T x) - (ρ : ℂ) • (W * partE2 N - partE2 N * W) x := by
        have hloc : W₂ (partE2 N x) = W (partE2 N x) :=
          (congrArg (fun S : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) => S x)
            (joined_mul_partE2 b hN_pos)).symm
        rw [hloc, map_sub, map_smul]
        change z • partE2 N x - (ρ : ℂ) • W (partE2 N x) =
          z • partE2 N x - partE2 N ((ρ : ℂ) • W x) -
            (ρ : ℂ) • (W (partE2 N x) - partE2 N (W x))
        rw [map_smul, smul_sub]
        abel
      have htri1 : ‖z • partE1 N x - (ρ : ℂ) • W₁ (partE1 N x)‖ ≤
          ‖partE1 N (z • x - T x)‖ + ρ * ‖(W * partE1 N - partE1 N * W) x‖ := by
        rw [hid1]
        exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Complex.norm_of_nonneg hρ_pos.le])
      have htri2 : ‖z • partE2 N x - (ρ : ℂ) • W₂ (partE2 N x)‖ ≤
          ‖partE2 N (z • x - T x)‖ + ρ * ‖(W * partE2 N - partE2 N * W) x‖ := by
        rw [hid2]
        exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Complex.norm_of_nonneg hρ_pos.le])
      have hsq_lhs : (((‖z‖ - ρ) / K') * ‖x‖) ^ 2 ≤
          (‖partE1 N (z • x - T x)‖ + ρ * ‖(W * partE1 N - partE1 N * W) x‖) ^ 2 +
          (‖partE2 N (z • x - T x)‖ + ρ * ‖(W * partE2 N - partE2 N * W) x‖) ^ 2 := by
        have hl1 : (((‖z‖ - ρ) / K') * ‖partE1 N x‖) ^ 2 ≤
            (‖partE1 N (z • x - T x)‖ + ρ * ‖(W * partE1 N - partE1 N * W) x‖) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (div_nonneg (by linarith) hK'_pos.le) (norm_nonneg _)) (h1.trans htri1) 2
        have hl2 : (((‖z‖ - ρ) / K') * ‖partE2 N x‖) ^ 2 ≤
            (‖partE2 N (z • x - T x)‖ + ρ * ‖(W * partE2 N - partE2 N * W) x‖) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (div_nonneg (by linarith) hK'_pos.le) (norm_nonneg _)) (h2.trans htri2) 2
        have hsum_eq : (((‖z‖ - ρ) / K') * ‖x‖) ^ 2 =
            (((‖z‖ - ρ) / K') * ‖partE1 N x‖) ^ 2 + (((‖z‖ - ρ) / K') * ‖partE2 N x‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, ← mul_add, partE_norm_sq_sum]
        linarith
      have hsqrt_le : ((‖z‖ - ρ) / K') * ‖x‖ ≤
          Real.sqrt (‖partE1 N (z • x - T x)‖ ^ 2 + ‖partE2 N (z • x - T x)‖ ^ 2) +
          Real.sqrt ((ρ * ‖(W * partE1 N - partE1 N * W) x‖) ^ 2 +
            (ρ * ‖(W * partE2 N - partE2 N * W) x‖) ^ 2) := by
        have hmink := sqrt_sum_sq_add_le
          (norm_nonneg (partE1 N (z • x - T x))) (norm_nonneg (partE2 N (z • x - T x)))
          (mul_nonneg hρ_pos.le (norm_nonneg ((W * partE1 N - partE1 N * W) x)))
          (mul_nonneg hρ_pos.le (norm_nonneg ((W * partE2 N - partE2 N * W) x)))
        have hle_sqrt : ((‖z‖ - ρ) / K') * ‖x‖ ≤
            Real.sqrt ((‖partE1 N (z • x - T x)‖ + ρ * ‖(W * partE1 N - partE1 N * W) x‖) ^ 2 +
              (‖partE2 N (z • x - T x)‖ + ρ * ‖(W * partE2 N - partE2 N * W) x‖) ^ 2) := by
          rw [← Real.sqrt_sq (mul_nonneg (div_nonneg (by linarith) hK'_pos.le) (norm_nonneg x))]
          exact Real.sqrt_le_sqrt hsq_lhs
        exact hle_sqrt.trans hmink
      have hterm1 : Real.sqrt (‖partE1 N (z • x - T x)‖ ^ 2 + ‖partE2 N (z • x - T x)‖ ^ 2) =
          ‖z • x - T x‖ := by
        rw [partE_norm_sq_sum, Real.sqrt_sq (norm_nonneg _)]
      have hterm2 : Real.sqrt ((ρ * ‖(W * partE1 N - partE1 N * W) x‖) ^ 2 +
            (ρ * ‖(W * partE2 N - partE2 N * W) x‖) ^ 2) ≤ (5 * ρ / (N : ℝ)) * ‖x‖ := by
        have hcomm := commutator_sq_sum_le hb0.le hb1.le hN_pos x
        have hsq : (ρ * ‖(W * partE1 N - partE1 N * W) x‖) ^ 2 +
            (ρ * ‖(W * partE2 N - partE2 N * W) x‖) ^ 2 ≤ ((5 * ρ / (N : ℝ)) * ‖x‖) ^ 2 := by
          calc
            (ρ * ‖(W * partE1 N - partE1 N * W) x‖) ^ 2 +
                (ρ * ‖(W * partE2 N - partE2 N * W) x‖) ^ 2
                = ρ ^ 2 * (‖(W * partE1 N - partE1 N * W) x‖ ^ 2 +
                    ‖(W * partE2 N - partE2 N * W) x‖ ^ 2) := by ring
            _ ≤ ρ ^ 2 * ((5 / (N : ℝ)) ^ 2 * ‖x‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hcomm (sq_nonneg ρ)
            _ = ((5 * ρ / (N : ℝ)) * ‖x‖) ^ 2 := by ring
        calc
          Real.sqrt ((ρ * ‖(W * partE1 N - partE1 N * W) x‖) ^ 2 +
              (ρ * ‖(W * partE2 N - partE2 N * W) x‖) ^ 2)
              ≤ Real.sqrt (((5 * ρ / (N : ℝ)) * ‖x‖) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = (5 * ρ / (N : ℝ)) * ‖x‖ := Real.sqrt_sq (by positivity)
      have hsub_id : (‖z‖ - ρ) / K' - 5 * ρ / (N : ℝ) = (‖z‖ - 1) / K' := by
        have : ρ + 5 * K' * ρ / (N : ℝ) = 1 := by
          have := hρ_mul; ring_nf at this ⊢; linarith
        field_simp [hK'_pos.ne', hNr_pos.ne']
        have h1 : ρ * (N : ℝ) + 5 * K' * ρ = (N : ℝ) := by
          have := hρ_mul; field_simp [hNr_pos.ne'] at this; linarith
        linarith
      rw [hterm1] at hsqrt_le
      have hmul := congrArg (fun t => t * ‖x‖) hsub_id
      rw [sub_mul] at hmul
      linarith [hsqrt_le, hterm2, hmul]
    -- Convert lower bound into resolvent norm bound
    have hinv_le : ‖Ring.inverse (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - T)‖ ≤
        K' / (‖z‖ - 1) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      set y := Ring.inverse (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - T) x
      have hxy : z • y - T y = x := by
        have hm := Ring.mul_inverse_cancel _ hu
        exact congrArg (fun S : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) => S x) hm
      have h1 := hT_lower y
      rw [hxy] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hz)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hK'_pos] at h1
      linarith
    calc
      (‖z‖ - 1) * ‖Ring.inverse (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - T)‖
          ≤ (‖z‖ - 1) * (K' / (‖z‖ - 1)) :=
            mul_le_mul_of_nonneg_left hinv_le (sub_nonneg.mpr hz.le)
      _ = K' := mul_div_cancel₀ K' (sub_pos.mpr hz).ne'
  · -- Part 3: Lower bound `‖T ^ (N - 1)‖ ≥ exp(-5 K') * (N / 4)^b`
    rcases eq_or_lt_of_le hN with rfl | hN2
    · -- Case `N = 1`: `T ^ 0 = 1`, `‖1‖ = 1`
      simp only [Nat.sub_self, pow_zero]
      have h1_norm : ‖(1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))‖ = 1 := by
        haveI : Nontrivial (EuclideanSpace ℂ (Fin 1)) :=
          ⟨⟨WithLp.toLp 2 (fun _ => (1 : ℂ)), 0, fun h => by
            have := congrArg (fun v : EuclideanSpace ℂ (Fin 1) => v.ofLp 0) h; simp at this⟩⟩
        exact ContinuousLinearMap.norm_id
      rw [h1_norm]
      have hexp_le : Real.exp (-5 * K') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hpow_le : ((1 : ℝ) / 4) ^ b ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hb0.le
      calc
        Real.exp (-5 * K') * ((1 : ℝ) / 4) ^ b ≤ 1 * 1 :=
          mul_le_mul hexp_le hpow_le (Real.rpow_nonneg (by norm_num) b) zero_le_one
        _ = 1 := mul_one 1
    · -- Case `N ≥ 2`: test on basis vector `e₀`
      let e₀ : EuclideanSpace ℂ (Fin N) :=
        WithLp.toLp 2 (fun i : Fin N => if i.val = 0 then (1 : ℂ) else 0)
      have he₀_norm : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have h0 : (⟨0, hN_pos⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ h0]
          have hf0 : ‖e₀.ofLp ⟨0, hN_pos⟩‖ ^ 2 = 1 := by simp [e₀]
          have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hN_pos⟩, ‖e₀.ofLp i‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            simp [e₀, hne]
          rw [hf0, hrest, add_zero]
        nlinarith [norm_nonneg e₀]
      have hlast_coord : ((T ^ (N - 1)) e₀).ofLp ⟨N - 1, by omega⟩ =
          ((ρ ^ (N - 1) * ∏ j ∈ Finset.range (N - 1),
            if hj : j < N - 1 then aJoined b N ⟨j, hj⟩ else 0 : ℝ) : ℂ) := by
        rw [hT_pow (N - 1)]
        change ((ρ : ℂ) ^ (N - 1) * ((W ^ (N - 1)) e₀).ofLp ⟨N - 1, by omega⟩) = _
        rw [finiteShift_pow_apply]
        dsimp only
        simp only [le_rfl, ↓reduceDIte]
        have he0_0 : e₀.ofLp ⟨N - 1 - (N - 1), by omega⟩ = 1 := by simp [e₀]
        rw [he0_0, mul_one, Complex.ofReal_mul, Complex.ofReal_pow]
        congr 1; congr 1
        refine Finset.prod_congr rfl fun m _ => by simp
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range (N - 1),
          if hj : j < N - 1 then aJoined b N ⟨j, hj⟩ else 0 :=
        Finset.prod_nonneg fun j hj => by
          rw [Finset.mem_range] at hj
          simp only [hj, ↓reduceDIte]
          exact zero_le_one.trans (aJoined_ge_one hb0.le N ⟨j, hj⟩)
      have hnorm_ge : ρ ^ (N - 1) * (∏ j ∈ Finset.range (N - 1),
            if hj : j < N - 1 then aJoined b N ⟨j, hj⟩ else 0) ≤ ‖T ^ (N - 1)‖ := by
        have h1 : ‖((T ^ (N - 1)) e₀).ofLp ⟨N - 1, by omega⟩‖ ≤ ‖(T ^ (N - 1)) e₀‖ := by
          have hsq : ‖((T ^ (N - 1)) e₀).ofLp ⟨N - 1, by omega⟩‖ ^ 2 ≤ ‖(T ^ (N - 1)) e₀‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.single_le_sum (f := fun i : Fin N => ‖((T ^ (N - 1)) e₀).ofLp i‖ ^ 2)
              (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin N))
          nlinarith [norm_nonneg (((T ^ (N - 1)) e₀).ofLp ⟨N - 1, by omega⟩), norm_nonneg ((T ^ (N - 1)) e₀)]
        have h2 : ‖(T ^ (N - 1)) e₀‖ ≤ ‖T ^ (N - 1)‖ := by
          have := (T ^ (N - 1)).le_opNorm e₀
          rwa [he₀_norm, mul_one] at this
        have h3 := h1.trans h2
        rw [hlast_coord, Complex.norm_of_nonneg (mul_nonneg (pow_nonneg hρ_pos.le _) hprod_nn)] at h3
        exact h3
      -- Lower bound `ρ ^ (N - 1) ≥ exp (-5 * K')`
      have hρ_pow : Real.exp (-5 * K') ≤ ρ ^ (N - 1) := by
        dsimp [ρ]
        rw [inv_pow, show -5 * K' = -(5 * K') by ring, Real.exp_neg]
        refine inv_anti₀ (pow_pos (by positivity) _) ?_
        have h1 : (1 + 5 * K' / (N : ℝ)) ^ (N - 1) ≤ Real.exp (5 * K' / (N : ℝ)) ^ (N - 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (5 * K' / (N : ℝ))]) (N - 1)
        rw [← Real.exp_natCast_mul] at h1
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        have hNm1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
        calc
          ((N - 1 : ℕ) : ℝ) * (5 * K' / (N : ℝ)) ≤ (N : ℝ) * (5 * K' / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hNm1 (by positivity)
          _ = 5 * K' := mul_div_cancel₀ _ hNr_pos.ne'
      -- Lower bound the product over left & right edges of length `m₀ = N / 4`
      set m₀ : ℕ := N / 4
      have h2m₀ : 2 * m₀ ≤ N - 1 := by omega
      have hprod_ge : ((N : ℝ) / 4) ^ b ≤
          ∏ j ∈ Finset.range (N - 1), if hj : j < N - 1 then aJoined b N ⟨j, hj⟩ else 0 := by
        set f : ℕ → ℝ := fun j => if hj : j < N - 1 then aJoined b N ⟨j, hj⟩ else 0
        have hf_ge1 : ∀ j ∈ Finset.range (N - 1), 1 ≤ f j := fun j hj => by
          rw [Finset.mem_range] at hj
          dsimp [f]; simp only [hj, ↓reduceDIte]; exact aJoined_ge_one hb0.le N ⟨j, hj⟩
        let L : Finset ℕ := Finset.range m₀
        let R : Finset ℕ := Finset.image (fun k => N - 2 - k) (Finset.range m₀)
        have hdisj : Disjoint L R := by
          rw [Finset.disjoint_left]
          intro j hjL hjR
          rw [Finset.mem_range] at hjL
          obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hjR
          rw [Finset.mem_range] at hk
          omega
        have hsub : L ∪ R ⊆ Finset.range (N - 1) := by
          intro j hj
          rw [Finset.mem_range]
          rcases Finset.mem_union.mp hj with hjL | hjR
          · rw [Finset.mem_range] at hjL; omega
          · obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hjR
            rw [Finset.mem_range] at hk; omega
        have hprod_sub : (∏ j ∈ L ∪ R, f j) ≤ ∏ j ∈ Finset.range (N - 1), f j := by
          have hone_le : ∀ S : Finset ℕ, (∀ j ∈ S, 1 ≤ f j) → 1 ≤ ∏ j ∈ S, f j := by
            intro S hS
            induction S using Finset.induction_on with
            | empty => simp
            | insert k S hk ih =>
              rw [Finset.prod_insert hk]
              have hk1 := hS k (Finset.mem_insert_self k S)
              have hS1 := ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))
              nlinarith
          rw [← Finset.prod_sdiff hsub, mul_comm]
          exact le_mul_of_one_le_right
            (Finset.prod_nonneg fun j hj => zero_le_one.trans (hf_ge1 j (hsub hj)))
            (hone_le _ fun j hj => hf_ge1 j (Finset.sdiff_subset hj))
        rw [Finset.prod_union hdisj] at hprod_sub
        have hL_eq : ∏ j ∈ L, f j = ∏ k ∈ Finset.range m₀, wShift b k := by
          refine Finset.prod_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          dsimp [f]; simp only [show k < N - 1 by omega, ↓reduceDIte]
          unfold aJoined; simp [hk, m₀]
        have hR_eq : ∏ j ∈ R, f j = ∏ k ∈ Finset.range m₀, wShift b k := by
          rw [Finset.prod_image (fun k₁ hk₁ k₂ hk₂ h => by
            simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂; omega)]
          refine Finset.prod_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          dsimp [f]; simp only [show N - 2 - k < N - 1 by omega, ↓reduceDIte]
          unfold aJoined
          have hnotL : ¬ (N - 2 - k < N / 4) := by omega
          have hR_cond : N - 1 - (N - 2 - k) ≤ N / 4 := by omega
          simp only [hnotL, hR_cond, ↓reduceIte]
          congr 1; omega
        have hsq_eq : (∏ k ∈ Finset.range m₀, wShift b k) * (∏ k ∈ Finset.range m₀, wShift b k) =
            ∏ k ∈ Finset.range m₀, (1 + b / ((k : ℝ) + 1)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← sq, wShift_sq hb0.le k]
        have hm₀_ge : (N : ℝ) / 4 ≤ (m₀ : ℝ) + 1 := by
          have hnat : N ≤ 4 * (m₀ + 1) := by omega
          have hr : (N : ℝ) ≤ 4 * ((m₀ : ℝ) + 1) := by exact_mod_cast hnat
          linarith
        calc
          ((N : ℝ) / 4) ^ b ≤ ((m₀ : ℝ) + 1) ^ b :=
            Real.rpow_le_rpow (by positivity) hm₀_ge hb0.le
          _ ≤ ∏ k ∈ Finset.range m₀, (1 + b / ((k : ℝ) + 1)) := prod_one_add_div_ge_rpow hb0 hb1 m₀
          _ = (∏ j ∈ L, f j) * (∏ j ∈ R, f j) := by rw [hL_eq, hR_eq, hsq_eq]
          _ ≤ ∏ j ∈ Finset.range (N - 1), f j := hprod_sub
      calc
        Real.exp (-5 * K') * ((N : ℝ) / 4) ^ b
            ≤ ρ ^ (N - 1) * (∏ j ∈ Finset.range (N - 1),
                if hj : j < N - 1 then aJoined b N ⟨j, hj⟩ else 0) :=
              mul_le_mul hρ_pow hprod_ge (Real.rpow_nonneg (by positivity) b) (pow_nonneg hρ_pos.le _)
        _ ≤ ‖T ^ (N - 1)‖ := hnorm_ge

/-- **Main Lower Bound Theorem (Sections 5–6, lower half of (1)):**
For every `K > 1` and every `N ≥ 1`, there exists an explicit nilpotent operator
`T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)` (`T ^ N = 0`) satisfying
`HasKreissBound T K` and `‖T ^ (N - 1)‖ ≥ Real.exp (-5 * K) * ((N : ℝ) / 4) ^ (bVal K)`. -/
theorem exists_nilpotent_lower_bound {K : ℝ} (hK1 : 1 < K) {N : ℕ} (hN : 1 ≤ N) :
    ∃ T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N),
      T ^ N = 0 ∧
      HasKreissBound T K ∧
      Real.exp (-5 * K) * ((N : ℝ) / 4) ^ (bVal K) ≤ ‖T ^ (N - 1)‖ :=
  exists_nilpotent_lower_bound_of_shift (bVal_pos hK1) (bVal_lt_one hK1.le) hK1.le
    (weightedShift_hasKreissBound hK1) hN

end JoinedShiftConstruction

end ExactKreiss
