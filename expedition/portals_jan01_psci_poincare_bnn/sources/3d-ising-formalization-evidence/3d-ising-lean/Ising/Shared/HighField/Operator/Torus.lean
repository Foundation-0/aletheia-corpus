import Ising.Shared.HighField.Operator.TorusOp

/-!
# AOO construction, stage S6: the finite layer torus

On the layer torus `(ℤ/L)²` the layer partition function `Z_L(U; n)` of a translation-invariant
normalised potential in the parameter ball does not vanish at any incoming configuration
(`aooZL_ne_zero`: pairing identity (4.1) and the Möbius identity (4.2) of the source, proved in
`AooTorusPair.lean`), so that the radial logarithm `aooLogZL`, the finite maps `aooRL`, `aooCL`
and their fixed point `aooUStarL` are well defined.

The finite map `R_L` leaves the admissible families (`AooTorusInv`: translation invariant,
vanishing at `∅`) of the closed ball of radius `1/4` for `‖·‖_L` invariant and is a
`1/2`-contraction there (`AooTorusOp.lean`). Hence, for `w ∈ [0, 1]`, `|z| ≤ 1/32`:

* the iterates `R_L^k(0)` are admissible, stay in the ball, and converge coefficientwise to
  `aooUStarL L w z` (`tendsto_aooRL_iterate`), with `‖R_L^k(0) - U_{*,L}‖_L ≤ 2^{-(k+1)}`
  (`aooNormL_aooRL_iterate_sub_aooUStarL_le`);
* `U_{*,L}` is admissible, `‖U_{*,L}‖_L ≤ 1/4`, and `R_L(U_{*,L}) = U_{*,L}`
  (`aooTorusInv_aooUStarL`, `aooNormL_aooUStarL_le`, `aooUStarL_fixed`);
* at a real activity `0 ≤ x ≤ 1/32` the fixed point has real coefficients
  (`aooUStarL_im_eq_zero`), its potential `u` is a real solution of the eigenvector equation
  `u(n) = log Z_L(u; n) - log Z_L(u; ∅)`, and `c_L(U_{*,L}) = N⁻¹ log Z_L(u; ∅)` is real
  (`aooUStarL_real_fixed`, `aooCL_im_eq_zero`).
-/

open Filter Topology

namespace Ising3D

/-- **[S6] Zero-freeness on the parameter ball**: for `L ≥ 2`, `w ∈ [0, 1]`, `|z| ≤ 1/32` and
a translation-invariant potential with Möbius coefficients `Uh`, `Uh ∅ = 0`, of norm
`‖U‖_L < 1/3`, the layer partition function `Z_L(U; n)` is nonzero at every incoming
configuration `n`. -/
theorem aooZL_ne_zero (L : ℕ) [NeZero L] (hL : 2 ≤ L) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 32) {Uh : Finset (AooTL L) → ℂ} (hUh0 : Uh ∅ = 0)
    (hinv : ∀ (x : AooTL L) A, Uh (A.image (· + x)) = Uh A) (hU : aooNormL L Uh < 1 / 3)
    (n : Finset (AooTL L)) : aooZL L w z (aooPotOf L Uh) n ≠ 0 := by
  have _ := hL
  have h := aooZL_smul_ne_zero hw0 hw1 hz ⟨hUh0, hinv⟩ hU.le (t := 1)
    ⟨zero_le_one, le_rfl⟩ n
  simpa using h

section FixedPoint

variable {L : ℕ} [NeZero L] {w : ℝ} {z : ℂ}

/-- The iterates `R_L^k(0)` are admissible (translation invariant, vanishing at `∅`). -/
theorem aooTorusInv_aooRL_iterate (w : ℝ) (z : ℂ) (k : ℕ) :
    AooTorusInv L ((aooRL L w z)^[k] 0) := by
  induction k with
  | zero => exact aooTorusInv_zero L
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact aooTorusInv_aooRL L w z ih

/-- The iterates `R_L^k(0)` stay in the closed ball of radius `1/4`. -/
theorem aooNormL_aooRL_iterate_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) (k : ℕ) :
    aooNormL L ((aooRL L w z)^[k] 0) ≤ 1 / 4 := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, aooNormL_zero]
    norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact aooNormL_aooRL_le (L := L) hw0 hw1 hz (aooTorusInv_aooRL_iterate w z k) ih

/-- Consecutive iterates of `R_L` from `0` differ by at most `2^{-k} / 4` in `‖·‖_L`. -/
theorem aooNormL_aooRL_iterate_succ_sub_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (k : ℕ) :
    aooNormL L ((aooRL L w z)^[k + 1] 0 - (aooRL L w z)^[k] 0) ≤ 1 / 4 * (1 / 2) ^ k := by
  induction k with
  | zero =>
    rw [zero_add, Function.iterate_zero_apply, sub_zero, pow_zero, mul_one]
    exact aooNormL_aooRL_iterate_le hw0 hw1 hz 1
  | succ k ih =>
    have e1 : (aooRL L w z)^[k + 1 + 1] 0 = aooRL L w z ((aooRL L w z)^[k + 1] 0) :=
      Function.iterate_succ_apply' _ _ _
    have e2 : (aooRL L w z)^[k + 1] 0 = aooRL L w z ((aooRL L w z)^[k] 0) :=
      Function.iterate_succ_apply' _ _ _
    have h := aooNormL_aooRL_sub_le (L := L) hw0 hw1 hz (aooTorusInv_aooRL_iterate w z (k + 1))
      (aooNormL_aooRL_iterate_le hw0 hw1 hz (k + 1)) (aooTorusInv_aooRL_iterate w z k)
      (aooNormL_aooRL_iterate_le hw0 hw1 hz k)
    rw [← e1, ← e2] at h
    rw [pow_succ]
    linarith

/-- Each coefficient of two admissible families differs by at most `N ‖Uh - Vh‖_L`,
`N = L²`. -/
theorem aooTorus_norm_sub_apply_le {Uh Vh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh)
    (hV : AooTorusInv L Vh) (A : Finset (AooTL L)) :
    ‖Uh A - Vh A‖ ≤ (L : ℝ) ^ 2 * aooNormL L (Uh - Vh) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [hU.1, hV.1, sub_zero, norm_zero]
    exact mul_nonneg (by positivity) (aooNormL_nonneg L _)
  · exact norm_apply_le_aooNormL L (Uh - Vh) hA

/-- The iterates `R_L^k(0)` converge (coefficientwise) to `aooUStarL`. -/
theorem tendsto_aooRL_iterate (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) :
    Tendsto (fun k : ℕ ↦ (aooRL L w z)^[k] 0) atTop (𝓝 (aooUStarL L w z)) := by
  have hc : CauchySeq fun k : ℕ ↦ (aooRL L w z)^[k] 0 := by
    refine cauchySeq_of_le_geometric (1 / 2) ((L : ℝ) ^ 2 * (1 / 4)) (by norm_num) fun k ↦ ?_
    rw [dist_comm]
    refine (dist_pi_le_iff (by positivity)).2 fun A ↦ ?_
    rw [dist_eq_norm]
    refine (aooTorus_norm_sub_apply_le (aooTorusInv_aooRL_iterate w z (k + 1))
      (aooTorusInv_aooRL_iterate w z k) A).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (aooNormL_aooRL_iterate_succ_sub_le hw0 hw1 hz k)
      (by positivity)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

/-- The coefficients of the iterates converge to the coefficients of `aooUStarL`. -/
theorem tendsto_aooRL_iterate_apply (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (A : Finset (AooTL L)) :
    Tendsto (fun k : ℕ ↦ (aooRL L w z)^[k] 0 A) atTop (𝓝 (aooUStarL L w z A)) :=
  (tendsto_pi_nhds.1 (tendsto_aooRL_iterate hw0 hw1 hz)) A

/-- The finite fixed point is admissible: translation invariant, vanishing at `∅`. -/
theorem aooTorusInv_aooUStarL (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) :
    AooTorusInv L (aooUStarL L w z) := by
  refine ⟨?_, fun x A ↦ ?_⟩
  · refine tendsto_nhds_unique (tendsto_aooRL_iterate_apply hw0 hw1 hz ∅) ?_
    exact tendsto_const_nhds.congr fun k ↦ ((aooTorusInv_aooRL_iterate w z k).1).symm
  · refine tendsto_nhds_unique (tendsto_aooRL_iterate_apply hw0 hw1 hz _) ?_
    exact (tendsto_aooRL_iterate_apply hw0 hw1 hz A).congr fun k ↦
      ((aooTorusInv_aooRL_iterate w z k).2 x A).symm

/-- **The finite fixed point lies in the closed ball of radius `1/4`**:
`‖U_{*,L}‖_L ≤ 1/4`. -/
theorem aooNormL_aooUStarL_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) :
    aooNormL L (aooUStarL L w z) ≤ 1 / 4 :=
  le_of_tendsto' (((continuous_aooNormL L).tendsto _).comp (tendsto_aooRL_iterate hw0 hw1 hz))
    (aooNormL_aooRL_iterate_le hw0 hw1 hz)

/-- The distance `‖R_L^k(0) - U_{*,L}‖_L` tends to zero. -/
theorem tendsto_aooNormL_aooRL_iterate_sub (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) :
    Tendsto (fun k : ℕ ↦ aooNormL L ((aooRL L w z)^[k] 0 - aooUStarL L w z)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (aooRL L w z)^[k] 0 - aooUStarL L w z) atTop
      (𝓝 (aooUStarL L w z - aooUStarL L w z)) :=
    (tendsto_aooRL_iterate hw0 hw1 hz).sub tendsto_const_nhds
  have h2 := ((continuous_aooNormL L).tendsto _).comp h1
  rwa [sub_self, aooNormL_zero] at h2

/-- **`U_{*,L}` is a fixed point of `R_L`**, for `w ∈ [0, 1]`, `|z| ≤ 1/32`. -/
theorem aooUStarL_fixed (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) :
    aooRL L w z (aooUStarL L w z) = aooUStarL L w z := by
  have hinv := aooTorusInv_aooUStarL (L := L) hw0 hw1 hz
  have hn := aooNormL_aooUStarL_le (L := L) hw0 hw1 hz
  funext A
  have h1 : Tendsto (fun k : ℕ ↦ (aooRL L w z)^[k + 1] 0 A) atTop (𝓝 (aooUStarL L w z A)) :=
    (tendsto_aooRL_iterate_apply hw0 hw1 hz A).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k : ℕ ↦ (aooRL L w z)^[k + 1] 0 A) atTop
      (𝓝 (aooRL L w z (aooUStarL L w z) A)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun k : ℕ ↦ (L : ℝ) ^ 2 * (1 / 2 *
        aooNormL L ((aooRL L w z)^[k] 0 - aooUStarL L w z))) atTop (𝓝 0) := by
      have h4 := ((tendsto_aooNormL_aooRL_iterate_sub (L := L) hw0 hw1 hz).const_mul
        (1 / 2 : ℝ)).const_mul ((L : ℝ) ^ 2)
      simpa using h4
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h3
    rw [Function.iterate_succ_apply']
    refine (aooTorus_norm_sub_apply_le
      (aooTorusInv_aooRL L w z (aooTorusInv_aooRL_iterate w z k))
      (aooTorusInv_aooRL L w z hinv) A).trans ?_
    exact mul_le_mul_of_nonneg_left (aooNormL_aooRL_sub_le (L := L) hw0 hw1 hz
      (aooTorusInv_aooRL_iterate w z k) (aooNormL_aooRL_iterate_le hw0 hw1 hz k) hinv hn)
      (by positivity)
  exact tendsto_nhds_unique h2 h1

/-- **Iteration error of the finite fixed point**:
`‖R_L^k(0) - U_{*,L}‖_L ≤ 2^{-(k+1)}`. -/
theorem aooNormL_aooRL_iterate_sub_aooUStarL_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hz : ‖z‖ ≤ 1 / 32) (k : ℕ) :
    aooNormL L ((aooRL L w z)^[k] 0 - aooUStarL L w z) ≤ 1 / 2 * (1 / 2) ^ k := by
  have hinv := aooTorusInv_aooUStarL (L := L) hw0 hw1 hz
  have hn := aooNormL_aooUStarL_le (L := L) hw0 hw1 hz
  have hfix := aooUStarL_fixed (L := L) hw0 hw1 hz
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, aooNormL_sub_comm, sub_zero, pow_zero, mul_one]
    linarith
  | succ k ih =>
    have h := aooNormL_aooRL_sub_le (L := L) hw0 hw1 hz (aooTorusInv_aooRL_iterate w z k)
      (aooNormL_aooRL_iterate_le hw0 hw1 hz k) hinv hn
    rw [hfix, ← Function.iterate_succ_apply' (aooRL L w z) k 0] at h
    rw [pow_succ]
    linarith

/-- **Iteration error of the finite scalar**, uniformly in `L`:
`|c_L(R_L^k(0)) - c_L(U_{*,L})| ≤ 2^{-(k+1)}`. -/
theorem norm_aooCL_iterate_sub_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) (k : ℕ) :
    ‖aooCL L w z ((aooRL L w z)^[k] 0) - aooCL L w z (aooUStarL L w z)‖ ≤
      1 / 2 * (1 / 2) ^ k :=
  (norm_aooCL_sub_le (L := L) hw0 hw1 hz (aooTorusInv_aooRL_iterate w z k)
    (aooNormL_aooRL_iterate_le hw0 hw1 hz k) (aooTorusInv_aooUStarL hw0 hw1 hz)
    (aooNormL_aooUStarL_le hw0 hw1 hz)).trans
    (aooNormL_aooRL_iterate_sub_aooUStarL_le hw0 hw1 hz k)

end FixedPoint

section Real

variable {L : ℕ} [NeZero L] {w x : ℝ}

/-- At a real activity `x ≥ 0` the iterates `R_L^k(0)` have real coefficients. -/
theorem aooRL_iterate_im_eq_zero (w : ℝ) (hx : 0 ≤ x) (k : ℕ) (A : Finset (AooTL L)) :
    ((aooRL L w (x : ℂ))^[k] 0 A).im = 0 := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact aooRL_im_eq_zero L hx ih A

/-- The norm of a real activity in `[0, 1/32]`. -/
theorem aooTorus_norm_ofReal_le (hx0 : 0 ≤ x) (hx : x ≤ 1 / 32) : ‖(x : ℂ)‖ ≤ 1 / 32 := by
  rwa [Complex.norm_real, Real.norm_of_nonneg hx0]

/-- **Reality of the finite fixed point**: at a real activity `0 ≤ x ≤ 1/32` (and
`w ∈ [0, 1]`) the coefficients of `U_{*,L}` are real. -/
theorem aooUStarL_im_eq_zero (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 32)
    (A : Finset (AooTL L)) : (aooUStarL L w (x : ℂ) A).im = 0 := by
  have h := (Complex.continuous_im.tendsto _).comp
    (tendsto_aooRL_iterate_apply (L := L) hw0 hw1 (aooTorus_norm_ofReal_le hx0 hx) A)
  refine tendsto_nhds_unique h ?_
  exact tendsto_const_nhds.congr fun k ↦ (aooRL_iterate_im_eq_zero w hx0 k A).symm

/-- **The real fixed potential** (the logarithm of the Perron eigenvector in the gauge of the
source): at a real activity `0 ≤ x ≤ 1/32` and `w ∈ [0, 1]`, the potential of `U_{*,L}` is a
real function `u` solving `u(n) = log Z_L(u; n) - log Z_L(u; ∅)`, and
`c_L(U_{*,L}) = N⁻¹ log Z_L(u; ∅)`, `N = L²`. -/
theorem aooUStarL_real_fixed (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 32) :
    ∃ u : Finset (AooTL L) → ℝ,
      (∀ n, aooPotOf L (aooUStarL L w (x : ℂ)) n = (u n : ℂ)) ∧
      (∀ n, u n = Real.log (aooTorusZR L w x u n) - Real.log (aooTorusZR L w x u ∅)) ∧
      aooCL L w (x : ℂ) (aooUStarL L w (x : ℂ)) =
        ((Real.log (aooTorusZR L w x u ∅) / (L : ℝ) ^ 2 : ℝ) : ℂ) := by
  have hz := aooTorus_norm_ofReal_le hx0 hx
  have hx1 : x < 1 := by linarith
  set Us := aooUStarL L w (x : ℂ) with hUs
  have him : ∀ n, (aooPotOf L Us n).im = 0 :=
    aooPotOf_im_eq_zero L (aooUStarL_im_eq_zero hw0 hw1 hx0 hx)
  have hpot : ∀ n, aooPotOf L Us n = (((aooPotOf L Us n).re : ℝ) : ℂ) := fun n ↦
    Complex.ext (by simp) (by simp [him n])
  have hfun : aooPotOf L Us = fun ξ ↦ (((aooPotOf L Us ξ).re : ℝ) : ℂ) := funext hpot
  have hlog : ∀ n, aooLogZL L w (x : ℂ) (aooPotOf L Us) n =
      (Real.log (aooTorusZR L w x (fun ξ ↦ (aooPotOf L Us ξ).re) n) : ℂ) := by
    intro n
    have h := aooLogZL_ofReal L hw0 hw1 hx0 hx1 (fun ξ ↦ (aooPotOf L Us ξ).re) n
    rwa [← hfun] at h
  refine ⟨fun ξ ↦ (aooPotOf L Us ξ).re, hpot, fun n ↦ ?_, ?_⟩
  · have h1 := aooPotOf_aooRL L w (x : ℂ) Us n
    rw [aooUStarL_fixed hw0 hw1 hz, hlog n, hlog ∅] at h1
    have h2 := congrArg Complex.re h1
    simpa using h2
  · unfold aooCL
    rw [hlog ∅]
    push_cast
    rfl

end Real

/-- **[S6] Reality at real parameters**: for `L ≥ 2`, `w ∈ [0, 1]` and a real activity
`0 ≤ z ≤ 1/32`, the finite scalar `c_L(U_{*,L})` is real (the iteration `R_L^k(0)` preserves
real Möbius coefficients, and `Z_L > 0` along the radial segment). This statement is not
in the original skeleton; stage S10 needs it, because the trace limit of stage S7 only
identifies the real part of `c_L(U_{*,L})`. -/
theorem aooCL_im_eq_zero (L : ℕ) [NeZero L] (hL : 2 ≤ L) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 32) :
    (aooCL L w z (aooUStarL L w z)).im = 0 := by
  have _ := hL
  obtain ⟨u, -, -, hc⟩ := aooUStarL_real_fixed (L := L) hw0 hw1 hz0 hz
  rw [hc, Complex.ofReal_im]

end Ising3D
