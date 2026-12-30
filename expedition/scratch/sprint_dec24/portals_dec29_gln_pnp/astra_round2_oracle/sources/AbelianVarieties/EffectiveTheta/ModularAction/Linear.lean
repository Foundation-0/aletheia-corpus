import AbelianVarieties.EffectiveTheta.ModularAction.Defs
import AbelianVarieties.EffectiveTheta.Theta.Derivatives

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

private theorem exists_inverse {U : Matrix ν ν ℤ} (hU : IsUnit U.det) : ∃ U', U * U' = 1 ∧ U' * U = 1 :=
  ⟨U⁻¹, mul_nonsing_inv U hU, nonsing_inv_mul U hU⟩

private theorem map_mul_map {R : Type} [CommRing R] {U U' : Matrix ν ν ℤ} (h : U * U' = 1) :
    U.map ((↑) : ℤ → R) * U'.map (↑) = 1 := by
  have h1 := map_mul (Int.castRingHom R).mapMatrix U U'
  rw [h, map_one] at h1
  exact h1.symm

omit [DecidableEq ν] in
private theorem cast_mulVec {R : Type} [CommRing R] (U : Matrix ν ν ℤ) (l : ν → ℤ) :
    (fun i => ((U *ᵥ l) i : R)) = U.map (↑) *ᵥ fun i => (l i : R) := by
  funext i
  simp [mulVec, dotProduct]

omit [DecidableEq ν] in
private theorem cx_intMatrix_mulVec (U : Matrix ν ν ℤ) (x : ν → ℝ) : cx (U.map (↑) *ᵥ x) = U.map (↑) *ᵥ cx x := by
  funext i
  simp [cx, mulVec, dotProduct]

private theorem even_quadratic {S : Matrix ν ν ℤ} (hS : S.IsSymm) (l : ν → ℤ) :
    Even (l ⬝ᵥ S *ᵥ l - l ⬝ᵥ S.diag) := by
  let f : ν × ν → ZMod 2 := fun p => l p.1 * (S p.1 p.2 * l p.2) - if p.1 = p.2 then (l p.1 * S p.1 p.2 : ZMod 2) else 0
  have h : ∑ p, f p = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp e => hp ?_)
      (fun _ _ => Finset.mem_univ _) fun _ _ => rfl
    · have : f p.swap = f p := by
        simp only [f, Prod.fst_swap, Prod.snd_swap, hS.apply p.1 p.2]
        obtain h | h := eq_or_ne p.1 p.2
        · simp only [h]
        · rw [ite_eq_right h, ite_eq_right h.symm]
          ring
      rw [this, CharTwo.add_self_eq_zero]
    · have h : p.2 = p.1 := congrArg Prod.fst e
      simp only [f, h, ite_true]
      generalize (l p.1 : ZMod 2) = x
      generalize (S p.1 p.1 : ZMod 2) = y
      revert x y
      decide
  rw [← ZMod.intCast_eq_zero_iff_even, ← h, Fintype.sum_prod_type]
  simp [f, dotProduct, mulVec, Finset.mul_sum]

omit [Fintype ν] [DecidableEq ν] in
theorem siegel_translate (h : InSiegelHalfSpace₂ Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) : InSiegelHalfSpace₂ (Ω + S.map (↑)) := by
  refine ⟨h.1.add (hS.map _), ?_⟩
  convert h.2 using 1
  ext i j
  simp

theorem siegel_rotate (h : InSiegelHalfSpace₂ Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) : InSiegelHalfSpace₂ ((U.map (↑))ᵀ * Ω * U.map (↑)) := by
  obtain ⟨U', h1, h2⟩ := exists_inverse hU
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.1.eq, Matrix.mul_assoc]
  · have h3 : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      simpa [mulVec_mulVec, map_mul_map h2] using congrArg (U'.map ((↑) : ℤ → ℝ)).mulVec e
    convert h.2.conjTranspose_mul_mul_same h3 using 1
    ext i j
    simp [mul_apply, Finset.sum_mul]

omit [Fintype ν] [DecidableEq ν] in
theorem exists_translate_eq (h : InSiegelHalfSpace₂ Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ W : Matrix ν ν ℂ, InSiegelHalfSpace₂ W ∧ W + S.map (↑) = Ω := by
  refine ⟨_, siegel_translate h hS.neg, ?_⟩
  ext i j
  simp

theorem exists_rotate_eq (h : InSiegelHalfSpace₂ Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ W : Matrix ν ν ℂ, InSiegelHalfSpace₂ W ∧ (U.map (↑))ᵀ * W * U.map (↑) = Ω := by
  obtain ⟨U', h1, h2⟩ := exists_inverse hU
  refine ⟨_, siegel_rotate h (isUnit_det_of_left_inverse h1), ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, map_mul_map h2, transpose_one,
    Matrix.one_mul, Matrix.mul_one]

theorem exists_governs_translate {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ T : Change ν, ∀ Ω : Matrix ν ν ℂ, InSiegelHalfSpace₂ Ω → T.Governs Ω (Ω + S.map (↑)) 1 := by
  let R : Matrix ν ν ℝ := S.map (↑)
  let T : Change ν :=
    { map :=
        { toFun := fun a => (a.1, a.2 - R *ᵥ a.1)
          invFun := fun a => (a.1, a.2 + R *ᵥ a.1)
          map_add' := fun a b => Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, mulVec_add]; abel)
          map_smul' := fun c a => Prod.ext rfl (by simp [mulVec_smul, smul_sub])
          left_inv := fun a => by simp
          right_inv := fun a => by simp }
      half := (0, -S.diag)
      map_lat := fun l => ⟨(l.1, l.2 - S *ᵥ l.1), Prod.ext rfl (by
        funext i
        simp [lat, R, mulVec, dotProduct])⟩
      symm_lat := fun l => ⟨(l.1, l.2 + S *ᵥ l.1), Prod.ext rfl (by
        funext i
        change (lat l).2 i + (R *ᵥ (lat l).1) i = _
        simp [lat, R, mulVec, dotProduct])⟩
      sym_map := fun a b => by
        have h : a.1 ⬝ᵥ R *ᵥ b.1 = (R *ᵥ a.1) ⬝ᵥ b.1 := by
          rw [dotProduct_mulVec, ← mulVec_transpose, (hS.map _ : R.IsSymm).eq]
        simp [sym, h] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, per (Ω + S.map (↑)) (T.map a) = per Ω a := fun a => by
    change (Ω + S.map (↑)) *ᵥ cx a.1 + cx (a.2 - R *ᵥ a.1) = Ω *ᵥ cx a.1 + cx a.2
    rw [sub_eq_add_neg, cx_add_vec, cx_neg₂, cx_intMatrix_mulVec, add_mulVec]
    abel
  refine ⟨one_ne_zero, ⟨1, by simp, fun a => by rw [hper, one_mulVec]⟩, fun a => ?_⟩
  let d : ν → ℂ := fun i => (S i i : ℂ) / 2
  have h1 : per (Ω + S.map (↑)) (torsion 2 T.half) = -d := by
    funext i
    simp [per, torsion, T, lat, cx, d, mulVec, dotProduct, div_eq_inv_mul]
  have h2 : (T.map a + torsion 2 T.half).1 = a.1 := by
    funext i
    simp [torsion, T, lat]
  have h3 : ((sym (torsion 2 T.half) (T.map a) : ℝ) : ℂ) = cx a.1 ⬝ᵥ d := by
    simp [sym, torsion, T, lat, cx, d, dotProduct, div_eq_inv_mul, mul_comm]
  have h4 : theta (Ω + S.map (↑)) (per Ω a + -d) = theta Ω (per Ω a) := tsum_congr fun l => by
    obtain ⟨k, hk⟩ := even_quadratic hS l
    have h5 : (fun i => (l i : ℂ)) ⬝ᵥ S.map (↑) *ᵥ (fun i => (l i : ℂ)) - (fun i => (l i : ℂ)) ⬝ᵥ (2 • d) = 2 * k := by
      have h6 : 2 • d = fun i => (S i i : ℂ) := funext fun i => by simp only [d, Pi.smul_apply, nsmul_eq_mul]; ring
      rw [h6]
      simpa [dotProduct, mulVec, two_mul] using congrArg ((↑) : ℤ → ℂ) hk
    rw [← mul_one (ex (_ ⬝ᵥ (Ω *ᵥ _ + _))), ← ex_two_mul_intCast k, ← ex_add₂, ← h5]
    congr 1
    simp only [add_mulVec, dotProduct_add, smul_add, smul_neg, dotProduct_neg]
    ring
  rw [one_mul, tr, ThetaSeriesValue, ThetaSeriesValue, per_add₂, hper, h1, h2, h3, h4, ← mul_assoc, ← ex_add₂]
  congr 2
  simp

theorem exists_governs_rotate {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ T : Change ν, ∀ Ω : Matrix ν ν ℂ, InSiegelHalfSpace₂ Ω → T.Governs Ω ((U.map (↑))ᵀ * Ω * U.map (↑)) 1 := by
  obtain ⟨U', h1, h2⟩ := exists_inverse hU
  let R : Matrix ν ν ℝ := U.map (↑)
  let R' : Matrix ν ν ℝ := U'.map (↑)
  have h3 : R * R' = 1 := map_mul_map h1
  have h4 : R' * R = 1 := map_mul_map h2
  let T : Change ν :=
    { map :=
        { toFun := fun a => (R' *ᵥ a.1, Rᵀ *ᵥ a.2)
          invFun := fun a => (R *ᵥ a.1, R'ᵀ *ᵥ a.2)
          map_add' := fun a b => Prod.ext (mulVec_add ..) (mulVec_add ..)
          map_smul' := fun c a => Prod.ext (mulVec_smul ..) (mulVec_smul ..)
          left_inv := fun a => by simp only [mulVec_mulVec, ← transpose_mul, h3, transpose_one, one_mulVec]
          right_inv := fun a => by simp only [mulVec_mulVec, ← transpose_mul, h4, transpose_one, one_mulVec] }
      half := 0
      map_lat := fun l => ⟨(U' *ᵥ l.1, Uᵀ *ᵥ l.2), Prod.ext (cast_mulVec U' l.1).symm (cast_mulVec Uᵀ l.2).symm⟩
      symm_lat := fun l => ⟨(U *ᵥ l.1, U'ᵀ *ᵥ l.2), Prod.ext (cast_mulVec U l.1).symm (cast_mulVec U'ᵀ l.2).symm⟩
      sym_map := fun a b => by
        have h : ∀ x y : ν → ℝ, (R' *ᵥ x) ⬝ᵥ (Rᵀ *ᵥ y) = x ⬝ᵥ y := fun x y => by
          rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h3, one_mulVec]
        change (R' *ᵥ a.1) ⬝ᵥ (Rᵀ *ᵥ b.2) - (Rᵀ *ᵥ a.2) ⬝ᵥ (R' *ᵥ b.1) = _
        rw [h, dotProduct_comm (Rᵀ *ᵥ a.2), h, sym, dotProduct_comm b.1] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, per ((U.map (↑))ᵀ * Ω * U.map (↑)) (T.map a) = (U.map (↑))ᵀ *ᵥ per Ω a := fun a => by
    change _ *ᵥ cx (R' *ᵥ a.1) + cx (Uᵀ.map (↑) *ᵥ a.2) = _
    rw [cx_intMatrix_mulVec, cx_intMatrix_mulVec, mulVec_mulVec, Matrix.mul_assoc, map_mul_map h1, Matrix.mul_one, per, mulVec_add,
      mulVec_mulVec, transpose_map]
  refine ⟨one_ne_zero, ⟨(U.map (↑))ᵀ, ?_, hper⟩, fun a => ?_⟩
  · rw [det_transpose, ← Int.cast_det]
    rcases Int.isUnit_iff.1 hU with h | h <;> rw [h] <;> norm_num
  · have h5 : torsion 2 T.half = 0 := by
      ext i <;> simp [torsion, T, lat]
    have h6 : cx (T.map a).1 ⬝ᵥ (U.map (↑))ᵀ *ᵥ per Ω a = cx a.1 ⬝ᵥ per Ω a := by
      change cx (R' *ᵥ a.1) ⬝ᵥ _ = _
      rw [cx_intMatrix_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, map_mul_map h1, one_mulVec]
    let e : (ν → ℤ) ≃ (ν → ℤ) :=
      ⟨U.mulVec, U'.mulVec, fun l => by rw [mulVec_mulVec, h2, one_mulVec],
        fun l => by rw [mulVec_mulVec, h1, one_mulVec]⟩
    have h7 : theta ((U.map (↑))ᵀ * Ω * U.map (↑)) ((U.map (↑))ᵀ *ᵥ per Ω a) = theta Ω (per Ω a) := by
      refine Eq.trans (tsum_congr fun l => ?_) (e.tsum_eq _)
      change _ = ex ((fun i => ((U *ᵥ l) i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => ((U *ᵥ l) i : ℂ)) + _))
      rw [cast_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add, dotProduct_mulVec,
        vecMul_transpose, mulVec_mulVec]
    rw [one_mul, tr, h5, add_zero, ThetaSeriesValue, ThetaSeriesValue, hper, h6, h7]
    simp [sym, ex_zero₂]

end ThetaBound
