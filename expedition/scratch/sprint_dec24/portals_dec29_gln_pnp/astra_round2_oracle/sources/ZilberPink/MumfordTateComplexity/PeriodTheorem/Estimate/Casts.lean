import ZilberPink.MumfordTateComplexity.EstimateStatements

set_option autoImplicit false
noncomputable section
namespace MumfordTateComplexity
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev intMatrixToRatHom : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev qR : Matrix ι ι ℚ →+* Matrix ι ι ℝ := (Rat.castHom ℝ).mapMatrix
theorem intMatrixToRat_mul (x y : Matrix ι ι ℤ) : zq (x * y) = zq x * zq y := intMatrixToRatHom.map_mul x y
theorem intMatrixToRat_add (x y : Matrix ι ι ℤ) : zq (x + y) = zq x + zq y := intMatrixToRatHom.map_add x y
theorem intMatrixToRat_neg (x : Matrix ι ι ℤ) : zq (-x) = -zq x := intMatrixToRatHom.map_neg x
theorem intMatrixToRat_one : zq (1 : Matrix ι ι ℤ) = 1 := intMatrixToRatHom.map_one
theorem qr_mul (x y : Matrix ι ι ℚ) : qr (x * y) = qr x * qr y := qR.map_mul x y
omit [Fintype ι] [DecidableEq ι] in
theorem cast_smul_compat (n : ℤ) (x : Matrix ι ι ℤ) : zq (n • x) = (n : ℚ) • zq x := by
  ext i j
  simp [zq]
omit [Fintype ι] [DecidableEq ι] in
theorem eq_of_zq_eq {x y : Matrix ι ι ℤ} (h : zq x = zq y) : x = y := map_injective Int.cast_injective h
omit [Fintype ι] [DecidableEq ι] in
theorem qr_inj {x y : Matrix ι ι ℚ} (h : qr x = qr y) : x = y := map_injective Rat.cast_injective h
omit [DecidableEq ι] in
theorem trace_zq (x : Matrix ι ι ℤ) : (zq x).trace = (x.trace : ℤ) := by simp [zq, Matrix.trace]
omit [DecidableEq ι] in
theorem tr_qr (x : Matrix ι ι ℚ) : (qr x).trace = (x.trace : ℚ) := by simp [qr, Matrix.trace]
theorem bd_vc {R : Type} [CommRing R] (x y : Matrix ι ι R) : bd x *ᵥ vc y = vc (x * y) := by
  ext ⟨i, j⟩
  simp [bd, vc, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
omit [Fintype ι] [DecidableEq ι] in
theorem intVecCast_vc_eq_vc_cast (a : Matrix ι ι ℤ) : zv (vc a) = vc (qr (zq a)) := by
  ext p
  simp [zv, vc, qr, zq]
theorem om_bd_vc_eq_trace (d5 : D5) (E : Matrix ι ι ℤ) (x y : Matrix ι ι ℚ) :
    om (bd E) (vc (qr x)) (vc (qr y)) = ((xᵀ * zq E * y).trace : ℚ) := by
  rw [((d5 ι E 0 0).1 _ _).1, ← tr_qr, qr_mul, qr_mul]
  rfl
theorem nat_le_pow {p : ℝ} (hp : 2 ≤ p) (n : ℕ) : n ≤ p ^ n :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hp n)

theorem normSq_two_smul_one_le (d5 : D5) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {X : ℝ} (hE : Std E) (hJ : ∀ i j, |J i j| ≤ X) :
    nsq (bd E) (bd J) (zv (vc (2 • (1 : Matrix ι ι ℤ)))) ≤ 4 * Fintype.card ι ^ 2 * X := by
  have e : qr (zq (2 • (1 : Matrix ι ι ℤ))) = 2 • 1 := by
    change qR (intMatrixToRatHom _) = _
    rw [map_nsmul, map_nsmul, map_one, map_one]
  rw [nsq, intVecCast_vc_eq_vc_cast, bd_vc, ((d5 ι E 0 0).1 _ _).1, e]
  have : (Jᵀ * qr (zq E)).trace ≤ Fintype.card ι ^ 2 * X := by
    simp only [Matrix.trace, diag_apply, mul_apply, transpose_apply]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ X fun j _ =>
      (le_abs_self _).trans ?_).trans_eq (by simp only [Finset.card_univ, nsmul_eq_mul]; ring)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hJ _ _)
    simp only [qr, zq, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 j i
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, transpose_smul, trace_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linarith

theorem e3 (P : PeriodTheoremStatement) (d5 : D5) : E3 := by
  intro ι _ _
  obtain ⟨c, P⟩ := P (ι × ι)
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, ?_⟩
  intro E J θ k _ η X C 𝒪 N' T D hE X0 hJ env N0 hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have η0 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, eW⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => vc (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (d5 ι E J θ).2.2.2.1 T
    have ne : vc (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (vc (2 • 1)) W T' ((d5 ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨vc a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N N0 => by
        obtain ⟨u, cu, hu⟩ := G σ hσ N N0
        refine ⟨_, (d5 ι E J θ).2.2.2.2.2 N σ u cu, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((bd_vc u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * zq E * zq a).trace = z) →
        Dual (bd E) (𝒪.map φ) (vc (qr w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = vc (2 • a) from rfl, intVecCast_vc_eq_vc_cast, om_bd_vc_eq_trace d5, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.pol.pos (zv (vc (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((vc (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := normSq_two_smul_one_le d5 hE hJ
      have n2 := nat_le_pow p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize nsq (bd E) (bd J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right n2 (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 X0, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) η0, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((eW _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((eW _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [om_bd_vc_eq_trace d5] at hz
      exact ⟨z, by exact_mod_cast hz⟩

end MumfordTateComplexity
